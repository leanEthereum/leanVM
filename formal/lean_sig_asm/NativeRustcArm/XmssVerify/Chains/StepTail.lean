module

public import NativeRustcArm.XmssVerify.Chains.Keep
public import NativeRustcArm.InlineTh.Final

/-!
# A chain's step, its end: the padded block, the final absorb, the new value

From the clone's 64 buffered bytes `T` at `4000` and hasher B's zero state at `1616`: `b39`, `b40`
zero the block at `4528` and copy `T` into it (`seg_b39`), `b41` pads it, XORs it into the state
and calls `keccak_f` (`seg_b41`), `b42` copies the first 16 bytes to the chain's value at `3752`
and goes back to the step's head `b17` or on to `b43` (`seg_b42`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open NativeRustcArm.InlineTh

@[expose] public section

/-- The registers a step keeps: X24 the position, X27 the chain. -/
def Regs (m : MachineData) (pos i : Nat) : Prop :=
  Run.RegIs m .X24 (BitVec.ofNat 64 pos) ∧ Run.RegIs m .X27 (BitVec.ofNat 64 i)

theorem Regs.of_block [Labels] {r : Run} {m m' : MachineData} {S : SState}
    (hm : Match (r.env m) S m') (h24 : S.reg .X24 = some (.reg .X24))
    (h27 : S.reg .X27 = some (.reg .X27)) {pos i : Nat} (h : Regs m pos i) : Regs m' pos i :=
  ⟨regIs_reg hm h24 h.1, regIs_reg hm h27 h.2⟩

theorem Regs.of_saved {m m' : MachineData} (hS : Saved m m') {pos i : Nat} (h : Regs m pos i) :
    Regs m' pos i :=
  ⟨RegIs.of_saved hS rfl h.1, RegIs.of_saved hS rfl h.2⟩

variable [NativeRustcArm.Host] {r : Run}

/-- What follows a step that leaves the chain's value the hash of the padded `T`: from the
frame's state after `b42`, at `b17` for the next step or `b43` after position 2. -/
def StepCont (r : Run) (x E : List UInt8) (pos i : Nat) (T : List UInt8)
    (R : MachineState → Prop) : Prop :=
  ∀ m', Keep r x E m' → Regs m' (pos + 1) i → Run.RegIs m' .X26 (r.off 16) →
    BytesAt m'.dmem (r.off 3752)
      ((Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T))).take 16) →
    Eventually (step1 NativeRustcArm.Host.exe) R
      ⟨m', if pos + 1 = 3 then r.pc b43Offset else r.pc b17Offset⟩

/-- **`b42`**: the first 16 bytes of hasher B become the chain's value; on to the next step or,
after position 2, to `b43`. -/
theorem seg_b42 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat} (hpos : pos ≤ 2)
    {A : List UInt8} (hA16 : 16 ≤ A.length) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E m) (hR : Regs m (pos + 1) i) (h26 : Run.RegIs m .X26 (r.off 16))
    (hA : BytesAt m.dmem (r.off 1616) A)
    (cont : ∀ m', Keep r x E m' → Regs m' (pos + 1) i → Run.RegIs m' .X26 (r.off 16) →
      BytesAt m'.dmem (r.off 3752) (A.take 16) →
      Eventually (step1 NativeRustcArm.Host.exe) R
        ⟨m', if pos + 1 = 3 then r.pc b43Offset else r.pc b17Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b42Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b42_in_code (List.cons_ne_nil _ _) run_b42 hwf hm fun st hm' hpc ↦ ?_
  have hK' := Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel)
  have hcell := frame_copy16 hm' (o := 3752) (o' := 1616) (by decide) (by decide +kernel)
    (by decide +kernel) (bs := A.take 16) (by simp; omega) (take_of_bytesAt hA 16)
  refine pc_at ?_ (cont _ hK' (Regs.of_block hm' rfl rfl hR) (regIs_reg hm' rfl h26) hcell)
  rw [pc_cond hpc, labelAt r hp b17_in_code rfl]
  have h24 : (r.env m).regs .X24 = BitVec.ofNat 64 (pos + 1) := hR.1
  sym_simp
  rw [h24]
  obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  all_goals rfl

/-- **`b41`**: the padded block XORed into hasher B's zero state, `keccak_f`; then `b42`. -/
theorem seg_b41 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 64) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hR : Regs m (pos + 1) i)
    (h26 : Run.RegIs m .X26 (r.off 16)) (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 64))
    (hA0 : BytesAt m.dmem (r.off 1616) (List.replicate 200 0))
    (hblk : BytesAt m.dmem (r.off 4528) (T ++ List.replicate 72 0))
    (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b41Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := [(.X22, .lit 64)]) ⟨known_lit h22, trivial⟩
  refine blk r hp b41_in_code (List.cons_ne_nil _ _) run_b41 hwf hm fun st hm' hpc ↦ ?_
  have hK1 := Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel)
  have hxor := xorFinal hm' hwf (r := 0) (b := r.base) (sz := 4784) rfl (oA := 1616)
    (oK := 4528) (by decide) (by decide +kernel) hT (by decide) hblk
  have hz : bytesOf m.dmem (r.off 1616) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hA0
    rwa [List.length_replicate] at this
  have hxor' : BytesAt st.data.dmem (r.off 1616)
      (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)) := by
    rw [← hz]
    exact hxor
  have h0 : Run.RegIs st.data .X0 (r.off 1616) := regIs_ptr hm' rfl
  have hR1 := Regs.of_block hm' rfl rfl hR
  have h26' := regIs_reg hm' rfl h26
  refine call_then hpc hc.2.2.2.2 (r.keccakF_pre hpre hK1.1 h0 (by decide)) fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hk2, hout, hS⟩ := r.keccakF_out h0 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS (a := 1616) (n := 200) (by unfold Scratch; omega)
    (by decide) hout
  have hlen : (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)).length = 200 :=
    Keccak.length_stateBytes _
  rw [← hlen, bytesOf_of_bytesAt hxor'] at hk2
  exact pc_at (a := r.pc b42Offset) (by rw [hpc2]; rfl)
    (seg_b42 hp hpre hx hE hpos (by rw [Keccak.keccakF, Keccak.length_stateBytes]; decide) hK2
      (Regs.of_saved hS hR1) (RegIs.of_saved hS rfl h26') hk2 cont)

/-- **`b39`, `b40`**: `4528 .. 4664` zeroed, the clone's 64 buffered bytes copied there; X26 the
key again; then `b41`. -/
theorem seg_b39 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 64) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hR : Regs m (pos + 1) i)
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 64))
    (hA0 : BytesAt m.dmem (r.off 1616) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 4000) T) (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b39Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := [(.X22, .lit 64)]) ⟨known_lit h22, trivial⟩
  refine blk r hp b39_in_code (List.cons_ne_nil _ _) run_b39 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b40Offset) ((pc_false hpc).trans rfl) ?_
  refine blk r hp b40_in_code (List.cons_ne_nil _ _) (exec_after run_b39 run_b40) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  have hK2 := Keep.of_block hpre hx hE hK hm2 hwf (by decide +kernel)
  have hz := frame_write_zero hm2 (o := 4592) (n := 72) (by decide) (by decide +kernel)
  have hA0' := r.bytesAt_kept hpre hm2 hwf (by len_tac) hA0 (by decide +kernel)
  have hB' := r.bytesAt_kept hpre hm2 hwf (by omega) hB (by rw [hT]; decide +kernel)
  have h0 : Run.RegIs st2.data .X0 (r.off 4528) := regIs_ptr hm2 rfl
  have h1 : Run.RegIs st2.data .X1 (r.off 4000) := regIs_ptr hm2 rfl
  have h2 := x2_eq hm2 (c := 64) rfl (by decide)
  have h22' : Run.RegIs st2.data .X22 (BitVec.ofNat 64 64) := regIs_lit hm2 rfl
  have h26 : Run.RegIs st2.data .X26 (r.off 16) := regIs_ptr hm2 rfl
  have hR2 := Regs.of_block hm2 rfl rfl hR
  refine call_then hpc2 hc.1 (r.memcpy_pre hpre hK2.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st3 hpc3 hpost ↦ ?_
  obtain ⟨hc3, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK3 := Keep.of_call hpre hx hE hK2 hS (a := 4528) (n := 64) (by unfold Scratch; omega)
    (by decide) hout
  have hT3 : BytesAt st3.data.dmem (r.off 4528) T := copy_slice (c := 0) hc3 (by omega) hB'
  have hz3 := r.bytesAt_of_call hpre hK2.1 (a := 4528) (n := 64) (by decide) (by decide) hout
    (o := 4592) (by len_tac) (by len_tac) hz
  have hA3 := r.bytesAt_of_call hpre hK2.1 (a := 4528) (n := 64) (by decide) (by decide) hout
    (o := 1616) (by len_tac) (by len_tac) hA0'
  exact pc_at (a := r.pc b41Offset) (by rw [hpc3]; rfl)
    (seg_b41 hp hc hpre hx hE hpos hT hK3 (Regs.of_saved hS hR2) (RegIs.of_saved hS rfl h26)
      (RegIs.of_saved hS rfl h22') hA3 (BytesAt.cat hT3 hz3 (by omega)) cont)

end

end NativeRustcArm.XmssVerifyProof.Chains
