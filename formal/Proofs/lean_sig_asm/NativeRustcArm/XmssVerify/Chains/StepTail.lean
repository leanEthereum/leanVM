module

public import NativeRustcArm.XmssVerify.Chains.Keep
public import NativeRustcArm.InlineTh.Final

/-!
# A chain's step, its end: the finalize's state, the padded block, the new value

From hasher A's 62 buffered bytes `T` at `3056` and its zero state at `2856`: `b29`, `b25`, `b32`
count the buffer and copy the state to `6168` (`seg_b29`), `b33`, `b34` zero the block at `6368`
and copy `T` into it (`seg_b33`), `b35` pads it, XORs it into the state and calls `keccak_f`
(`seg_b35`), `b36` copies the first 20 bytes to the chain's value at `6088` and goes back to the
step's head `b12` or on to `b37` (`seg_b36`), which jumps to the chain's end `b9` (`seg_b37`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open NativeRustcArm.InlineTh

@[expose] public section

/-- The low `n` bytes of a word. -/
theorem bytes_low (x : BitVec 64) {n : Nat} (h : n ≤ 8) :
    (List.range n).map (byteOf x) = ((List.range 8).map (byteOf x)).take n := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

variable [NativeRustcArm.Host] {r : Run}

/-- What follows a step that leaves the chain's value the first 20 bytes of the hash of the padded
`T`: from the frame's state after `b36`, at `b12` for the next step or `b37` after position 2. -/
def StepCont (r : Run) (x E : List UInt8) (pos i : Nat) (T : List UInt8)
    (R : MachineState → Prop) : Prop :=
  ∀ m', Keep r x E m' → Pos r m' (pos + 1) i →
    BytesAt m'.dmem (r.off 6088)
      ((Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T))).take 20) →
    Eventually (step1 NativeRustcArm.Host.exe) R
      ⟨m', if pos + 1 = 3 then r.pc b37Offset else r.pc b12Offset⟩

/-- **`b37`**: on to the chain's end `b9`. -/
theorem seg_b37 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 80) (hE : E.length ≤ 1600) {pos i : Nat} {v : List UInt8}
    (hv : v.length = 20) {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m)
    (hP : Pos r m pos i)
    (hval : BytesAt m.dmem (r.off 6088) v)
    (cont : ∀ m', Keep r x E m' → Pos r m' pos i →
      BytesAt m'.dmem (r.off 6088) v →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b9Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b37Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b37_in_code (List.cons_ne_nil _ _) run_b37 hwf hm fun st hm' hpc ↦ ?_
  exact pc_at (hpc.trans (labelAt r hp b9_in_code rfl))
    (cont _ (Keep.of_block hpre hx hE hK hm' hwf (by native_decide))
      (Pos.of_block hpre hm' hwf rfl rfl (by native_decide) hP)
      (r.bytesAt_kept hpre hm' hwf (by omega) hval (by rw [hv]; native_decide)))

/-- **`b36`**: the first 20 bytes of the finalize's state become the chain's value; on to the next
step or, after position 2, to `b37`. -/
theorem seg_b36 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 80) (hE : E.length ≤ 1600) {pos i : Nat} (hpos : pos ≤ 2)
    {K : List UInt8} (hK24 : 24 ≤ K.length) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E m) (hP : Pos r m (pos + 1) i) (hA : BytesAt m.dmem (r.off 6168) K)
    (cont : ∀ m', Keep r x E m' → Pos r m' (pos + 1) i →
      BytesAt m'.dmem (r.off 6088) (K.take 20) →
      Eventually (step1 NativeRustcArm.Host.exe) R
        ⟨m', if pos + 1 = 3 then r.pc b37Offset else r.pc b12Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b36Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b36_in_code (List.cons_ne_nil _ _) run_b36 hwf hm fun st hm' hpc ↦ ?_
  have hK' := Keep.of_block hpre hx hE hK hm' hwf (by native_decide)
  have v1 := frame_copy16 hm' (o := 6088) (o' := 6168) (by native_decide) (by native_decide)
    (by native_decide) (bs := K.take 16) (by simp; omega) (take_of_bytesAt hA 16)
  have v2 := frame_write_val hm' (o := 6104) (n := 4) (v := .load 0 6184 8) (by native_decide)
    (by native_decide)
  have hb8 : BytesAt m.dmem (r.off 6184) ((K.drop 16).take 8) := by
    have := BytesAt.slice hA 16 8
    rwa [r.off_add] at this
  rw [show Sym.eval (r.env m) (.load 0 6184 8) = (r.env m).load 0 6184 8 from rfl,
    bytes_low _ (by decide : 4 ≤ 8), bytes_load hb8 (by simp; omega) (by native_decide), List.take_take,
    Nat.min_eq_left (by native_decide)] at v2
  have hval : BytesAt st.data.dmem (r.off 6088) (K.take 20) := by
    rw [show K.take 20 = K.take 16 ++ (K.drop 16).take 4 from List.take_add (i := 16) (j := 4)]
    exact BytesAt.cat v1 v2 (by simp; omega)
  refine pc_at ?_ (cont _ hK' (Pos.of_block hpre hm' hwf rfl rfl (by native_decide) hP) hval)
  rw [pc_cond hpc, labelAt r hp b12_in_code rfl]
  have h27 : (r.env m).regs .X27 = BitVec.ofNat 64 (pos + 1) := hP.x27
  sym_simp
  rw [h27]
  obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  all_goals rfl

/-- **`b35`**: the padded block XORed into the finalize's zero state, `keccak_f`; then `b36`. -/
theorem seg_b35 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 62) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos r m (pos + 1) i)
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 62))
    (hA0 : BytesAt m.dmem (r.off 6168) (List.replicate 200 0))
    (hblk : BytesAt m.dmem (r.off 6368) (T ++ List.replicate 74 0))
    (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b35Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := [(.X22, .lit 62)]) ⟨known_lit h22, trivial⟩
  refine blk r hp b35_in_code (List.cons_ne_nil _ _) run_b35 hwf hm fun st hm' hpc ↦ ?_
  have hK1 := Keep.of_block hpre hx hE hK hm' hwf (by native_decide)
  have hxor := xorFinal hm' hwf (r := 0) (b := r.base) (sz := 6608) rfl (oA := 6168)
    (oK := 6368) (by native_decide) (by native_decide) hT (by native_decide) hblk
  have hz : bytesOf m.dmem (r.off 6168) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hA0
    rwa [List.length_replicate] at this
  have hxor' : BytesAt st.data.dmem (r.off 6168)
      (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)) := by
    rw [← hz]
    exact hxor
  have h0 : Run.RegIs st.data .X0 (r.off 6168) := regIs_ptr hm' rfl
  have hP1 := Pos.of_block hpre hm' hwf rfl rfl (by native_decide) hP
  refine call_then hpc hc.keccakF (r.keccakF_pre hpre hK1.frame h0 (by native_decide))
    fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hk2, hout, hS⟩ := r.keccakF_out h0 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS (a := 6168) (n := 200) (by unfold Scratch; omega)
    (by native_decide) hout
  have hlen : (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)).length = 200 :=
    Keccak.length_stateBytes _
  rw [← hlen, bytesOf_of_bytesAt hxor'] at hk2
  exact pc_at (a := r.pc b36Offset) (by rw [hpc2]; rfl)
    (seg_b36 hp hpre hx hE hpos (by rw [Keccak.keccakF, Keccak.length_stateBytes]; native_decide) hK2
      (Pos.of_call hpre hK1.frame hS (a := 6168) (n := 200) (by unfold Scratch; omega)
        (by native_decide) hout hP1) hk2 cont)

/-- **`b33`, `b34`**: `6368 .. 6504` zeroed, A's 62 buffered bytes copied there; then `b35`. -/
theorem seg_b33 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 62) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos r m (pos + 1) i)
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 62))
    (hA0 : BytesAt m.dmem (r.off 6168) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 3056) T) (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b33Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := [(.X22, .lit 62)]) ⟨known_lit h22, trivial⟩
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) run_b33 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b34Offset) ((pc_false hpc).trans rfl) ?_
  refine blk r hp b34_in_code (List.cons_ne_nil _ _) (exec_after run_b33 run_b34) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  have hK2 := Keep.of_block hpre hx hE hK hm2 hwf (by native_decide)
  have hz := frame_write_zero hm2 (o := 6430) (n := 74) (by native_decide) (by native_decide)
  have hA0' := r.bytesAt_kept hpre hm2 hwf (by len_tac) hA0 (by native_decide)
  have hB' := r.bytesAt_kept hpre hm2 hwf (by omega) hB (by rw [hT]; native_decide)
  have h0 : Run.RegIs st2.data .X0 (r.off 6368) := regIs_ptr hm2 rfl
  have h1 : Run.RegIs st2.data .X1 (r.off 3056) := regIs_ptr hm2 rfl
  have h2 := x2_eq hm2 (c := 62) rfl (by native_decide)
  have h22' : Run.RegIs st2.data .X22 (BitVec.ofNat 64 62) := regIs_lit hm2 rfl
  have hP2 := Pos.of_block hpre hm2 hwf rfl rfl (by native_decide) hP
  refine call_then hpc2 hc.memcpy (r.memcpy_pre hpre hK2.frame h0 h1 h2 (by native_decide) (by native_decide)
    (by native_decide)) fun st3 hpc3 hpost ↦ ?_
  obtain ⟨hc3, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK3 := Keep.of_call hpre hx hE hK2 hS (a := 6368) (n := 62) (by unfold Scratch; omega)
    (by native_decide) hout
  have hT3 : BytesAt st3.data.dmem (r.off 6368) T := copy_slice (c := 0) hc3 (by omega) hB'
  have hz3 := r.bytesAt_of_call hpre hK2.frame (a := 6368) (n := 62) (by native_decide) (by native_decide) hout
    (o := 6430) (by len_tac) (by len_tac) hz
  have hA3 := r.bytesAt_of_call hpre hK2.frame (a := 6368) (n := 62) (by native_decide) (by native_decide) hout
    (o := 6168) (by len_tac) (by len_tac) hA0'
  exact pc_at (a := r.pc b35Offset) (by rw [hpc3]; rfl)
    (seg_b35 hp hc hpre hx hE hpos hT hK3 (Pos.of_call hpre hK2.frame hS (a := 6368) (n := 62) (by unfold Scratch; omega)
        (by native_decide) hout hP2) (RegIs.of_saved hS rfl h22') hA3
      (BytesAt.cat hT3 hz3 (by rw [hT])) cont)

/-- **`b29`, `b25`, `b32`**: A's `buf_len` 62, its zero state copied to `6168`; then `b33`. -/
theorem seg_b29 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 62) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos r m (pos + 1) i)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 20)) (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 20))
    (hL : BytesAt m.dmem (r.off 3192) ((List.range 8).map (byteOf (BitVec.ofNat 64 42))))
    (hA0 : BytesAt m.dmem (r.off 2856) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 3056) T) (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b29Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := [(.X21, .lit 20), (.X25, .lit 20)])
    ⟨known_lit h21, known_lit h25, trivial⟩) rfl hL
  refine blk r hp b29_in_code (List.cons_ne_nil _ _) run_b29 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b25Offset) ((pc_true hpc).trans (labelAt r hp b25_in_code rfl)) ?_
  refine blk r hp b25_in_code (List.cons_ne_nil _ _) (exec_after run_b29 run_b25) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b32Offset) ((pc_true hpc2).trans (labelAt r hp b32_in_code rfl)) ?_
  refine blk r hp b32_in_code (List.cons_ne_nil _ _) (exec_after run_b25 run_b32) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  have hK3 := Keep.of_block hpre hx hE hK hm3 hwf (by native_decide)
  have hA0' := r.bytesAt_kept hpre hm3 hwf (by len_tac) hA0 (by native_decide)
  have hB' := r.bytesAt_kept hpre hm3 hwf (by omega) hB (by rw [hT]; native_decide)
  have h0 : Run.RegIs st3.data .X0 (r.off 6168) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .X1 (r.off 2856) := regIs_ptr hm3 rfl
  have h2 := x2_eq hm3 (c := 200) rfl (by native_decide)
  have h22 : Run.RegIs st3.data .X22 (BitVec.ofNat 64 62) := regIs_lit hm3 rfl
  have hP3 := Pos.of_block hpre hm3 hwf rfl rfl (by native_decide) hP
  refine call_then hpc3 hc.memcpy (r.memcpy_pre hpre hK3.frame h0 h1 h2 (by native_decide) (by native_decide)
    (by native_decide)) fun st4 hpc4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS (a := 6168) (n := 200) (by unfold Scratch; omega)
    (by native_decide) hout
  have hA4 : BytesAt st4.data.dmem (r.off 6168) (List.replicate 200 0) :=
    copy_slice (c := 0) hc4 (by len_tac) hA0'
  have hB4 := r.bytesAt_of_call hpre hK3.frame (a := 6168) (n := 200) (by native_decide) (by native_decide) hout
    (o := 3056) (by omega) (by omega) hB'
  exact pc_at (a := r.pc b33Offset) (by rw [hpc4]; rfl)
    (seg_b33 hp hc hpre hx hE hpos hT hK4 (Pos.of_call hpre hK3.frame hS (a := 6168) (n := 200) (by unfold Scratch; omega)
        (by native_decide) hout hP3) (RegIs.of_saved hS rfl h22) hA4
      hB4 cont)

end

end NativeRustcArm.XmssVerifyProof.Chains
