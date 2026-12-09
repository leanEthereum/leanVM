module

public import NativeRustcX64.XmssVerify.Chains.Keep
public import NativeRustcX64.InlineTh.Final

/-!
# A chain's step on x86-64, its end: the final absorb and the new value

From the padded block's bytes at `224` and the hasher's zero state at `704`: `b43` XORs the padded
block into the state and calls `keccak_f` (`seg_b43`); `b44` copies the state's first 18 bytes to
the chain's value at `112`, reloads the position and goes back to the step's head `b14` or, after
position 2, through `b45` to `b11` (`seg_b44`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open NativeRustcX64.InlineTh LeanVM.Protocol.KeccakHash

variable [Host] {r : Run}

@[expose] public section

/-- What follows a step of chain `i` from position `j` that leaves the first 18 bytes of the
padded `T` absorbed into the zero state at `112`: from there, at `b14` for the next step or `b11`
after position 2. -/
def StepCont (r : Run) (x E : List UInt8) (i j : Nat) (T : List UInt8)
    (R : MachineState → Prop) : Prop :=
  ∀ m', Keep r x E i m' → Regs r m' (j + 1) →
    BytesAt m'.dmem (r.off 112)
      ((Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T))).take 18) →
    Eventually (step1 Host.exe) R ⟨m', if j + 1 = 3 then r.pc b11Offset else r.pc b14Offset⟩

end

public section

omit [Host] in
/-- The first 18 bytes of `A` from the words at `704`, `712` and the low two bytes of `720`. -/
theorem value18 (A : List UInt8) :
    A.take 18 = A.take 16 ++ (A.drop 16).take 2 := by
  rw [show 18 = 16 + 2 from rfl, List.take_add]

/-- **`b44`** (and `b45`): the first 18 bytes of the state become the chain's value, the position
reloaded; on to the next step or, after position 2, to `b11`. -/
theorem seg_b44 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 72) (hE : E.length ≤ 1296) {i j : Nat} (hj : j ≤ 2)
    {A : List UInt8} (hA18 : 18 ≤ A.length) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h48 : r.WordAt m 48 (j + 1).toUInt64)
    (hA : BytesAt m.dmem (r.off 704) A) (h12 : Run.RegIs m .r12 (r.off 704))
    (h13 : Run.RegIs m .r13 (Labels.label "memcpy").toBitVec)
    (h14 : Run.RegIs m .r14 (Labels.label "memset").toBitVec)
    (cont : ∀ m', Keep r x E i m' → Regs r m' (j + 1) → BytesAt m'.dmem (r.off 112) (A.take 18) →
      Eventually (step1 Host.exe) R ⟨m', if j + 1 = 3 then r.pc b11Offset else r.pc b14Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b44Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) 0
  have hm := match_frameS hpre hK.1 (ret := 0) (k := []) trivial
  refine blk r hp b44_in_code (List.cons_ne_nil _ _) run_b44 hwf (fun _ h ↦ nomatch h) hm
    fun st hm' hpc ↦ ?_
  have hK' := Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel) rfl
  have hlo := frame_copiesLoads hm' (o := 112) (o' := 704) (n := 16) (by decide) (by decide +kernel)
    (bs := A.take 16) (by simp; omega) (take_of_bytesAt hA 16)
  have hhi := frame_write_val hm' (o := 128) (n := 2) (v := .un .trunc .W16 (.load 0 720 8))
    (by decide) (by decide +kernel)
  have hslice : BytesAt m.dmem (r.off 720) ((A.drop 16).take 2) := by
    have := BytesAt.slice hA 16 2
    rwa [Run.off_add] at this
  have e2 : (List.range 2).map (byteOf ((Sym.un .trunc .W16 (.load 0 720 8)).eval (r.env m))) =
      (A.drop 16).take 2 := by
    rw [← bytes_load (env := r.env m) (r := 0) (o := 720) (n := 2) (by simp; omega) (by decide) hslice]
    refine List.map_congr_left fun u hu ↦ ?_
    have hu : u < 2 := List.mem_range.mp hu
    show byteOf (UnOp.apply .trunc .W16 ((r.env m).load 0 720 8)) u = _
    rw [byteOf_trunc16 _ hu, byteOf_load (by omega) (by decide), byteOf_load hu (by decide)]
  rw [e2] at hhi
  have hcell : BytesAt st.data.dmem (r.off 112) (A.take 18) := by
    rw [value18]
    exact BytesAt.cat hlo hhi (by simp; omega)
  have hR : Regs r st.data (j + 1) := by
    refine ⟨?_, regIs_reg hm' rfl h12, regIs_reg hm' rfl h13, regIs_reg hm' rfl h14,
      regIs_ptr hm' rfl⟩
    unfold Run.RegIs reg
    rw [hm'.regs .rbx _ rfl, load_word h48]
    rfl
  have h48' : (r.env m).load 0 48 8 = (j + 1).toUInt64.toBitVec :=
    load_word (vars := fun _ ↦ 0) (ret := 0) h48
  have hpc' : st.pc = if j + 1 = 3 then r.pc b45Offset else r.pc b14Offset := by
    rw [pc_cond hpc, labelAt r hp b14_in_code rfl]
    sym_simp
    rw [h48']
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals rfl
  by_cases h3 : j + 1 = 3
  · simp only [h3, ↓reduceIte] at hpc'
    refine pc_at hpc' ?_
    have hwf2 := r.frame_wf hpre hK'.1.2.2.2 (fun _ ↦ 0) 0
    have hm2 := match_frameS hpre hK'.1 (ret := 0) (k := []) trivial
    refine blk r hp b45_in_code (List.cons_ne_nil _ _) run_b45 hwf2 (fun _ h ↦ nomatch h) hm2
      fun st2 hm3 hpc2 ↦ ?_
    refine pc_at (hpc2.trans (labelAt r hp b11_in_code rfl)) ?_
    have := cont _ (Keep.of_block hpre hx hE hK' hm3 hwf2 (by decide +kernel) rfl)
      ⟨regIs_reg hm3 rfl hR.1, regIs_reg hm3 rfl hR.2.1, regIs_reg hm3 rfl hR.2.2.1,
        regIs_reg hm3 rfl hR.2.2.2.1, regIs_reg hm3 rfl hR.2.2.2.2⟩
      (r.bytesAt_kept hpre hm3 hwf2 (by simp; omega) hcell (by
        rw [List.length_take, Nat.min_eq_left hA18]; decide +kernel))
    simpa only [h3, ↓reduceIte] using this
  · simp only [h3, ↓reduceIte] at hpc'
    have := cont _ hK' hR hcell
    simp only [h3, ↓reduceIte] at this
    exact pc_at hpc' this

/-- **`b43`**: the padded block XORed into the hasher's zero state, `keccak_f`; then `b44`. -/
theorem seg_b43 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h48 : r.WordAt m 48 (j + 1).toUInt64)
    (hbx : Run.RegIs m .rbx (BitVec.ofNat 64 58)) (h12 : Run.RegIs m .r12 (r.off 704))
    (h13 : Run.RegIs m .r13 (Labels.label "memcpy").toBitVec)
    (h14 : Run.RegIs m .r14 (Labels.label "memset").toBitVec)
    (hZ : BytesAt m.dmem (r.off 704) (List.replicate 200 0))
    (hblk : BytesAt m.dmem (r.off 224) (T ++ List.replicate 78 0))
    (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b43Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b44Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b44Offset).toBitVec)
    (k := [(.rbx, .lit 58), (.r12, .ptr 0 704)]) ⟨known_lit hbx, known_ptr h12, trivial⟩
  refine blk r hp b43_in_code (List.cons_ne_nil _ _) run_b43 hwf (fun _ _ ↦ rfl) hm
    fun st hm' hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm' hwf (by decide +kernel) rfl
  have hxor := xorFinal hm' hwf (r := 0) (b := r.base) (sz := frameRegion) rfl (oA := 704)
    (oK := 224) (by decide) (by decide +kernel) hT (by decide) hblk
  have hz : bytesOf m.dmem (r.off 704) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hZ
    rwa [List.length_replicate] at this
  have hxor' : BytesAt st.data.dmem (r.off 704)
      (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)) := by
    rw [← hz]
    exact hxor
  have h0 : Run.RegIs st.data .rdi (r.off 704) := regIs_ptr hm' rfl
  have h48' := r.bytesAt_kept hpre hm' hwf (by simp [NativeRustc.length_wordBytes]) h48
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  refine call_then hpc hc.2.2.2.2.2 (r.keccakF_pre hpre hK1.1 h0 (by decide))
    fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hk2, hout, hS⟩ := r.keccakF_out h0 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 704) (n := 200)
    (by unfold Scratch; omega) (by decide) hout
  have hlen : (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)).length = 200 :=
    Keccak.length_stateBytes _
  rw [← hlen, bytesOf_of_bytesAt hxor'] at hk2
  exact pc_at (a := r.pc b44Offset) (by rw [hpc2]; rfl)
    (seg_b44 hp hpre hx hE hj (by rw [Keccak.keccakF, Keccak.length_stateBytes]; decide) hK2
      (kept_of_call hpre hK1.1 (a := 704) (n := 200) (by unfold Scratch; omega) (by decide) hout
        (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h48')
      hk2 (RegIs.of_saved hS rfl (regIs_ptr hm' rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h13))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h14)) cont)

end

end NativeRustcX64.XmssVerifyProof.Chains
