module

public import NativeRustcX64.XmssVerify.Chains.Keep
public import NativeRustcX64.InlineTh.Final

/-!
# A chain's step on x86-64, its end: the final absorb and the new value

From the padded block's bytes at `304` and the hasher's zero state copied to `440`: `b41` XORs
the padded block into the state and calls `keccak_f` (`seg_b41`); `b42` copies the state's first
20 bytes to the chain's value at `240`, reloads the position from `56` and goes back to the step's
head `b14` or, after position 2, through `b43` to `b11` (`seg_b42`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open NativeRustcX64.InlineTh LeanVM.Protocol.KeccakHash

variable [Host] {r : Run}

@[expose] public section

/-- What follows a step of chain `i` from position `j` that leaves the first 20 bytes of the
padded `T` absorbed into the zero state at `240`: from there, at `b14` for the next step or `b11`
after position 2. -/
def StepCont (r : Run) (x E : List UInt8) (i j : Nat) (T : List UInt8)
    (R : MachineState → Prop) : Prop :=
  ∀ m', Keep r x E i m' → Regs r m' (j + 1) →
    BytesAt m'.dmem (r.off 240)
      ((Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T))).take 20) →
    Eventually (step1 Host.exe) R ⟨m', if j + 1 = 3 then r.pc b11Offset else r.pc b14Offset⟩

end

public section

omit [Host] in
/-- The first 20 bytes of `A` from the words at `440`, `448` and the dword at `456`. -/
theorem value20 (A : List UInt8) :
    A.take 20 = A.take 16 ++ (A.drop 16).take 4 := by
  rw [show 20 = 16 + 4 from rfl, List.take_add]

/-- **`b42`** (and `b43`): the first 20 bytes of the state become the chain's value, the position
reloaded; on to the next step or, after position 2, to `b11`. -/
theorem seg_b42 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {A : List UInt8} (hA20 : 20 ≤ A.length) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h56 : r.WordAt m 56 (j + 1).toUInt64)
    (hA : BytesAt m.dmem (r.off 440) A)
    (hbp : Run.RegIs m .rbp (Labels.label "memset").toBitVec)
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h13 : Run.RegIs m .r13 (r.off 1336))
    (cont : ∀ m', Keep r x E i m' → Regs r m' (j + 1) → BytesAt m'.dmem (r.off 240) (A.take 20) →
      Eventually (step1 Host.exe) R ⟨m', if j + 1 = 3 then r.pc b11Offset else r.pc b14Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b42Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) 0
  have hm := match_frameS hpre hK.1 (ret := 0) (k := []) trivial
  refine blk r hp b42_in_code (List.cons_ne_nil _ _) run_b42 hwf (fun _ h ↦ nomatch h) hm
    fun st hm' hpc ↦ ?_
  have hK' := Keep.of_block hpre hx hE hK hm' hwf (by native_decide) rfl
  have hlo := frame_copiesLoads hm' (o := 240) (o' := 440) (n := 16) (by native_decide) (by native_decide)
    (bs := A.take 16) (by simp; omega) (take_of_bytesAt hA 16)
  have hhi := frame_copiesLoads hm' (o := 256) (o' := 456) (n := 4) (by native_decide) (by native_decide)
    (bs := (A.drop 16).take 4) (by simp; omega) (by
      have := BytesAt.slice hA 16 4
      rwa [Run.off_add] at this)
  have hcell : BytesAt st.data.dmem (r.off 240) (A.take 20) := by
    rw [value20]
    exact BytesAt.cat hlo hhi (by simp; omega)
  have hR : Regs r st.data (j + 1) := by
    refine ⟨?_, regIs_reg hm' rfl hbp, regIs_reg hm' rfl h12, regIs_reg hm' rfl h13,
      regIs_ptr hm' rfl⟩
    unfold Run.RegIs reg
    rw [hm'.regs .rbx _ rfl, load_word h56]
    rfl
  have h56' : (r.env m).load 0 56 8 = (j + 1).toUInt64.toBitVec :=
    load_word (vars := fun _ ↦ 0) (ret := 0) h56
  have hpc' : st.pc = if j + 1 = 3 then r.pc b43Offset else r.pc b14Offset := by
    rw [pc_cond hpc, labelAt r hp b14_in_code rfl]
    sym_simp
    rw [h56']
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals rfl
  by_cases h3 : j + 1 = 3
  · simp only [h3, ↓reduceIte] at hpc'
    refine pc_at hpc' ?_
    have hwf2 := r.frame_wf hpre hK'.1.2.2.2 (fun _ ↦ 0) 0
    have hm2 := match_frameS hpre hK'.1 (ret := 0) (k := []) trivial
    refine blk r hp b43_in_code (List.cons_ne_nil _ _) run_b43 hwf2 (fun _ h ↦ nomatch h) hm2
      fun st2 hm3 hpc2 ↦ ?_
    refine pc_at (hpc2.trans (labelAt r hp b11_in_code rfl)) ?_
    have := cont _ (Keep.of_block hpre hx hE hK' hm3 hwf2 (by native_decide) rfl)
      ⟨regIs_reg hm3 rfl hR.1, regIs_reg hm3 rfl hR.2.1, regIs_reg hm3 rfl hR.2.2.1,
        regIs_reg hm3 rfl hR.2.2.2.1, regIs_reg hm3 rfl hR.2.2.2.2⟩
      (r.bytesAt_kept hpre hm3 hwf2 (by simp; omega) hcell (by
        rw [List.length_take, Nat.min_eq_left hA20]; native_decide))
    simpa only [h3, ↓reduceIte] using this
  · simp only [h3, ↓reduceIte] at hpc'
    have := cont _ hK' hR hcell
    simp only [h3, ↓reduceIte] at this
    exact pc_at hpc' this

/-- **`b41`**: the padded block XORed into the hasher's zero state copied to `440`, `keccak_f`;
then `b42`. -/
theorem seg_b41 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 62) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h56 : r.WordAt m 56 (j + 1).toUInt64)
    (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 62)) (hbx : Run.RegIs m .rbx (r.off 440))
    (hbp : Run.RegIs m .rbp (Labels.label "memset").toBitVec)
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h13 : Run.RegIs m .r13 (r.off 1336))
    (hZ : BytesAt m.dmem (r.off 440) (List.replicate 200 0))
    (hblk : BytesAt m.dmem (r.off 304) (T ++ List.replicate 74 0))
    (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b41Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b42Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b42Offset).toBitVec)
    (k := [(.r14, .lit 62), (.rbx, .ptr 0 440)]) ⟨known_lit h14, known_ptr hbx, trivial⟩
  refine blk r hp b41_in_code (List.cons_ne_nil _ _) run_b41 hwf (fun _ _ ↦ rfl) hm
    fun st hm' hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm' hwf (by native_decide) rfl
  have hxor := xorFinal hm' hwf (r := 0) (b := r.base) (sz := frameRegion) rfl (oA := 440)
    (oK := 304) (by native_decide) (by native_decide) hT (by native_decide) hblk
  have hz : bytesOf m.dmem (r.off 440) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hZ
    rwa [List.length_replicate] at this
  have hxor' : BytesAt st.data.dmem (r.off 440)
      (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)) := by
    rw [← hz]
    exact hxor
  have h0 : Run.RegIs st.data .rdi (r.off 440) := regIs_ptr hm' rfl
  have h56' := r.bytesAt_kept hpre hm' hwf (by simp [NativeRustc.length_wordBytes]) h56
    (by rw [NativeRustc.length_wordBytes]; native_decide)
  refine call_then hpc hc.keccakF (r.keccakF_pre hpre hK1.1 h0 (by native_decide))
    fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hk2, hout, hS⟩ := r.keccakF_out h0 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 440) (n := 200)
    (by unfold Scratch; omega) (by native_decide) hout
  have hlen : (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)).length = 200 :=
    Keccak.length_stateBytes _
  rw [← hlen, bytesOf_of_bytesAt hxor'] at hk2
  exact pc_at (a := r.pc b42Offset) (by rw [hpc2]; rfl)
    (seg_b42 hp hpre hx hE hj (by rw [Keccak.keccakF, Keccak.length_stateBytes]; native_decide) hK2
      (kept_of_call hpre hK1.1 (a := 440) (n := 200) (by unfold Scratch; omega) (by native_decide) hout
        (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h56')
      hk2 (RegIs.of_saved hS rfl (regIs_reg hm' rfl hbp))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h12))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h13)) cont)

end

end NativeRustcX64.XmssVerifyProof.Chains
