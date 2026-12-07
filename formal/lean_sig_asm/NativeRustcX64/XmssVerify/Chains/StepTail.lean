module

public import NativeRustcX64.XmssVerify.Chains.Keep
public import NativeRustcX64.InlineTh.Final

/-!
# A chain's step on x86-64, its end: the final absorb and the new value

From the padded block's bytes at `144` and the zero state of hasher B (`280`): `b48` XORs the
padded block into the state and calls `keccak_f` (`seg_b48`); `b49` copies the first 16 bytes to
the chain's value at `64`, reloads the step's registers and goes back to the step's head `b19`
or, after position 2, through `b50` to `b16` (`seg_b49`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open NativeRustcX64.InlineTh LeanVM.Protocol.KeccakHash

variable [Host] {r : Run}

@[expose] public section

/-- What follows a step that leaves the chain's value `th` of the padded `T`: from the frame's
state after `b49`, at `b19` for the next step or `b16` after position 2. -/
def StepCont (r : Run) (x E : List UInt8) (i pos : Nat) (T : List UInt8)
    (R : MachineState → Prop) : Prop :=
  ∀ m', Keep r x E i m' → Regs r m' i (pos + 1) →
    BytesAt m'.dmem (r.off 64)
      ((Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T))).take 16) →
    Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 3 then r.pc b16Offset else r.pc b19Offset⟩

end

public section

/-- **`b49`** (and `b50`): the first 16 bytes of hasher B become the chain's value, the step's
registers reloaded; on to the next step or, after position 2, to `b16`. -/
theorem seg_b49 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat} (hpos : pos ≤ 2)
    {A : List UInt8} (hA16 : 16 ≤ A.length) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h40 : r.WordAt m 40 (pos + 1).toUInt64)
    (hA : BytesAt m.dmem (r.off 280) A) (h15 : Run.RegIs m .r15 (r.off 280))
    (hbx : Run.RegIs m .rbx (Labels.label "memset").toBitVec)
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (cont : ∀ m', Keep r x E i m' → Regs r m' i (pos + 1) →
      BytesAt m'.dmem (r.off 64) (A.take 16) →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 3 then r.pc b16Offset else r.pc b19Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b49Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) 0
  have hm := match_frameS hpre hK.1 (ret := 0) (k := []) trivial
  refine blk r hp b49_in_code (List.cons_ne_nil _ _) run_b49 hwf (fun _ h ↦ nomatch h) hm
    fun st hm' hpc ↦ ?_
  have hK' := Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel) rfl
  have hcell := frame_copy16 hm' (o := 64) (o' := 280) (by decide) (by decide +kernel)
    (by decide +kernel) (bs := A.take 16) (by simp; omega) (take_of_bytesAt hA 16)
  have hR : Regs r st.data i (pos + 1) := by
    refine ⟨⟨regIs_reg hm' rfl h15, regIs_reg hm' rfl hbx, regIs_reg hm' rfl h12, ?_,
      regIs_ptr hm' rfl⟩, ?_, ?_⟩
    · unfold Run.RegIs reg
      rw [hm'.regs .r13 _ rfl, load_word hK.2.1.2.2.2]
    · unfold Run.RegIs reg
      rw [hm'.regs .rdx _ rfl, load_word hK.2.2.2]
      rfl
    · unfold Run.RegIs reg
      rw [hm'.regs .r14 _ rfl, load_word h40]
      rfl
  have h40' : (r.env m).load 0 40 8 = (pos + 1).toUInt64.toBitVec :=
    load_word (vars := fun _ ↦ 0) (ret := 0) h40
  have hpc' : st.pc = if pos + 1 = 3 then r.pc b50Offset else r.pc b19Offset := by
    rw [pc_cond hpc, labelAt r hp b19_in_code rfl]
    sym_simp
    rw [h40']
    obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
    all_goals rfl
  by_cases h3 : pos + 1 = 3
  · simp only [h3, ↓reduceIte] at hpc'
    refine pc_at hpc' ?_
    have hwf2 := r.frame_wf hpre hK'.1.2.2.2 (fun _ ↦ 0) 0
    have hm2 := match_frameS hpre hK'.1 (ret := 0) (k := []) trivial
    refine blk r hp b50_in_code (List.cons_ne_nil _ _) run_b50 hwf2 (fun _ h ↦ nomatch h) hm2
      fun st2 hm3 hpc2 ↦ ?_
    refine pc_at (hpc2.trans (labelAt r hp b16_in_code rfl)) ?_
    have := cont _ (Keep.of_block hpre hx hE hK' hm3 hwf2 (by decide +kernel) rfl)
      ⟨⟨regIs_reg hm3 rfl hR.1.1, regIs_reg hm3 rfl hR.1.2.1, regIs_reg hm3 rfl hR.1.2.2.1,
        regIs_reg hm3 rfl hR.1.2.2.2.1, regIs_reg hm3 rfl hR.1.2.2.2.2⟩,
        regIs_reg hm3 rfl hR.2.1, regIs_reg hm3 rfl hR.2.2⟩
      (r.bytesAt_kept hpre hm3 hwf2 (by simp; omega) hcell (by
        rw [List.length_take, Nat.min_eq_left hA16]; decide +kernel))
    simpa only [h3, ↓reduceIte] using this
  · simp only [h3, ↓reduceIte] at hpc'
    have := cont _ hK' hR hcell
    simp only [h3, ↓reduceIte] at this
    exact pc_at hpc' this

/-- **`b48`**: the padded block XORed into hasher B's zero state, `keccak_f`; then `b49`. -/
theorem seg_b48 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 64) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 64))
    (h15 : Run.RegIs m .r15 (r.off 280))
    (hbx : Run.RegIs m .rbx (Labels.label "memset").toBitVec)
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h40 : r.WordAt m 40 (pos + 1).toUInt64)
    (hA0 : BytesAt m.dmem (r.off 280) (List.replicate 200 0))
    (hblk : BytesAt m.dmem (r.off 144) (T ++ List.replicate 72 0))
    (cont : StepCont r x E i pos T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b48Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b49Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b49Offset).toBitVec)
    (k := [(.r14, .lit 64), (.r15, .ptr 0 280)]) ⟨known_lit h14, known_ptr h15, trivial⟩
  refine blk r hp b48_in_code (List.cons_ne_nil _ _) run_b48 hwf (fun _ _ ↦ rfl) hm
    fun st hm' hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm' hwf (by decide +kernel) rfl
  have hxor := xorFinal hm' hwf (r := 0) (b := r.base) (sz := frameRegion) rfl (oA := 280)
    (oK := 144) (by decide) (by decide +kernel) hT (by decide) hblk
  have hz : bytesOf m.dmem (r.off 280) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hA0
    rwa [List.length_replicate] at this
  have hxor' : BytesAt st.data.dmem (r.off 280)
      (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)) := by
    rw [← hz]
    exact hxor
  have h0 : Run.RegIs st.data .rdi (r.off 280) := regIs_ptr hm' rfl
  have h15' : Run.RegIs st.data .r15 (r.off 280) := regIs_ptr hm' rfl
  have h40' := r.bytesAt_kept hpre hm' hwf (by simp [NativeRustc.length_wordBytes]) h40
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  refine call_then hpc hc.2.2.2.2 (r.keccakF_pre hpre hK1.1 h0 (by decide))
    fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hk2, hout, hS⟩ := r.keccakF_out h0 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 280) (n := 200)
    (by unfold Scratch; omega) (by decide) hout
  have hlen : (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)).length = 200 :=
    Keccak.length_stateBytes _
  rw [← hlen, bytesOf_of_bytesAt hxor'] at hk2
  exact pc_at (a := r.pc b49Offset) (by rw [hpc2]; rfl)
    (seg_b49 hp hpre hx hE hpos (by rw [Keccak.keccakF, Keccak.length_stateBytes]; decide) hK2
      (kept_of_call hpre hK1.1 (a := 280) (n := 200) (by unfold Scratch; omega) (by decide) hout
        (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h40')
      hk2 (RegIs.of_saved hS rfl h15') (RegIs.of_saved hS rfl (regIs_reg hm' rfl hbx))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h12)) cont)

end

end NativeRustcX64.XmssVerifyProof.Chains
