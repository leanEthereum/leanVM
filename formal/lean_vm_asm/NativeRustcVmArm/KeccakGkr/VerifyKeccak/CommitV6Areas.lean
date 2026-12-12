module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Base

/-! `first_claim` writes only to the scalar slot and the first scratch row. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcVmArm.Ring NativeRustcVmArm.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakOutputWords keccakInputWords)
open NativeRustcVm (Region InAny EWsAt)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes scratchBytes wordEqOff)

public section

variable [Labels] {m0 m m' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

@[expose] public def firstWriteRegions (m0 : MachineData) : List Region :=
  [⟨loc m0 936, 8 + claimBytes⟩, ⟨scA m0, weightsBytes⟩]

@[expose] public def firstReadRegions (m0 : MachineData) (inst : Array EW) : List Region :=
  [ewsRegion (instA m0) inst.size, ewsRegion (loc m0 152) keccakSegmentBits,
    ewsRegion (owAddr m0) keccakOutputWords, outputWindowsRegion, ⟨loc m0 0, 16⟩]

omit [Labels] in
private theorem locals_apart (h : StackOk m0 verifyKeccakStack) {o n p l : Nat}
    (ho : o ≤ 2576) (hp : p ≤ 2576) (hsep : o + n ≤ p ∨ p + l ≤ o) :
    Apart (loc m0 o) n (loc m0 p) l := by
  unfold Apart
  rw [loc_nat h ho, loc_nat h hp]
  omega

private theorem scratch_ok (h : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) :
    (⟨scA m0, scratchBytes⟩ : Region).Ok m.dmem :=
  outer_ok (mainAreas h) hb (.inl (by simp [outputs]))

private theorem scratch_apart (h : VerifyKeccakPre a s inst values m0) {r : Region}
    (hr : r ∈ inputs a inst values m0) : Apart (scA m0) scratchBytes r.addr r.size :=
  Areas.apart_rs (mainAreas h) (w := ⟨scA m0, scratchBytes⟩) (by simp [outputs]) hr

/-- The caller's scratch and readonly inputs supply the callee's regions; the other three live in the frame. -/
theorem commit_first_areas (h : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) :
    Areas m firstClaimStack (firstWriteRegions m0) (firstReadRegions m0 inst) := by
  have ha := mainAreas h
  have c := commit_ctx h
  have hat := commit_at h hb
  have hle : 2576 + firstClaimStack ≤ verifyKeccakStack := by decide
  have hsc : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hip : ewsRegion (instA m0) inst.size ∈ inputs a inst values m0 := by simp [inputs]
  have hwin : outputWindowsRegion ∈ inputs a inst values m0 := by simp [inputs]
  have hscS := Areas.apart_stack ha hsc
  have hok := scratch_ok h hb
  have hlocals {o n : Nat} (hn : o + n ≤ 2576) := loc_ok h.1 hb hn
  have hscCall := c.apart hat hle hscS
  have hscFrame {o n : Nat} (hn : o + n ≤ 2576) := loc_apart h.1 hscS hn
  have hscLow := NativeRustcVm.Apart.mono hscCall (Nat.le_refl _)
    (Nat.add_le_add_left (by decide : weightsBytes ≤ scratchBytes) _) (Nat.le_refl _) (Nat.le_refl _)
  have hlw := hscFrame (o := 936) (n := 8 + claimBytes) (by decide)
  have hwords_of {x : BitVec 64} {n : Nat} (hh : Apart x n (scA m0) scratchBytes) :
      Apart x n (owAddr m0) (16 * keccakOutputWords) := by
    have hn : (scA m0).toNat + scratchBytes ≤ 2 ^ 64 := hok.2
    have he : 142336 + 16 * keccakOutputWords ≤ scratchBytes := by decide
    have hlt : 142336 < scratchBytes := by decide
    change Apart x n (scA m0 + BitVec.ofNat 64 142336) (16 * keccakOutputWords)
    rw [Apart, NativeRustcVm.toNat_add_ofNat (by omega)]
    unfold Apart at hh
    omega
  have hlow_of {x : BitVec 64} {n : Nat} (hh : Apart (scA m0) scratchBytes x n) :
      Apart (scA m0) weightsBytes x n :=
    NativeRustcVm.Apart.mono hh (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) (Nat.le_refl _) (Nat.le_refl _)
  have hrowApart : Apart (scA m0) weightsBytes (owAddr m0) (16 * keccakOutputWords) := by
    have hn : (scA m0).toNat + scratchBytes ≤ 2 ^ 64 := hok.2
    have he : 142336 < scratchBytes := by decide
    unfold Apart
    change (scA m0).toNat + weightsBytes ≤ (scA m0 + BitVec.ofNat 64 142336).toNat ∨ _
    rw [NativeRustcVm.toNat_add_ofNat (by omega)]
    exact .inl (Nat.add_le_add_left (by decide) _)
  have hrowOk : (ewsRegion (owAddr m0) keccakOutputWords).Ok m.dmem :=
    ⟨hok.1.sub (by decide : 142336 + 16 * keccakOutputWords ≤ scratchBytes),
      hok.2.sub (by decide : 142336 + 16 * keccakOutputWords ≤ scratchBytes)⟩
  change Areas m firstClaimStack
    [⟨loc m0 936, 8 + claimBytes⟩, ⟨scA m0, weightsBytes⟩]
    [ewsRegion (instA m0) inst.size, ⟨loc m0 152, 16⟩, ewsRegion (owAddr m0) keccakOutputWords,
      outputWindowsRegion, ⟨loc m0 0, 16⟩]
  unfold Areas
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlocals (by decide)
    · exact ⟨hok.1.mono (by change weightsBytes ≤ scratchBytes; decide),
        hok.2.mono (by change weightsBytes ≤ scratchBytes; decide)⟩
    · exact outer_ok ha hb (.inr hip)
    · exact hlocals (by decide)
    · exact hrowOk
    · exact outer_ok ha hb (.inr hwin)
    · exact hlocals (by decide)
  · simp only [NativeRustcVm.disjoint_cons_iff, NativeRustcVm.disjoint_nil, and_true, List.mem_cons,
      List.not_mem_nil, or_false, stackRegion]
    refine ⟨?_, ?_⟩
    · rintro r (rfl | rfl)
      · exact stack_apart_loc h.1 hb (by decide) (by change 936 + (8 + claimBytes) ≤ 2576; decide)
      · exact hscLow.symm
    · refine ⟨?_, fun _ hf ↦ hf.elim⟩
      rintro r rfl
      exact (hlow_of (x := loc m0 936) (n := 8 + claimBytes) hlw).symm
  · intro w hw r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
    rcases hw with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [stackRegion, ewsRegion, Region.addr, Region.size]
    · exact (c.apart hat hle (Areas.stack_rs ha hip).symm).symm
    · exact stack_apart_loc h.1 hb (by decide) (by decide)
    · exact (hwords_of hscCall.symm)
    · exact (c.apart hat hle (Areas.stack_rs ha hwin).symm).symm
    · exact stack_apart_loc h.1 hb (by decide) (by decide)
    · exact (loc_apart h.1 (Areas.stack_rs ha hip).symm (by decide)).symm
    · exact locals_apart h.1 (by decide) (by decide) (Or.inr (by decide))
    · exact hwords_of (x := loc m0 936) (n := 8 + claimBytes) hlw.symm
    · exact (loc_apart h.1 (Areas.stack_rs ha hwin).symm (by decide)).symm
    · exact locals_apart h.1 (by decide) (by decide) (Or.inr (by decide))
    · exact hlow_of (scratch_apart h hip)
    · exact hlow_of (hscFrame (by decide))
    · exact hrowApart
    · exact hlow_of (scratch_apart h hwin)
    · exact hlow_of (hscFrame (by decide))

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
