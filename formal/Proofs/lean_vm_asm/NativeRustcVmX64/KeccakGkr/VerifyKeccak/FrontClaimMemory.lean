module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontTranscript

/-! Caller-owned, disjoint first-claim arguments, scratch and option result. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (off toNat_off)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes scratchBytes wordWeightsOff)
open NativeVm.Model LeanVM.Protocol.Verifier

@[expose] public section

abbrev scratchSlice (m : MachineData) (o n : Nat) : Region := ⟨off (keccakScratch m) o, n⟩
abbrev claimInst (m : MachineData) (inst : Array EW) := ewsRegion (reg m .rdx) inst.size
abbrev claimResult (m : MachineData) : Region := fLocal m runningOff (8 + claimBytes)
abbrev claimWeights (m : MachineData) : Region := ⟨keccakScratch m, weightsBytes⟩
abbrev claimWrites (m : MachineData) : List Region := [claimResult m, claimWeights m]
abbrev claimReads [Labels] (m : MachineData) (inst : Array EW) : List Region :=
  [claimInst m inst, fLocal m segmentOff 24, scratchSlice m wordWeightsOff (24 * keccakOutputWords),
    fLocal m outputValueOff 24, fLocal m committedOff 24, outputWindowsRegion, fLocal m 24 16]

end

public section

variable [Labels] {m d d' : MachineData} {a : Region} {s : TState} {inst values : Array EW} {n o : Nat}

theorem scratchWithin (h : VerifyKeccakPre a s inst values m) {i k : Nat} (hi : i < scratchBytes)
    (hk : i + k ≤ scratchBytes) : Within (scratchSlice m i k) (sRegion m) :=
  within_off (Areas.ok (outer_areas h) (List.mem_append_left _ scratch_mem)).2 hi hk

omit [Labels] in
theorem firstWithin : Within (claimWeights m) (sRegion m) :=
  ⟨le_rfl, Nat.add_le_add_left (show weightsBytes ≤ scratchBytes by native_decide) _⟩

theorem scratchApart (h : VerifyKeccakPre a s inst values m) {i j k l : Nat}
    (hi : i < scratchBytes) (hj : j < scratchBytes) (hij : i + k ≤ j ∨ j + l ≤ i) :
    NativeRustcVm.Apart (scratchSlice m i k).addr k (scratchSlice m j l).addr l := by
  have hn := (Areas.ok (outer_areas h) (List.mem_append_left _ scratch_mem)).2
  change (keccakScratch m).toNat + scratchBytes ≤ 2 ^ 64 at hn
  unfold NativeRustcVm.Apart
  simp only [toNat_off (b := keccakScratch m) (j := i) (by omega),
    toNat_off (b := keccakScratch m) (j := j) (by omega)]
  omega

theorem localOuterApart (h : VerifyKeccakPre a s inst values m) {i k : Nat}
    (hi : i < frameSize + 8) (hk : i + k ≤ frameSize + 8) {r : Region}
    (hr : r ∈ frontWrites m ∨ r ∈ outerReads m a inst values) :
    NativeRustcVm.Apart (fLocal m i k).addr k r.addr r.size := by
  have ha := outer_areas h
  exact within_apart (localWithin h.1 hi hk) (within_self r)
    (hr.elim (fun hr ↦ Apart.symm' (Areas.apart_stack ha hr)) (Areas.stack_read ha))

private theorem claimParents (h : VerifyKeccakPre a s inst values m) :
    ∀ r ∈ claimWrites m ++ claimReads m inst,
      ∃ p ∈ outerStack m :: frontWrites m ++ outerReads m a inst values, Within r p := by
  intro r hr
  simp only [claimWrites, claimReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨_, .head _, localWithin h.1 (by native_decide) (by native_decide)⟩
  · exact ⟨_, .tail _ (List.mem_append_left _ scratch_mem), firstWithin⟩
  · exact ⟨_, .tail _ (List.mem_append_right _ (by simp [claimInst, outerReads])), within_self _⟩
  · exact ⟨_, .head _, localWithin h.1 (by native_decide) (by native_decide)⟩
  · exact ⟨_, .tail _ (List.mem_append_left _ scratch_mem), scratchWithin h (by native_decide) (by native_decide)⟩
  · exact ⟨_, .head _, localWithin h.1 (by native_decide) (by native_decide)⟩
  · exact ⟨_, .head _, localWithin h.1 (by native_decide) (by native_decide)⟩
  · exact ⟨_, .tail _ (List.mem_append_right _ (by simp [outerReads, keccakTables])), within_self _⟩
  · exact ⟨_, .head _, localWithin h.1 (by native_decide) (by native_decide)⟩

theorem claimAreas (g : CallGeometry (s := s) m d a inst values firstClaimStack 16) :
    Areas d firstClaimStack (claimWrites m) (claimReads m inst) ∧
      GotAt d firstClaimStack ((claimWrites m ++ claimReads m inst).map fun r ↦ (r.addr, r.size)) ["memcpy", "memset"] := by
  refine ⟨g.areas (claimParents g.outer) ?_ ?_ ?_, g.got _ (claimParents g.outer)⟩
  · refine .cons (fun r hr ↦ ?_) (.cons (by simp) .nil)
    obtain rfl := List.mem_singleton.mp hr
    exact within_apart (within_self (claimResult m)) firstWithin
      (localOuterApart g.outer (by native_decide) (by native_decide) (.inl scratch_mem))
  · intro r hr
    simp only [claimWrites, claimReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact (g.localRegion (j := runningOff) (k := 8 + claimBytes) (by native_decide) (by native_decide) (by native_decide)).2
    · exact within_apart (within_self (stackRegion d firstClaimStack)) (firstWithin (m := m)) (extStack g (.inl scratch_mem))
    · exact extStack g (.inr (by simp [claimInst, outerReads]))
    · exact (g.localRegion (j := segmentOff) (k := 24) (by native_decide) (by native_decide) (by native_decide)).2
    · exact within_apart (within_self (stackRegion d firstClaimStack))
        (scratchWithin g.outer (i := wordWeightsOff) (k := 24 * keccakOutputWords) (by native_decide) (by native_decide))
        (extStack g (.inl scratch_mem))
    · exact (g.localRegion (j := outputValueOff) (k := 24) (by native_decide) (by native_decide) (by native_decide)).2
    · exact (g.localRegion (j := committedOff) (k := 24) (by native_decide) (by native_decide) (by native_decide)).2
    · exact extStack g (.inr (by simp [outerReads, keccakTables]))
    · exact (g.localRegion (j := 24) (k := 16) (by native_decide) (by native_decide) (by native_decide)).2
  · intro w hw r hr
    have hl := g.outer.1
    have h (r : Region) (hr : r ∈ outerReads m a inst values) :
        NativeRustcVm.Apart (claimWeights m).addr weightsBytes r.addr r.size :=
      within_apart firstWithin (within_self r) (Areas.apart_read (outer_areas g.outer) scratch_mem hr)
    have hloc {j z : Nat} (hj : j < frameSize + 8) (hz : j + z ≤ frameSize + 8) :
        NativeRustcVm.Apart (claimWeights m).addr weightsBytes (fLocal m j z).addr z :=
      Apart.symm' (within_apart (within_self (fLocal m j z)) firstWithin
        (localOuterApart g.outer hj hz (.inl scratch_mem)))
    simp only [claimWrites, claimReads, List.mem_cons, List.not_mem_nil, or_false] at hw hr
    rcases hw with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact localOuterApart g.outer (by native_decide) (by native_decide) (.inr (by simp [claimInst, outerReads]))
    · exact batchLocalApart hl (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    · exact within_apart (within_self (claimResult m)) (scratchWithin g.outer (by native_decide) (by native_decide))
        (localOuterApart g.outer (by native_decide) (by native_decide) (.inl scratch_mem))
    · exact batchLocalApart hl (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    · exact batchLocalApart hl (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    · exact localOuterApart g.outer (by native_decide) (by native_decide) (.inr (by simp [outerReads, keccakTables]))
    · exact batchLocalApart hl (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    · exact h _ (by simp [claimInst, outerReads])
    · exact hloc (by native_decide) (by native_decide)
    · simpa only [scratchSlice, NativeRustcVm.Transcript.off_zero] using
        (scratchApart g.outer (i := 0) (j := wordWeightsOff) (k := weightsBytes) (l := 24 * keccakOutputWords)
          (by native_decide) (by native_decide) (by native_decide))
    · exact hloc (by native_decide) (by native_decide)
    · exact hloc (by native_decide) (by native_decide)
    · exact h _ (by simp [outerReads, keccakTables])
    · exact hloc (by native_decide) (by native_decide)

theorem claimCallBody (g : CallGeometry (s := s) m d a inst values firstClaimStack 16)
    (hw : Writes d d' firstClaimStack (claimWrites m)) (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64) :
    FrontBody m 24 d' := by
  refine frontCallBody g (by native_decide) ?_ hw hsv hsp
  intro r hr
  simp only [claimWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl (localBelowSlots g.outer.1 (by native_decide))
  · exact .inr ⟨_, scratch_mem, firstWithin⟩

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
