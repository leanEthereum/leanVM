module

public import X86.Pilot.LayoutBuildLanesSpare

/-!
# `cpu::layout::build`: the windows final are the model's

`winsAt_of`: the windows' vector at `AtV` (`winV ... lanes true nSpare`) is `WinsAt`, each column's final window
(`winOf`): the spare columns by `spareIdx` (`spare_local` is injective, `isSpare_iff`).
-/

namespace X86.Pilot.LayoutBuild

open X86

@[expose] public section

theorem spareIdx_of {k : Nat} : spareIdx (kBase + spareLocal k) = k := by
  unfold spareIdx spareLocal kBase
  split <;> split <;> omega

theorem isSpare_iff {j c : Nat} : isSpare j c ↔ ∃ k, k < j ∧ c = kBase + spareLocal k := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨spareIdx c, h3, ?_⟩
    unfold spareIdx spareLocal kBase at *
    split at h3 <;> split <;> split <;> omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by unfold kBase; omega, ?_, by rw [spareIdx_of]; exact hk⟩
    unfold spareLocal kBase
    split <;> omega

/-- **The windows final are the model's.** -/
theorem winsAt_of {m : MachineData} {d : DataMem} {B : Bufs}
    (hw : WinsW d B.Wp (winV m B.Q B.P lanes true (nSpare (nv m) (steps m))) (ncol m)) : WinsAt m d B := by
  intro c hc
  have hwc := hw c hc
  unfold winV at hwc
  unfold wl winOf win
  by_cases h1 : outCol ≤ c ∧ c < outCol + lanes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hwc
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    exact ⟨hwc.2, fun _ => hwc.1⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hwc
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : ∃ k, k < nSpare (nv m) (steps m) ∧ c = kBase + spareLocal k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (isSpare_iff.mpr h2))] at hwc
      rw [dite_eq_left_of_eq_true (eq_true h2)]
      have hc' : Classical.choose h2 = spareIdx c :=
        spareIdx_of.symm.trans (congrArg spareIdx (Classical.choose_spec h2).2.symm)
      simp only
      rw [hc']
      exact ⟨hwc.2, fun _ => hwc.1⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h2 (isSpare_iff.mp h'))] at hwc
      rw [dite_eq_right_of_eq_false (eq_false h2)]
      by_cases h4 : c = 4
      · subst h4
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)] at hwc
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        exact ⟨hwc.2, fun _ => hwc.1⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h4 h'.2)] at hwc
        rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
        unfold winS at hwc
        unfold wlen0
        by_cases h5 : nv m c ≤ maxStackedLog
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (cvb_iff.mpr ⟨h5, by omega⟩))] at hwc
          rw [ite_eq_left_of_eq_true _ _ (eq_true h5)]
          exact ⟨hwc.2, fun _ => hwc.1⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h5 (cvb_iff.mp h').1)] at hwc
          rw [ite_eq_right_of_eq_false _ _ (eq_false h5)]
          exact ⟨hwc.2, fun h0 => absurd rfl h0⟩

end

end X86.Pilot.LayoutBuild
