module

public import X86.Pilot.LayoutBuildLanesKit
public import X86.Cfg.Tac2

/-!
# `cpu::layout::build`: the windows through the output lanes' and spare runs' loops

`winV` after output lane `i`'s window (`winV_lane`, `winV_lane_at`), after the last lane and `q_keccak`'s window cut
(`winV_cut`, `winV_cut4`, `winV_cut130`), after spare run `j`'s (`winV_spare`, `winV_spare_at`); `q_keccak`'s split
window (`winS4`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym

@[expose] public section

variable {m : MachineData} {Q P : BitVec 64}

theorem winV_lane {i c : Nat} (hc : c ≠ outCol + i) : winV m Q P (i + 1) false 0 c = winV m Q P i false 0 c := by
  unfold winV
  by_cases h : outCol ≤ c ∧ c < outCol + i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1, by omega⟩), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem winV_lane_at {i : Nat} :
    winV m Q P (i + 1) false 0 (outCol + i) = (P + BitVec.ofNat 64 (8 * (i * steps m)), BitVec.ofNat 64 (steps m)) := by
  unfold winV
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]

theorem winV_cut {c : Nat} (h4 : c ≠ 4) (h130 : c ≠ outCol + 24) :
    winV m Q P lanes true 0 c = winV m Q P 24 false 0 c := by
  have hs : ¬isSpare 0 c := by unfold isSpare; omega
  have hk : ¬(true = true ∧ c = 4) := fun h' => h4 h'.2
  have hk' : ¬(false = true ∧ c = 4) := fun h' => absurd h'.1 (by decide)
  unfold winV
  by_cases h : outCol ≤ c ∧ c < outCol + 24
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1, by unfold lanes; omega⟩), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold lanes; omega)), ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs),
      ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk')]

theorem winV_cut4 :
    winV m Q P lanes true 0 4 =
      (Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) 4), BitVec.ofNat 64 (slots * steps m)) := by
  unfold winV
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold outCol; omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by unfold isSpare kBase; omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩)]

theorem winV_cut130 :
    winV m Q P lanes true 0 (outCol + 24) =
      (P + BitVec.ofNat 64 (8 * (24 * steps m)), BitVec.ofNat 64 (steps m)) := by
  unfold winV
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by unfold lanes; omega⟩), Nat.add_sub_cancel_left]

theorem winV_spare {j c : Nat} (hc : c ≠ kBase + spareLocal j) (hj : j < 42) :
    winV m Q P lanes true (j + 1) c = winV m Q P lanes true j c := by
  unfold winV
  by_cases h : outCol ≤ c ∧ c < outCol + lanes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    have e : isSpare (j + 1) c ↔ isSpare j c := by
      unfold isSpare spareIdx kBase
      unfold spareLocal kBase at hc
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        split at hc <;> split at h3 <;> split <;> omega
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩
    by_cases hs : isSpare j c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.mpr hs)), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => hs (e.mp h')), ite_eq_right_of_eq_false _ _ (eq_false hs)]

theorem winV_spare_at {j : Nat} (hj : j < 42) :
    winV m Q P lanes true (j + 1) (kBase + spareLocal j) =
      (Q + BitVec.ofNat 64 (8 * (wpos0 (nv m) (ncol m) 4 + slots * steps m + j * steps m)),
        BitVec.ofNat 64 (steps m)) := by
  have hi : spareIdx (kBase + spareLocal j) = j := by
    unfold spareIdx spareLocal kBase
    split <;> split <;> omega
  unfold winV
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold outCol lanes kBase spareLocal; split <;> omega)),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨by unfold kBase; omega, by unfold spareLocal kBase; split <;> omega,
      by rw [hi]; omega⟩), hi]

theorem winS4 (hc : 4 < ncol m) (h4 : nv m 4 ≤ maxStackedLog) :
    winS m Q 0 (ncol m) 4 =
      (Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) 4), BitVec.ofNat 64 (wlen0 (nv m) 4)) := by
  unfold winS wlen0
  rw [ite_eq_left_of_eq_true _ _ (eq_true (cvb_iff.mpr ⟨h4, by omega⟩)), ite_eq_left_of_eq_true _ _ (eq_true h4)]

end

end X86.Pilot.LayoutBuild
