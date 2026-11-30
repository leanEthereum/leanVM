module

public import X86.Pilot.LayoutBuildMidIface

/-!
# `cpu::layout::build`: the split's arithmetic

The words carved (`pS`) at each step of `split_stack`'s loops: a column of the current size adds its window
(`pS_c`), a finished size is the next one's start (`pS_d`), none at the start (`pS_top`), a column's own start is its
window's position (`pS_wpos`), never more than `carved` (`pS_le`). The windows likewise (`winS_c`, `winS_d`).
-/

namespace X86.Pilot.LayoutBuild

@[expose] public section

theorem cvb_iff {nv : Nat → Nat} {d c c' : Nat} :
    cvb nv d c c' = true ↔ (nv c' ≤ maxStackedLog ∧ (d < nv c' ∨ (nv c' = d ∧ c' < c))) := by
  simp [cvb]

theorem pS_congr {nv : Nat → Nat} {d c d' c' : Nat} :
    ∀ n, (∀ i < n, cvb nv d c i = cvb nv d' c' i) → pS nv d c n = pS nv d' c' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pS]
    rw [pS_congr n fun i hi => h i (by omega), h n (by omega)]

/-- **A column of size `d`** adds its window. -/
theorem pS_c {nv : Nat → Nat} {d c : Nat} :
    ∀ n, pS nv d (c + 1) n = pS nv d c n + if c < n ∧ nv c ≤ maxStackedLog ∧ nv c = d then 2 ^ d else 0
  | 0 => by simp [pS]
  | n + 1 => by
    simp only [pS]
    rw [pS_c n]
    by_cases hn : n = c
    · subst hn
      have e1 : cvb nv d (n + 1) n = decide (nv n ≤ maxStackedLog ∧ d ≤ nv n) := by
        rw [Bool.eq_iff_iff, cvb_iff, decide_eq_true_iff]; omega
      have e2 : cvb nv d n n = decide (nv n ≤ maxStackedLog ∧ d < nv n) := by
        rw [Bool.eq_iff_iff, cvb_iff, decide_eq_true_iff]; omega
      rw [e1, e2]
      by_cases h1 : nv n ≤ maxStackedLog ∧ nv n = d
      · obtain ⟨h1, rfl⟩ := h1
        simp [h1]
      · by_cases h2 : nv n ≤ maxStackedLog ∧ d < nv n
        · have h3 : nv n ≤ maxStackedLog ∧ d ≤ nv n := ⟨h2.1, by omega⟩
          simp [h2, h3]
          omega
        · have h3 : ¬(nv n ≤ maxStackedLog ∧ d ≤ nv n) := by omega
          simp [h2, h3]
          omega
    · have e : cvb nv d (c + 1) n = cvb nv d c n := by
        rw [Bool.eq_iff_iff, cvb_iff, cvb_iff]; omega
      rw [e]
      by_cases hc : c < n
      · have hc' : c < n + 1 := by omega
        simp only [hc, hc', true_and]
        omega
      · have hc' : ¬c < n + 1 := by omega
        simp only [hc, hc', false_and, ite_false]
        omega

/-- **A finished size** is the next one's start. -/
theorem pS_d {nv : Nat → Nat} {d n : Nat} : pS nv (d + 1) n n = pS nv d 0 n :=
  pS_congr n fun i hi => by rw [Bool.eq_iff_iff, cvb_iff, cvb_iff]; omega

/-- Nothing carved at the top size. -/
theorem pS_top {nv : Nat → Nat} : ∀ n, pS nv maxStackedLog 0 n = 0
  | 0 => rfl
  | n + 1 => by
    have e : cvb nv maxStackedLog 0 n = false := by
      rw [Bool.eq_false_iff]; intro h; rw [cvb_iff] at h; omega
    simp only [pS, pS_top n, e]
    rfl

/-- A column's start is its window's position. -/
theorem pS_wpos {nv : Nat → Nat} {c : Nat} : ∀ n, pS nv (nv c) c n = wpos0 nv n c
  | 0 => rfl
  | n + 1 => by
    simp only [pS, wpos0, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [pS_wpos n]
    simp only [wpos0]
    rfl

/-- Never more than `carved`. -/
theorem pS_le {nv : Nat → Nat} {d c : Nat} : ∀ n, pS nv d c n ≤ carved nv n
  | 0 => Nat.le_refl _
  | n + 1 => by
    simp only [pS, carved, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have := pS_le (nv := nv) (d := d) (c := c) n
    simp only [carved] at this
    have h2 : (if cvb nv d c n = true then 2 ^ nv n else 0) ≤ wlen0 nv n := by
      unfold wlen0
      by_cases h : cvb nv d c n = true
      · have h' := cvb_iff.mp h
        simp only [h, ite_true, h'.1]
        exact Nat.le_refl _
      · simp [h]
    omega

/-- **The windows after a column of size `d`**. -/
theorem winS_c {m : MachineData} {Q : BitVec 64} {d c c' : Nat} :
    winS m Q d (c + 1) c' =
      if c' = c ∧ nv m c ≤ maxStackedLog ∧ nv m c = d then
        (Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) c), BitVec.ofNat 64 (2 ^ d))
      else winS m Q d c c' := by
  unfold winS
  by_cases h : c' = c ∧ nv m c ≤ maxStackedLog ∧ nv m c = d
  · obtain ⟨rfl, h1, rfl⟩ := h
    have e : cvb (nv m) (nv m c') (c' + 1) c' = true := by rw [cvb_iff]; omega
    simp [e, h1]
  · have e : cvb (nv m) d (c + 1) c' = cvb (nv m) d c c' := by
      by_cases hc : c' = c
      · subst hc
        rw [Bool.eq_iff_iff, cvb_iff, cvb_iff]; omega
      · rw [Bool.eq_iff_iff, cvb_iff, cvb_iff]; omega
    rw [e]
    simp only [h, ite_false]

/-- **A finished size**: the next one's start. -/
theorem winS_d {m : MachineData} {Q : BitVec 64} {d c' : Nat} (hc : c' < ncol m) :
    winS m Q (d + 1) (ncol m) c' = winS m Q d 0 c' := by
  unfold winS
  have e : cvb (nv m) (d + 1) (ncol m) c' = cvb (nv m) d 0 c' := by
    rw [Bool.eq_iff_iff, cvb_iff, cvb_iff]; omega
  rw [e]

/-- Nothing carved at the top size. -/
theorem winS_top {m : MachineData} {Q : BitVec 64} {c' : Nat} : winS m Q maxStackedLog 0 c' = (8#64, 0#64) := by
  unfold winS
  have e : cvb (nv m) maxStackedLog 0 c' = false := by
    rw [Bool.eq_false_iff]; intro h; rw [cvb_iff] at h; omega
  simp [e]

end

end X86.Pilot.LayoutBuild
