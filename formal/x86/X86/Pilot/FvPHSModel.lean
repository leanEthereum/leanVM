module

public import X86.Pilot.FvPHModel

/-!
# `leanvm_fv_prove`'s guest: the hints' count

`tot`: the hints in the groups. A record pushes one (`tot_push`, `tot_hStep`), so `j` records read hold `j` hints
(`tot_pre`) and every group at most `j` (`len_le_tot`).
-/

namespace X86.Pilot.FvPH

open X86 X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

/-- The hints in the groups. -/
def tot (hs : List (Nat × List HintV)) : Nat := (hs.map fun g => g.2.length).sum

theorem tot_append (a b : List (Nat × List HintV)) : tot (a ++ b) = tot a + tot b := by
  unfold tot
  rw [List.map_append, List.sum_append_nat]

theorem tot_one (pc : Nat) (l : List HintV) : tot [(pc, l)] = l.length := by
  simp [tot]

theorem tot_push (hs : List (Nat × List HintV)) (pc : Nat) (h : HintV) : tot (pushHint hs pc h) = tot hs + 1 := by
  unfold pushHint
  cases hl : hs.getLast? with
  | none =>
    simp only
    rw [tot_append, tot_one, List.length_singleton]
  | some x =>
    obtain ⟨p, l⟩ := x
    simp only
    split
    · have hne : hs ≠ [] := fun e => by rw [e] at hl; cases hl
      have hx : hs.getLast hne = (p, l) := by
        rw [List.getLast?_eq_some_getLast hne] at hl
        exact Option.some.inj hl
      conv => rhs; rw [← List.dropLast_concat_getLast hne]
      rw [hx, tot_append, tot_append, tot_one, tot_one, List.length_append, List.length_singleton]
      omega
    · rw [tot_append, tot_one, List.length_singleton]

theorem tot_hStep {n l : Nat} {hs hs' : List (Nat × List HintV)} {g r : List UInt8} {pc : Nat}
    (h : (hStep n l hs).run g = some ((pc, hs'), r)) : tot hs' = tot hs + 1 := by
  unfold hStep at h
  obtain ⟨w, g1, -, h2⟩ := FvPHd.run_bind.mp h
  by_cases hc : w.getD 0 0 < l ∨ n ≤ w.getD 0 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h2
    cases h2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h2
    obtain ⟨hv, g2, -, h4⟩ := FvPHd.run_bind.mp h2
    obtain ⟨e, -⟩ := FvPHd.run_pure.mp h4
    cases e
    exact tot_push _ _ _

theorem tot_hintsA {n : Nat} : ∀ (j l : Nat) (hs : List (Nat × List HintV)) {l' : Nat}
    {hs' : List (Nat × List HintV)} {g r : List UInt8}, (hintsA n j l hs).run g = some ((l', hs'), r) →
    tot hs' = tot hs + j
  | 0, l, hs, l', hs', g, r, h => by
    obtain ⟨e, -⟩ := FvPHd.run_pure.mp h
    cases e
    rfl
  | j + 1, l, hs, l', hs', g, r, h => by
    rw [hintsA_succ] at h
    obtain ⟨p, g1, h1, h2⟩ := FvPHd.run_bind.mp h
    rw [tot_hStep h2, tot_hintsA j l hs h1]
    omega

/-- **`j` records read hold `j` hints.** -/
theorem tot_pre {j : Nat} {g : List UInt8} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} (h : (hintsPre j).run g = some ((hd, ops, l, hs), rest)) :
    tot hs = j := by
  unfold hintsPre at h
  obtain ⟨hd', g1, -, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, -, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨lh, g3, h5, h6⟩ := FvPHd.run_bind.mp h4
  obtain ⟨e, -⟩ := FvPHd.run_pure.mp h6
  cases e
  have := tot_hintsA j 0 [] h5
  rw [this]
  show 0 + j = j
  omega

theorem len_le_tot : ∀ (hs : List (Nat × List HintV)) (i : Nat) (hi : i < hs.length), hs[i].2.length ≤ tot hs
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, 0, _ => by
    show a.2.length ≤ tot (a :: t)
    unfold tot
    rw [List.map_cons, List.sum_cons]
    omega
  | a :: t, i + 1, hi => by
    have hi' : i < t.length := by simp at hi; omega
    have := len_le_tot t i hi'
    show t[i].2.length ≤ tot (a :: t)
    unfold tot at this ⊢
    rw [List.map_cons, List.sum_cons]
    omega

end

end X86.Pilot.FvPH
