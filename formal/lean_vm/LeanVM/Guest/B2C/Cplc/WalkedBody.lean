/-
  LeanVM.Guest.B2C.Cplc.WalkedBody

  A body the completeness skeleton accepts is walked (`Walked`): from `skelOk` and the atom rows'
  checks.
-/

module

public import LeanVM.Guest.B2C.Cplc.WalkedOf

/-!
# A walked body

`skelOk` folds the skeleton over the body's positions and closes the arms left at its end; by
`normL` that is a walk over the statement tree (`SkL`), which shows `Walked`'s facts
(`WalkedOf.lean`) up to the walk's extents: past the body's positions no atom row, past the walk's
control cursor no control record, past its blocks no chained read (`extentOk`). `rowsOk` checks
each atom's row.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

variable {X : SX}

/-! ## Positions -/

mutual
/-- A statement of a block of context `c` lies within its context, and a branch with its arms. -/
theorem atL_within : ∀ {c : Local.Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Local.Ctx},
    Local.AtL c p ss q s c' → p + Local.sizeL ss ≤ c.e → c.a ≤ p → c'.a ≤ q ∧ q + Local.size s ≤ c'.e
  | _, _, s0 :: ss, _, _, _, .head .., he, ha => by simp only [Local.sizeL] at he; omega
  | _, p, s0 :: ss, _, _, _, .inside h, he, ha => atS_within h
  | _, p, s0 :: ss, _, _, _, .tail h, he, ha => by
      have := atL_within h (by simp only [Local.sizeL] at he; omega) (by have := Local.size_pos s0; omega)
      exact this

theorem atS_within : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c' : Local.Ctx},
    Local.AtS p s q s' c' → c'.a ≤ q ∧ q + Local.size s' ≤ c'.e
  | p, .ite _ z m, _, _, _, .zero h => atL_within h (by simp) le_rfl
  | p, .ite _ z m, _, _, _, .nonzero h => atL_within h (by simp) le_rfl
  | p, .match_ _ arms, _, _, _, .arm h => atA_within h

theorem atA_within : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c : Local.Ctx},
    Local.AtA t a bs q s c → c.a ≤ q ∧ q + Local.size s ≤ c.e
  | _, a, b :: bs, _, _, _, .here h => atL_within h (by simp) le_rfl
  | _, a, b :: bs, _, _, _, .next h => atA_within h
end

mutual
/-- Every position of a block holds a statement. -/
theorem atL_exists : ∀ (ss : List Stmt) (c : Local.Ctx) (p q : ℕ), p ≤ q → q < p + Local.sizeL ss →
    ∃ s c', Local.AtL c p ss q s c'
  | [], _, p, q, h1, h2 => by simp [Local.sizeL] at h2; omega
  | s :: ss, c, p, q, h1, h2 => by
    by_cases hq : q = p
    · exact ⟨s, c, hq ▸ .head c p s ss⟩
    · by_cases hs : q < p + Local.size s
      · obtain ⟨s', c', h⟩ := atS_exists s p q (by omega) hs
        exact ⟨s', c', .inside h⟩
      · obtain ⟨s', c', h⟩ := atL_exists ss c (p + Local.size s) q (by omega) (by simp only [Local.sizeL] at h2; omega)
        exact ⟨s', c', .tail h⟩

theorem atS_exists : ∀ (s : Stmt) (p q : ℕ), p < q → q < p + Local.size s → ∃ s' c', Local.AtS p s q s' c'
  | .ite x z m, p, q, h1, h2 => by
    simp only [Local.size] at h2
    by_cases hz : q < p + 1 + Local.sizeL z
    · obtain ⟨s', c', h⟩ := atL_exists z ⟨p + 1 + Local.sizeL z, p, p + 1⟩ (p + 1) q (by omega) hz
      exact ⟨s', c', .zero h⟩
    · obtain ⟨s', c', h⟩ := atL_exists m ⟨p + 1 + Local.sizeL z + Local.sizeL m, p, p + 1 + Local.sizeL z⟩
        (p + 1 + Local.sizeL z) q (by omega) (by omega)
      exact ⟨s', c', .nonzero h⟩
  | .match_ x arms, p, q, h1, h2 => by
    simp only [Local.size] at h2
    obtain ⟨s', c', h⟩ := atA_exists arms p (p + 1) q (by omega) (by omega)
    exact ⟨s', c', .arm h⟩
  | .atom _, p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .call .., p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .callIf .., p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .dispatch .., p, q, h1, h2 => by simp [Local.size] at h2; omega
  | .ret _, p, q, h1, h2 => by simp [Local.size] at h2; omega

theorem atA_exists : ∀ (bs : List (List Stmt)) (t a q : ℕ), a ≤ q → q < a + Local.sizeA bs →
    ∃ s c, Local.AtA t a bs q s c
  | [], t, a, q, h1, h2 => by simp [Local.sizeA] at h2; omega
  | b :: bs, t, a, q, h1, h2 => by
    by_cases hb : q < a + Local.sizeL b
    · obtain ⟨s, c, h⟩ := atL_exists b ⟨a + Local.sizeL b, t, a⟩ a q h1 hb
      exact ⟨s, c, .here h⟩
    · obtain ⟨s, c, h⟩ := atA_exists bs t (a + Local.sizeL b) q (by omega) (by simp only [Local.sizeA] at h2; omega)
      exact ⟨s, c, .next h⟩
end

end
end LeanVM.Guest.B2C.Cplc
