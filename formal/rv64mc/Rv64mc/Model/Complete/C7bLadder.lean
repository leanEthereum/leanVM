module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, track C: each level's fold against its message size

`ladder_fold_le`: at every level of every ladder in the parameter window, the level's fold is at
most `2^mu`, `mu` the variables left after its folds. The final level needs it for
`finalChecksRust_eq` (`folded` has `2^mu + fold ≤ 2^(mu+1)` coefficients; tight at `mu = 2`,
`fold = 4`), a non-final level for `batchedRust_eq` (`high` has `fold ≤ 2^(mu+1)`). `LadderFacts`
does not carry it; it is checked by evaluation over the window, as `ladder_facts` is.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-- Every level's fold is at most `2^mu`, `mu` the variables left after it. -/
def FoldsFit (logN : ℕ) (ls : List Whir.Level) : Prop :=
  ∀ i (hi : i < ls.length), ls[i].fold ≤ 2 ^ (logN - ((ls.take (i + 1)).map (·.fold)).sum)

instance (logN : ℕ) (ls : List Whir.Level) : Decidable (FoldsFit logN ls) :=
  inferInstanceAs (Decidable (∀ i (_ : i < ls.length), _))

private def foldsFitB (logN r : ℕ) : Bool :=
  match Whir.ladder logN r with
  | none => true
  | some ls => decide (FoldsFit logN ls)

private theorem foldsFitB_window : ∀ logN < 31, ∀ r < 5, foldsFitB logN r = true := by
  decide +kernel

/-- **Every ladder's folds fit its levels' message sizes.** -/
theorem ladder_foldsFit {logN r : ℕ} {ls : List Whir.Level} (h : Whir.ladder logN r = some ls) :
    FoldsFit logN ls := by
  have hA : Whir.Admissible logN r := by
    by_contra hA
    rw [Whir.ladder, ite_eq_right hA] at h
    cases h
  unfold Whir.Admissible Whir.maxLogStack at hA
  have hb := foldsFitB_window logN (by omega) r (by omega)
  rw [foldsFitB, h] at hb
  exact of_decide_eq_true hb

end

/-- info: 'Rv64mc.Model.ladder_foldsFit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ladder_foldsFit

end Rv64mc.Model
