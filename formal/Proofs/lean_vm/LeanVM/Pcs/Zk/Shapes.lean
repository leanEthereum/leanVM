module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The levels of the shapes of the layout

At each of the `15 * 4` shapes the layout admits (`ZkValid`), the table's ladder has a first level
that folds the six lane variables, at the table's rate, and later levels. One kernel check decides
them all.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- Whether the ladder of the table of `2^(n + 2)` words at a rate exponent has a first level that
folds the lane variables at that rate, opens at most `2^9 - 3` positions, and has later levels. -/
def checkFirst (n logInvRate : Nat) : Bool :=
  match ladder (n + 2) logInvRate with
  | some (first :: rest) =>
    first.whir.fold == Whir.initialFold && first.whir.logInvRate == logInvRate &&
      decide (first.whir.queries + 3 ≤ 2 ^ 9) && !rest.isEmpty
  | _ => false

/-- The ladder has such a first level at each of the `60` shapes, by one kernel check. -/
theorem checkFirst_all :
    (List.range' 16 15).all (fun n ↦ (List.range' 1 4).all (checkFirst n)) = true := by
  decide +kernel

/-- **A shape of the layout has levels**, the first folding the six lane variables. -/
theorem ladder_zkValid {n logInvRate : Nat} (h : ZkValid n logInvRate) :
    ∃ first rest, ladder (n + 2) logInvRate = some (first :: rest) ∧
      first.whir.fold = Whir.initialFold ∧ first.whir.logInvRate = logInvRate ∧
      first.whir.queries + 3 ≤ 2 ^ 9 ∧ rest ≠ [] := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  dsimp only at h1 h2 h3 h4
  unfold LeanPcs.minVariables at h1
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  have hc := List.all_eq_true.1 checkFirst_all n (List.mem_range'_1.2 (by omega))
  have hc := List.all_eq_true.1 hc logInvRate (List.mem_range'_1.2 (by omega))
  unfold checkFirst at hc
  split at hc
  · rename_i first rest hl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hc
    exact ⟨first, rest, hl, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  · exact absurd hc (by simp)

/-- **The height of the tree of level `0`.** -/
theorem levelHeight_first {n logInvRate : Nat} (h : ZkValid n logInvRate) {first : LeanPcs.Level}
    {rest : List LeanPcs.Level} (hl : ladder (n + 2) logInvRate = some (first :: rest)) :
    levelHeight (n + 2) first.whir = n - 4 + logInvRate := by
  obtain ⟨f, r, hl', hf, hr, -⟩ := ladder_zkValid h
  rw [hl] at hl'
  obtain rfl : first = f := (List.cons.inj (Option.some.inj hl')).1
  unfold levelHeight
  rw [hf, hr]
  simp only [Whir.initialFold]
  omega

end LeanPcs.Zk
