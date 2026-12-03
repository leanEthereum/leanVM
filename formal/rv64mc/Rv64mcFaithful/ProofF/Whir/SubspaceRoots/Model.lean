/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Model

  **`Model.subspaceRootsRust` as `subspace_roots`' loops compute it.** `st n i` is the state `(roots, layer)` after
  `i` passes of the outer loop from `([1], (1..=n).map kShl)`: each pass rewrites the layer by the last root
  (`step`) and moves its first word onto the roots (`rStep`). After `i ≤ n` passes the roots number `i + 1` and the
  layer `n - i` (`st_len`); the loop's result is the roots after `n` passes (`rust_eq`).

  ## Main definitions

  * `rStep`, `st`

  ## Main results

  * `st_len`, `st_succ`, `loop_st`, `rust_eq`
-/

import Rv64mc.Proof.Whir.SubspaceRootsW.Model

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceAtW (step)

/-- **One pass**: the layer rewritten by the last root, its first word pushed on the roots. -/
def rStep (p : List K × List K) : List K × List K :=
  (p.1 ++ [(p.2.map (step (p.1.getLastD 0))).headD 0], (p.2.map (step (p.1.getLastD 0))).tail)

/-- **The state after `i` passes** from `([1], (1..=n).map kShl)`. -/
def st (n : Nat) : Nat → List K × List K
  | 0 => ([1], (List.range' 1 n).map Model.kShl)
  | i + 1 => rStep (st n i)

theorem st_succ (n i : Nat) : st n (i + 1) = rStep (st n i) := rfl

/-- **The lengths**: `i + 1` roots and `n - i` words of layer. -/
theorem st_len (n : Nat) : ∀ i, (st n i).1.length = i + 1 ∧ (st n i).2.length = n - i
  | 0 => by simp [st]
  | i + 1 => by
    obtain ⟨h1, h2⟩ := st_len n i
    simp only [st, rStep, List.length_append, List.length_singleton, List.length_tail, List.length_map, h1, h2]
    exact ⟨trivial, by omega⟩

/-- **The loop from pass `i`** is the loop from the start, for `i ≤ n`. -/
theorem loop_st (n : Nat) : ∀ i, i ≤ n →
    Model.subspaceRootsLoop (n - i) (st n i).1 (st n i).2 = Model.subspaceRootsRust n
  | 0, _ => by simp [st, Model.subspaceRootsRust]
  | i + 1, h => by
    rw [← loop_st n i (by omega)]
    have hl := (st_len n i).2
    obtain ⟨f, rest, he⟩ : ∃ f rest, (st n i).2.map (step ((st n i).1.getLastD 0)) = f :: rest := by
      cases hc : (st n i).2.map (step ((st n i).1.getLastD 0)) with
      | nil => rw [List.map_eq_nil_iff] at hc; rw [hc] at hl; simp at hl; omega
      | cons f rest => exact ⟨f, rest, rfl⟩
    rw [show n - i = (n - (i + 1)) + 1 by omega, Rv64mc.Proof.Whir.SubspaceRootsW.loop_succ _ _ _ f rest he]
    rw [st_succ, rStep, he]
    rfl

/-- **The result**: the roots after `n` passes. -/
theorem rust_eq (n : Nat) : Model.subspaceRootsRust n = some (st n n).1 := by
  rw [← loop_st n n le_rfl, Nat.sub_self]; rfl

end Rv64mc.ProofF.Whir.SubspaceRoots
