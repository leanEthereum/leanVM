/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Loop

  **The outer loop's Model-side and heap-side steps** (label 81, one term of `other` per iteration), the pieces of
  the loop invariant that need no executor run:

  * the search over `self`'s monomials (`head`'s `ppIdx`) is the Model's `partitionPointRust` over the terms
    (`ppIdx_map`);
  * `addTermRust`'s update case (`addTermRust_upd`), beside `InsertForm.lean`'s insert case;
  * the coefficient the code stores is the limbs of `c' + w c` (`newCoef_limbs`);
  * the top's running bound: one iteration's clone and grow keep
    `hi ≤ τ + growsP 40 cap0 n + monoCost (g.take k)` at `n + 1`, `k + 1` (`hi_step`), the capacity following
    `capTo` (`cap_step`).

  ## Main results

  * `ppIdx_map`, `addTermRust_upd`, `newCoef_limbs`, `monoCost_take_succ`, `cap_step`, `hi_step`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Insert
import Rv64mcFaithful.ProofF.Layout.AddScaled.InsertForm
import Rv64mcFaithful.ProofF.Layout.AddScaled.Update

namespace Rv64mc.ProofF.Layout.AddScaled

open Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (growsP bufCost monoCost)

/-- **The search over the monomials is the Model's over the terms.** -/
theorem ppIdx_map (ts : List (List Nat × LeanVM.Parameters.E)) (b : List Nat) :
    ppIdx (ts.map (·.1)) b = Model.partitionPointRust ts fun t => decide (t.1 < b) :=
  Rv64mc.Proof.Layout.AddScaledVals.partitionPoint_map ts b

/-- **`addTermRust`'s update case**: where the term at the partition point has the monomial, its coefficient is
added into. -/
theorem addTermRust_upd {terms : List (List Nat × LeanVM.Parameters.E)} {monomial : List Nat}
    {c : LeanVM.Parameters.E} {hlt : Model.partitionPointRust terms (fun t ↦ decide (t.1 < monomial)) < terms.length}
    (h : (terms[Model.partitionPointRust terms (fun t ↦ decide (t.1 < monomial))]'hlt).1 = monomial) :
    Model.addTermRust terms monomial c =
      terms.set (Model.partitionPointRust terms (fun t ↦ decide (t.1 < monomial)))
        (monomial, (terms[Model.partitionPointRust terms (fun t ↦ decide (t.1 < monomial))]'hlt).2 + c) := by
  unfold Model.addTermRust
  simp only
  rw [List.getElem?_eq_getElem hlt]
  simp only
  simp only [h, ↓reduceIte]

/-- **The coefficient the code stores** is the limbs of `c' + w c`. -/
theorem newCoef_limbs (c' w c : LeanVM.Parameters.E) :
    newCoef (Model.limbs c').1 (Model.limbs c').2 (Model.limbs w).1 (Model.limbs w).2 (Model.limbs c).1
      (Model.limbs c).2 = Model.limbs (c' + w * c) := by
  rw [← Model.eAdd_eq, ← Model.eMul_eq]
  rfl

/-- `monoCost` of one more term of `other`. -/
theorem monoCost_take_succ (g : Form) {k : Nat} (hk : k < g.terms.length) :
    monoCost ⟨g.terms.take (k + 1)⟩ = monoCost ⟨g.terms.take k⟩ + bufCost 8 g.terms[k].1.length := by
  unfold monoCost
  simp only
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append]
  simp

/-- **The capacity after one insert**: `grow_one`'s step when full, else unchanged; `capTo` at the next length. -/
theorem cap_step {c0 c0' n cap' : Nat} (hc : capTo c0 n = c0')
    (h : (n ≠ c0' ∧ cap' = c0') ∨ (n = c0' ∧ cap' = max (2 * c0') 4)) :
    cap' = capTo c0 (n + 1) := by
  rw [capTo_succ, hc]
  split_ifs with hh
  · rcases h with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd hh h1
    · rfl
  · rcases h with ⟨-, rfl⟩ | ⟨h1, -⟩
    · rfl
    · exact absurd h1 hh

/-- **The top's running bound after one insert**: the clone adds at most `bufCost 8 |b|`, the grow (only when full,
at `capTo`'s capacity) at most its new buffer's aligned size. -/
theorem hi_step {τ hi hi1 hi2 c0 n mc nb : Nat} (h0 : hi ≤ τ + growsP 40 c0 n + mc) (h1 : hi1 ≤ hi + nb)
    (h2 : (n ≠ capTo c0 n ∧ hi2 = hi1) ∨ (n = capTo c0 n ∧ hi2 ≤ hi1 + alignSize (40 * max (2 * capTo c0 n) 4))) :
    hi2 ≤ τ + growsP 40 c0 (n + 1) + (mc + nb) := by
  rw [growsP_succ]
  split_ifs with hh
  · rcases h2 with ⟨h, -⟩ | ⟨-, h'⟩
    · exact absurd hh h
    · omega
  · rcases h2 with ⟨-, rfl⟩ | ⟨h, -⟩
    · omega
    · exact absurd h hh

end Rv64mc.ProofF.Layout.AddScaled
