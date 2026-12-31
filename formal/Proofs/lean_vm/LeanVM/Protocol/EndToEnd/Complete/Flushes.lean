/-
  LeanVM.Protocol.EndToEnd.Complete.Flushes

  The verifier's instruction tables are the leanISA instance's: their bus flushes evaluate
  to the instance's flush tuples, row by row, and their count columns are the instance's.
-/

module

public import LeanVM.Protocol.LeanIsa
import CompPoly.Multivariate.Eval

/-!
# The verifier tables are the instance's

Fidelity of the six instruction tables of `crates/verifier/src/layout.rs` (`Flushes`,
`flushes_arith`, `flushes_set`, `flushes_deref`, `flushes_jump`, `keccak_cell_lanes`,
`layout_limb`, `flushes_keccak`, `tables`), transcribed as `LeanVM.Protocol.Verifier.tables`,
against the leanISA instance's opcode tables (`LeanIsa.flushes`, `LeanIsa.counts` at `opIdx t`),
which are Clean's components through `Component.toM3`. `JUMP`'s two constraints are its last flush
pair on both sides: the verifier's `Flushes.constraints` and the constraint pair of Clean's `assert`
expressions (`Component.constraintFlushes`, §6 `sec:constraints`).

* `refFlush_eval`: on every row of table `t`, the verifier's flushes of a side, each coordinate a
  `Form` evaluated on the row (`rowFn`) and padded to sixteen slots, are the instance's flushes of
  that side evaluated on the row, in the same order (an equality, not only a permutation).
* `refCountColumns` (`FlushesCount.lean`): the verifier's count columns (`cnt*`) are the instance's
  count columns.
* `refForm_terms`: every verifier flush has at most sixteen coordinates, each a form of terms of at
  most two column indices below the table's width.

**Method.** Both sides are polynomials in the row's cells, compared in a canonical form over `K`
(`canon`: each monomial's indices sorted, terms gathered by monomial in lexicographic order with
their coefficients added, zero coefficients dropped), under which evaluation is invariant
(`termsEval_canon`). Clean's message and `assert` expressions expand into terms over `K`
(`exprTerms`). The
verifier's forms have coefficients in `E`, which a module's kernel evaluation cannot compute; their
coefficients are only ever built from `0`, `1`, `g` and its powers by sums and products, so each
table is restated with symbolic coefficients (`FormC`, `FlushesC`, the `…C` tables, line for line
the transcription), and the transcription *is* the restatement read through `Coef.ev`, by
definitional unfolding (`refSide_eq`, `rfl`). The symbolic coefficients evaluate in `K`
(`Coef.evK`, `Coef.ev_eq`), and the two sides' canonical forms are compared by kernel evaluation
over `K` (`refNF_eq_clNF`), with the opcode tables' other facts in one evaluation of the components
(`LeanIsa.opcodeOk`, where `exprTerms` and `clNF` are defined). No mismatch.

The symbolic restatement and the polynomials as terms, which read only the verifier's tables, are
in `FlushesC.lean`.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Arithmetization LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa CompPoly CPoly

@[expose] public section

/-! ## Clean's messages -/

/-- An expression's terms evaluate, at a row, as its polynomial in the row's variables. -/
theorem termsEval_exprTerms {n : ℕ} (row : Fin n → K) (e : Expression K) :
    termsEval (rowK row) (exprTerms e) = (e.toCMvPolynomial n).eval row := by
  induction e with
  | var v =>
    simp only [exprTerms, termsEval_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, one_mul, termsEval_nil, add_zero, Expression.toCMvPolynomial, rowK]
    split_ifs with h
    · simp [CMvPolynomial.eval_X]
    · simp [CMvPolynomial.eval_zero]
  | const c => simp [exprTerms, Expression.toCMvPolynomial, CMvPolynomial.eval_C]
  | add a b ha hb =>
    simp only [exprTerms, termsEval_append, ha, hb, Expression.toCMvPolynomial,
      CMvPolynomial.eval_add]
  | mul a b ha hb =>
    simp only [exprTerms, termsMulK_eq, termsEval_termsMul, ha, hb, Expression.toCMvPolynomial,
      CMvPolynomial.eval_mul]

/-- Slot `k` of a flush's polynomials, evaluated on a row, is the value of its terms. -/
theorem slotPolys_slot_eval {n : ℕ} (row : Fin n → K) (sep : K) (es : List (Expression K))
    (k : Fin 16) :
    ((slotPolys sep n es).get k).eval row = termsEval (rowK row) (slotTerms sep es k) := by
  simp only [slotPolys, Vector.get_ofFn, slotTerms]
  split_ifs with hk
  · simp [CMvPolynomial.eval_C]
  · cases es[k.val - 1]? with
    | none => simp [exprTerms, CMvPolynomial.eval_zero]
    | some e => simp [termsEval_exprTerms]

/-- The instance's flushes of opcode table `t`: its Clean component's interactions, each on its
channel's side, then its constraint pair, as the sixteen flush polynomials of their data. -/
theorem flushes_opIdx (t : Fin 6) :
    LeanIsa.flushes (opIdx t) =
      (slotsOf t).map fun p ↦ (p.1, slotPolys p.2.1 (width (opIdx t)) p.2.2) := by
  show (opcodeTable t).flushes.map (fun f ↦ (sideOf f.1, f.2)) = _
  rw [slotsOf, List.map_append]
  show ((opcodeComponent t).rowOperations.interactions.map _ ++
    (opcodeComponent t).constraintFlushes consSep Arithmetization.Direction.push .pull).map _ = _
  refine (List.map_append ..).trans (congrArg₂ (· ++ ·) ?_ ?_)
  · generalize (opcodeComponent t).rowOperations.interactions = l
    induction l with
    | nil => rfl
    | cons i l ih => exact congrArg₂ List.cons rfl ih
  · unfold Air.Flat.Component.constraintFlushes
    split_ifs <;> rfl

/-- The instance's flushes of a side, evaluated on a row, are the lifts of the canonical forms'
values. -/
theorem instSide_eval (t : Fin 6) (side : Side) (row : Fin (width (opIdx t)) → K) :
    (((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = side)).map
        fun f ↦ f.2.toList.map fun P ↦ ofK (P.eval row)) =
      (clNF t side).map (·.map fun l ↦ ofK (termsEval (rowK row) l)) := by
  rw [flushes_opIdx, List.filter_map, List.map_map, clNF, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [Function.comp_apply, List.map_map]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < 16 := by simpa using h2
  simp only [List.getElem_map, Vector.getElem_toList, List.getElem_range, Function.comp_apply,
    termsEval_canon]
  exact congrArg ofK (slotPolys_slot_eval row _ _ ⟨k, hk⟩)

/-! ## The flushes -/

/-- The verifier's canonical flushes are Clean's, table by table and side by side (kernel
evaluation over `K`, `LeanIsa.opcodeOk`). -/
theorem refNF_eq_clNF : ∀ (t : Fin 6) (side : Side), refNF t side = clNF t side
  | t, .push => (opcodeOk t).2.2.2.2.1
  | t, .pull => (opcodeOk t).2.2.2.2.2.1

/-- **The verifier's flushes are the instance's.** On every row of opcode table `t`, the verifier
table's flushes of a side, each coordinate evaluated on the row and padded to sixteen slots, are
the instance's flushes of that side evaluated on the row, in order. -/
theorem refFlush_eval (t : Fin 6) (side : Side) (row : Fin (width (opIdx t)) → K) :
    ((refSide t side).map fun coords ↦
        (List.range 16).map fun k ↦ (coords.getD k {}).evaluate (rowFn row)) =
      (((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = side)).map
        fun f ↦ f.2.toList.map fun P ↦ ofK (P.eval row)) := by
  rw [refSide_eval, instSide_eval, refNF_eq_clNF]

/-- Every verifier flush has at most sixteen coordinates, each a form of terms of at most two
column indices below the table's width. -/
theorem refForm_terms : ∀ t : Fin 6,
    (∀ coords ∈ refSide t .push, coords.length ≤ 16 ∧ ∀ f ∈ coords, ∀ term ∈ f.terms,
      term.1.length ≤ 2 ∧ ∀ i ∈ term.1, i < width (opIdx t)) ∧
    (∀ coords ∈ refSide t .pull, coords.length ≤ 16 ∧ ∀ f ∈ coords, ∀ term ∈ f.terms,
      term.1.length ≤ 2 ∧ ∀ i ∈ term.1, i < width (opIdx t)) := by
  decide +kernel

end
end LeanVM.Protocol.EndToEnd.Complete
