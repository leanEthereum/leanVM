/-
  LeanVM.Protocol.EndToEnd.Complete.Flushes

  The verifier's instruction tables are the leanISA instance's: their bus flushes evaluate
  to the instance's flush tuples, their count columns are the instance's, and their constraints
  are the instance's, row by row.
-/

module

public import LeanVM.Protocol.EndToEnd.Complete.FlushesCount
public import LeanVM.Protocol.LeanIsa
import LeanVM.Protocol.Verifier

/-!
# The verifier tables are the instance's

Fidelity of the six instruction tables of `crates/verifier/src/layout.rs` (`Flushes`, `flushes_arith`, `flushes_set`, `flushes_deref`, `flushes_jump`,
`jump_constraints`, `keccak_cell_lanes`, `layout_limb`, `flushes_keccak`, `tables`), transcribed as
`LeanVM.Protocol.Verifier.tables`, against the leanISA instance's opcode tables (`LeanIsa.flushes`,
`LeanIsa.counts`, `LeanIsa.constraints` at `opIdx t`), which are Clean's components through
`Component.toM3`.

* `refFlush_eval`: on every row of table `t`, the verifier's flushes of a side, each coordinate a
  `Form` evaluated on the row (`rowFn`) and padded to sixteen slots, are the instance's flushes of
  that side evaluated on the row, in the same order (an equality, not only a permutation).
* `refCountColumns` (`FlushesCount.lean`): the verifier's count columns (`cnt*`) are the instance's
  count columns.
* `refConstraints_eval`: the verifier's constraints of a row are the instance's constraint
  polynomials on the row, in order; `refNConstraints`: only `JUMP` has any, two.
* `refForm_terms`: every verifier flush has at most sixteen coordinates, each a form of terms of at
  most two column indices below the table's width.

**Method.** Both sides are polynomials in the row's cells, compared in a canonical form over `K`
(`canon`: each monomial's indices sorted, terms gathered by monomial in lexicographic order with
their coefficients added, zero coefficients dropped), under which evaluation is invariant
(`termsEval_canon`). Clean's message expressions expand into terms over `K` (`exprTerms`). The
verifier's forms have coefficients in `E`, which a module's kernel evaluation cannot compute; their
coefficients are only ever built from `0`, `1`, `g` and its powers by sums and products, so each
table is restated with symbolic coefficients (`FormC`, `FlushesC`, the `…C` tables, line for line
the transcription), and the transcription *is* the restatement read through `Coef.ev`, by
definitional unfolding (`refSide_eq`, `rfl`). The symbolic coefficients evaluate in `K`
(`Coef.evK`, `Coef.ev_eq`), and the two sides' canonical forms are compared by kernel evaluation
over `K` (`refNF_eq_clNF`), once per table and side. No mismatch.

The symbolic restatement and the polynomials as terms, which read only the verifier's tables, are
in `FlushesC.lean`.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Arithmetization LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa CompPoly CPoly

@[expose] public section

/-! ## Clean's messages -/

/-- A Clean expression as a list of terms. -/
def exprTerms : Expression K → Terms K
  | .var v => [([v.index], 1)]
  | .const c => [([], c)]
  | .add a b => exprTerms a ++ exprTerms b
  | .mul a b => termsMul (exprTerms a) (exprTerms b)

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
    simp only [exprTerms, termsEval_termsMul, ha, hb, Expression.toCMvPolynomial,
      CMvPolynomial.eval_mul]

/-- Slot `k` of an interaction's flush, as terms: the separator, then the message. -/
def coordTerms (i : AbstractInteraction K) (k : ℕ) : Terms K :=
  if k = 0 then [([], channelSep i.channel)]
  else exprTerms ((i.msg.toArray[k - 1]?).getD (.const 0))

/-- The canonical forms of the instance's flushes of a side, sixteen slots each. -/
def clNF (t : Fin 6) (side : Side) : List (List (Terms K)) :=
  (((opcodeComponent t).rowOperations.interactions.filter
    fun i ↦ decide (sideOf (channelDir i.channel) = side)).map
      fun i ↦ (List.range 16).map fun k ↦ canon (coordTerms i k))

/-- Slot `k` of an interaction's flush polynomials, evaluated on a row, is the value of its
terms. -/
theorem flushPolys_slot_eval {n : ℕ} (row : Fin n → K) (i : AbstractInteraction K) (k : Fin 16) :
    ((flushPolys channelSep n i).get k).eval row = termsEval (rowK row) (coordTerms i k) := by
  simp only [flushPolys, Vector.get_ofFn, coordTerms]
  split_ifs with hk
  · simp [CMvPolynomial.eval_C]
  · cases i.msg.toArray[k.val - 1]? with
    | none => simp [exprTerms, CMvPolynomial.eval_zero]
    | some e => simp [termsEval_exprTerms]

/-- The instance's flushes of opcode table `t`: the interactions of its Clean component, each on
its channel's side, as the sixteen flush polynomials. -/
theorem flushes_opIdx (t : Fin 6) :
    LeanIsa.flushes (opIdx t) = (opcodeComponent t).rowOperations.interactions.map
      fun i ↦ (sideOf (channelDir i.channel), flushPolys channelSep (width (opIdx t)) i) := by
  simp only [LeanIsa.flushes, opIdx, opcodeTable, Air.Flat.Component.toM3, List.map_map]
  rfl

/-- The instance's flushes of a side, evaluated on a row, are the lifts of the canonical forms'
values. -/
theorem instSide_eval (t : Fin 6) (side : Side) (row : Fin (width (opIdx t)) → K) :
    (((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = side)).map
        fun f ↦ f.2.toList.map fun P ↦ ofK (P.eval row)) =
      (clNF t side).map (·.map fun l ↦ ofK (termsEval (rowK row) l)) := by
  rw [flushes_opIdx, List.filter_map, List.map_map, clNF, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, List.map_map]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < 16 := by simpa using h2
  simp only [List.getElem_map, Vector.getElem_toList, List.getElem_range, Function.comp_apply,
    termsEval_canon]
  exact congrArg ofK (flushPolys_slot_eval row i ⟨k, hk⟩)

/-! ## The flushes -/

/-- The `KECCAK` table's two sides in one kernel evaluation, which computes its interactions once. -/
private theorem refNF_eq_clNF_keccak :
    refNF 5 .push = clNF 5 .push ∧ refNF 5 .pull = clNF 5 .pull := by
  decide +kernel

/-- The verifier's canonical flushes are Clean's, table by table and side by side (kernel
evaluation over `K`). -/
theorem refNF_eq_clNF : ∀ (t : Fin 6) (side : Side), refNF t side = clNF t side
  | 0, .push => by decide +kernel
  | 0, .pull => by decide +kernel
  | 1, .push => by decide +kernel
  | 1, .pull => by decide +kernel
  | 2, .push => by decide +kernel
  | 2, .pull => by decide +kernel
  | 3, .push => by decide +kernel
  | 3, .pull => by decide +kernel
  | 4, .push => by decide +kernel
  | 4, .pull => by decide +kernel
  | 5, .push => refNF_eq_clNF_keccak.1
  | 5, .pull => refNF_eq_clNF_keccak.2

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

/-! ## The constraints -/

/-- The opcode tables other than `JUMP` assert nothing. -/
theorem constraints_opIdx_ne_jump : ∀ t : Fin 6, t ≠ 4 →
    (opcodeComponent t).rowOperations.constraints = [] := by
  decide +kernel

/-- `JUMP`'s two assertions in canonical form: `b + v_cond·w` and `v_cond·(b + 1)`. -/
theorem jump_constraints_canon :
    (opcodeComponent 4).rowOperations.constraints.map (canon ∘ exprTerms) =
      [[([5, 12], 1), ([13], 1)], [([5], 1), ([5, 13], 1)]] := by
  decide +kernel

/-- The instance's constraints, evaluated on a row and lifted to `E`, are the lifts of the
canonical forms' values. -/
theorem instConstraints_eval (t : Fin 6) (row : Fin (width (opIdx t)) → K) :
    (LeanIsa.constraints (opIdx t)).map (fun P ↦ ofK (P.eval row)) =
      ((opcodeComponent t).rowOperations.constraints.map (canon ∘ exprTerms)).map
        fun l ↦ ofK (termsEval (rowK row) l) := by
  have hc : LeanIsa.constraints (opIdx t) =
      (opcodeComponent t).rowOperations.constraints.map
        (·.toCMvPolynomial (width (opIdx t))) := by
    simp only [LeanIsa.constraints, opIdx, opcodeTable, Air.Flat.Component.toM3]
    rfl
  rw [hc, List.map_map, List.map_map]
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [Function.comp_apply, termsEval_canon, termsEval_exprTerms]

/-- A cell of a row's value list. -/
theorem getD_finRange_map {n : ℕ} (f : Fin n → E) (i : ℕ) (h : i < n) :
    ((List.finRange n).map f).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_finRange]
  rfl

/-- **The verifier's constraints are the instance's**: on every row, the verifier table's
constraints of the row's values are the instance's constraint polynomials on the row, in
order. -/
theorem refConstraints_eval (t : Fin 6) (row : Fin (width (opIdx t)) → K) :
    (tables.getD t default).constraints ((List.finRange (width (opIdx t))).map fun i ↦ ofK (row i))
      = (LeanIsa.constraints (opIdx t)).map fun P ↦ ofK (P.eval row) := by
  rw [instConstraints_eval]
  by_cases ht : t = 4
  · subst ht
    rw [jump_constraints_canon]
    have h5 : columnIndexByName jumpColumns "v_cond" = 5 := by decide +kernel
    have h12 : columnIndexByName jumpColumns "w" = 12 := by decide +kernel
    have h13 : columnIndexByName jumpColumns "b" = 13 := by decide +kernel
    have hw : width (opIdx 4) = 14 := by decide +kernel
    have l5 : 5 < width (opIdx 4) := by rw [hw]; omega
    have l12 : 12 < width (opIdx 4) := by rw [hw]; omega
    have l13 : 13 < width (opIdx 4) := by rw [hw]; omega
    have g5 := getD_finRange_map (fun i ↦ ofK (row i)) 5 l5
    have g12 := getD_finRange_map (fun i ↦ ofK (row i)) 12 l12
    have g13 := getD_finRange_map (fun i ↦ ofK (row i)) 13 l13
    have r5 : rowK row 5 = row ⟨5, l5⟩ := by simp [rowK, l5]
    have r12 : rowK row 12 = row ⟨12, l12⟩ := by simp [rowK, l12]
    have r13 : rowK row 13 = row ⟨13, l13⟩ := by simp [rowK, l13]
    show jumpConstraints _ = _
    simp only [jumpConstraints, h5, h12, h13, g5, g12, g13, List.map_cons, List.map_nil,
      termsEval_cons, termsEval_nil, List.prod_cons, List.prod_nil, r5, r12, r13, ofK_add,
      ofK_mul, List.cons.injEq, and_true]
    simp only [mul_one, one_mul, ofK_one, ofK_zero, add_zero]
    constructor <;> ring
  · rw [constraints_opIdx_ne_jump t ht]
    fin_cases t
    all_goals first | exact absurd rfl ht | rfl

end
end LeanVM.Protocol.EndToEnd.Complete
