/-
  LeanVM.Protocol.ToClean.ComponentPolynomial

  A Clean expression as a computable polynomial, and a flat Clean component as one table of the
  M3 model: its bus flushes, its constraints' flushes and its count columns. A candidate for Clean.
-/

module

public import Clean.Circuit.ExpressionPolynomial
public import Clean.Air.FlatComponent
import CompPoly.Multivariate.Eval
import CompPoly.Multivariate.MvPolyEquiv.Eval
public import CompPoly.Multivariate.MvPolyEquiv.Core

@[expose] public section

/-!
# Clean components as polynomial tables

The M3 model reads a table as polynomials in its row's variables: a flush is a side of the bus with
sixteen coordinate polynomials, a domain separator first. A *constraint* of a table, a polynomial
that must vanish on every executed row, is pushed under the constraint separator, and the table
pulls as many zeros there, so the bus balances only if every constraint vanishes (§6, "Constraints",
`sec:constraints`). Clean writes the same table as a component whose circuit records, per row,
`assert` expressions and channel interactions. This module is the translation, generic over the
field, the component and the type of bus sides.

It is written over Clean's interface for expressions as polynomials: the syntactic degree
`Expression.degreeBound`, the width claim `Expression.WithinWidth n e` (every variable of `e` is
below `n`; decidable) and the Mathlib polynomial `Expression.toBoundedPolynomial`. A Mathlib
polynomial is noncomputable, and the polynomials of a table are data a verifier evaluates, so the
translation is CompPoly's, proved equal to Clean's.

* `Expression.toCMvPolynomial n e` is `e` as a CompPoly polynomial in `n` variables: variable
  `i` is `X i` when `i < n` and `0` otherwise, constants are constants, sum and product are sum
  and product. `fromCMvPolynomial_toCMvPolynomial`: within width `n` it is Clean's
  `toBoundedPolynomial`. `eval_toCMvPolynomial`: it evaluates, at a row of `n` cells, to
  Clean's evaluation of `e` on that row; Clean reads a missing cell as `0`, which is what the
  translation makes of a variable at or beyond `n`. `totalDegree_toCMvPolynomial_le` bounds its
  total degree by `degreeBound`. Within width `n`, Clean's evaluation reads only the first `n`
  cells of a row (`eval_fromArray_truncate`).

* `Component.toM3 c sep dir counted consSep push pull` is the component `c` as one table of
  width `c.width`: its flushes are its interactions, each on the side `dir` names for its
  channel, the separator `sep` names first, then the message's coordinates, then zeros
  (`flushPolys`), followed, if it has `assert` expressions, by its constraint flushes
  (`Component.constraintFlushes`): a push of `consSep` and the `assert` expressions as polynomials
  and a pull of `consSep` and zeros; its count columns are the coordinate-`1` variables of the
  interactions on the channels `counted` selects, in column order and each once. The separators,
  the sides and the counted channels are explicit data, so the map from Clean's channels to the
  bus is stated, not inferred.
* `flushPolys_eval`: on a row, an interaction's flush evaluates to the sixteen-slot tuple
  `flushTuple sep` of the interaction Clean evaluates on the row; `constraintFlushes_eval`: the
  constraint flushes evaluate to the push of the `assert` expressions' values and the pull of zeros.
* `constraintsHold_of_slotTuple`: a constraint push equal to the pull of zeros gives Clean's
  constraints on the row, for a component without lookups whose `assert` expressions fit in a
  tuple (Clean's `ConstraintsHold` is its `assert` expressions and its lookups).
* `mem_toM3_count_iff`: a count column is the variable of coordinate `1` of a counted
  interaction. `CountsAreVariables`, which a component's data decides, asks that every counted
  interaction's coordinate `1` be such a variable.

Written from the M3 model of leanVM's specification (§5.1, `sec:m3`, and §6, `sec:constraints`) and
Clean's semantics of a flat component at `42fe4b26` (`Clean/Air/FlatComponent.lean`,
`Clean/Circuit/Operations.lean`), and Clean's polynomial interface
(`Clean/Circuit/ExpressionPolynomial.lean`).

## Wrong readings excluded

* A variable at or beyond the width is not a free variable of the polynomial: it is `0`, as
  Clean's `Environment.fromArray` reads a missing cell.
* The degree bound is syntactic and can exceed the polynomial's degree (`x · y + x · y` is
  `2 · x · y`, `x · y - x · y` is `0`); it is an upper bound, never the degree.
* A flush carries no multiplicity: the side is the channel's (`dir`), never the sign of a
  multiplicity, which carries none in characteristic two. The table is faithful to a component
  whose multiplicities have no variable and the value `1` or `-1` (`UnitMultiplicities`,
  decidable). The `KECCAK` table's gated pulls (Clean's `pullIf`,
  multiplicity `-flag`) are flushed unconditionally, as the Rust flushes them: the
  push's counter `count·(1 + flag·(g + 1))` makes the pair one tuple on both sides at `flag = 0`,
  which the arithmetization's soundness accounts for.
* The constraint flushes are not Clean's interactions: Clean has no channel for them, and they
  cancel exactly where Clean's constraints hold.
* A message longer than fifteen coordinates, or more than fifteen `assert` expressions, is
  truncated by the sixteen-slot tuple.
-/

namespace Expression

open CPoly

variable {F : Type} [Field F] [DecidableEq F]

/-- The expression as a polynomial in `n` variables: variable `i` is `X i` when `i < n` and `0`
otherwise, as Clean reads a missing cell. -/
def toCMvPolynomial (n : ℕ) : Expression F → CMvPolynomial n F
  | var v => if h : v.index < n then CMvPolynomial.X ⟨v.index, h⟩ else 0
  | const c => CMvPolynomial.C c
  | add x y => x.toCMvPolynomial n + y.toCMvPolynomial n
  | mul x y => x.toCMvPolynomial n * y.toCMvPolynomial n

/-- The polynomial evaluates, at a row of `n` cells, to Clean's evaluation of the expression on
that row, over any prover data. -/
theorem eval_toCMvPolynomial {n : ℕ} (row : Fin n → F) (data : ProverData F)
    (e : Expression F) :
    (e.toCMvPolynomial n).eval row = e.eval (Environment.fromArray (Array.ofFn row) data) := by
  induction e with
  | var v =>
    simp only [toCMvPolynomial, eval]
    split_ifs with h
    · simp [CMvPolynomial.eval_X, h]
    · simp [CMvPolynomial.eval_zero, h]
  | const c => simp only [toCMvPolynomial, eval, CMvPolynomial.eval_C]
  | add x y hx hy => simp only [toCMvPolynomial, eval, CMvPolynomial.eval_add, hx, hy]
  | mul x y hx hy => simp only [toCMvPolynomial, eval, CMvPolynomial.eval_mul, hx, hy]

/-- For an expression within width `n`, the translation is Clean's polynomial of the
expression over `n` variables, read as a Mathlib polynomial. -/
theorem fromCMvPolynomial_toCMvPolynomial {n : ℕ} (e : Expression F) (h : e.WithinWidth n) :
    fromCMvPolynomial (e.toCMvPolynomial n) = e.toBoundedPolynomial n h := by
  induction e with
  | var v =>
    simp only [toCMvPolynomial, toBoundedPolynomial, show v.index < n from h, dite_true]
    exact CMvPolynomial.fromCMvPolynomial_X _
  | const c => exact CMvPolynomial.fromCMvPolynomial_C c
  | add x y hx hy =>
    simp only [toCMvPolynomial, toBoundedPolynomial, CPoly.map_add, hx h.1, hy h.2]
  | mul x y hx hy =>
    simp only [toCMvPolynomial, toBoundedPolynomial, CPoly.map_mul, hx h.1, hy h.2]

/-- Clean's syntactic degree bounds the polynomial's total degree. -/
theorem totalDegree_toCMvPolynomial_le (n : ℕ) (e : Expression F) :
    (e.toCMvPolynomial n).totalDegree ≤ e.degreeBound := by
  rw [CPoly.totalDegree_equiv (S := F)]
  induction e with
  | var v =>
    simp only [toCMvPolynomial, degreeBound]
    split_ifs
    · rw [CMvPolynomial.fromCMvPolynomial_X]
      rw [MvPolynomial.totalDegree_X]
    · rw [CPoly.map_zero, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  | const c =>
    rw [toCMvPolynomial, CMvPolynomial.fromCMvPolynomial_C, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  | add x y hx hy =>
    rw [toCMvPolynomial, CPoly.map_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max hx hy)
  | mul x y hx hy =>
    rw [toCMvPolynomial, CPoly.map_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hx hy)

omit [DecidableEq F] in
/-- An expression within width `n` reads only the first `n` cells of a row: its evaluation on
the row is its evaluation on those cells, a missing one `0`. -/
theorem eval_fromArray_truncate {n : ℕ} (row : Array F) (data : ProverData F)
    {e : Expression F} (h : e.WithinWidth n) :
    e.eval (Environment.fromArray row data) =
      e.eval (Environment.fromArray (Array.ofFn fun i : Fin n ↦ row[(i : ℕ)]?.getD 0) data) := by
  induction e with
  | var v =>
    simp [eval, show v.index < n from h]
  | const c => rfl
  | add x y hx hy => simp only [eval, hx h.1, hy h.2]
  | mul x y hx hy => simp only [eval, hx h.1, hy h.2]

omit [DecidableEq F] in
/-- The value of an expression that mentions no variable; `none` if it mentions one. -/
def constValue : Expression F → Option F
  | var _ => none
  | const c => some c
  | add x y => match x.constValue, y.constValue with
    | some a, some b => some (a + b)
    | _, _ => none
  | mul x y => match x.constValue, y.constValue with
    | some a, some b => some (a * b)
    | _, _ => none

end Expression

namespace LeanVM.Protocol

open CPoly Air.Flat

variable {F : Type} [FiniteField F] [DecidableEq F] {σ : Type}

/-! ## Flushes -/

/-- The sixteen coordinate polynomials of a tuple in a row of `n` variables: the separator `s`,
then the expressions `es`, then zeros. -/
def slotPolys (s : F) (n : ℕ) (es : List (Expression F)) : Vector (CMvPolynomial n F) 16 :=
  Vector.ofFn fun k ↦
    if k.val = 0 then CMvPolynomial.C s else ((es[k.val - 1]?).map (·.toCMvPolynomial n)).getD 0

/-- The sixteen-slot tuple of a separator and values: the separator, the values, then zeros. -/
def slotTuple (s : F) (vs : List F) : Vector F 16 :=
  Vector.ofFn fun k ↦ if k.val = 0 then s else vs[k.val - 1]?.getD 0

/-- The polynomials of a tuple evaluate, at a row, to the tuple of the expressions' values on the
row, over any prover data. -/
theorem slotPolys_eval (s : F) {n : ℕ} (row : Fin n → F) (data : ProverData F)
    (es : List (Expression F)) :
    (slotPolys s n es).map (·.eval row) =
      slotTuple s (es.map (·.eval (Environment.fromArray (Array.ofFn row) data))) := by
  apply Vector.ext
  intro k hk
  simp only [slotPolys, slotTuple, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs
  · exact CMvPolynomial.eval_C _ _
  · rw [List.getElem?_map]
    cases es[k - 1]? with
    | none => simp [CMvPolynomial.eval_zero]
    | some e => simp [Expression.eval_toCMvPolynomial row data]

/-- Slot `0` of a tuple's polynomials is its separator, a constant. -/
theorem slotPolys_zero (s : F) (n : ℕ) (es : List (Expression F)) :
    (slotPolys s n es)[0] = CMvPolynomial.C s := by
  simp [slotPolys]

omit [DecidableEq F] in
/-- A tuple of zeros is the separator's tuple with no value. -/
theorem slotTuple_zeros (s : F) {vs : List F} (h : ∀ v ∈ vs, v = 0) :
    slotTuple s vs = slotTuple s [] := by
  apply Vector.ext
  intro k hk
  simp only [slotTuple, Vector.getElem_ofFn]
  split_ifs
  · rfl
  · cases hv : vs[k - 1]? with
    | none => rfl
    | some v => simp [h v (List.mem_of_getElem? hv)]

/-- The sixteen coordinate polynomials of an interaction in a row of `n` variables: the separator
`sep` names for its channel, then the message's coordinates, then zeros. -/
def flushPolys (sep : RawChannel F → F) (n : ℕ) (i : AbstractInteraction F) :
    Vector (CMvPolynomial n F) 16 :=
  slotPolys (sep i.channel) n i.msg.toList

/-- The sixteen-slot tuple of an evaluated interaction: the separator, then the message, then
zeros. -/
def flushTuple (sep : RawChannel F → F) (i : Interaction F) : Vector F 16 :=
  Vector.ofFn fun k ↦ if k.val = 0 then sep i.channel else i.msg[k.val - 1]?.getD 0

/-- The flush polynomials evaluate, at a row, to the tuple of the interaction evaluated on the
row. -/
theorem flushPolys_eval (sep : RawChannel F → F) {n : ℕ} (row : Fin n → F)
    (data : ProverData F) (i : AbstractInteraction F) :
    (flushPolys sep n i).map (·.eval row) =
      flushTuple sep (i.eval (Environment.fromArray (Array.ofFn row) data)) := by
  rw [flushPolys, slotPolys_eval _ row data]
  apply Vector.ext
  intro k hk
  simp only [slotTuple, flushTuple, Vector.getElem_ofFn]
  split_ifs
  · rfl
  · simp [AbstractInteraction.eval]

/-- The first `a` message coordinates of a sixteen-slot tuple, after its separator. -/
def tupleMsg (a : ℕ) (v : Vector F 16) : Array F := Array.ofFn fun k : Fin a ↦ v[k.val + 1]?.getD 0

/-- A tuple's polynomials have total degree at most `d` when every expression's syntactic degree
is: the separator is a constant, the padding zero. -/
theorem totalDegree_slotPolys_le (s : F) {n d : ℕ} (es : List (Expression F))
    (h : ∀ e ∈ es, e.degreeBound ≤ d) (k : Fin 16) :
    ((slotPolys s n es).get k).totalDegree ≤ d := by
  simp only [slotPolys, Vector.get_ofFn]
  split_ifs
  · rw [CPoly.totalDegree_equiv (S := F), CMvPolynomial.fromCMvPolynomial_C,
      MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  · cases he : es[k.val - 1]? with
    | none =>
      rw [Option.map_none, Option.getD_none, CPoly.totalDegree_equiv (S := F), CPoly.map_zero,
        MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    | some e =>
      rw [Option.map_some, Option.getD_some]
      exact (Expression.totalDegree_toCMvPolynomial_le _ e).trans (h e (List.mem_of_getElem? he))

/-! ## A component as an M3 table -/

/-- One table of the M3 model: its width, flushes (a side and sixteen coordinate polynomials,
separator first) and count columns. -/
structure M3Table (F : Type) [FiniteField F] (σ : Type) where
  /-- The number of columns. -/
  width : ℕ
  /-- The bus flushes of a row. -/
  flushes : List (σ × Vector (CMvPolynomial width F) 16)
  /-- The columns whose cells must be nonzero. -/
  count : List (Fin width)

/-- The count column of an interaction: its coordinate `1`, when that is a variable below
`n`. -/
def countVar (n : ℕ) (i : AbstractInteraction F) : Option (Fin n) :=
  match i.msg.toArray[1]? with
  | some (Expression.var v) => if h : v.index < n then some ⟨v.index, h⟩ else none
  | _ => none

/-- The constraint flushes of the component `c` (§6, "Constraints", `sec:constraints`): none if it
has no `assert` expression; otherwise a push, on the side `push`, of the separator `consSep` and its
`assert` expressions, and a pull, on the side `pull`, of `consSep` and zeros. -/
def _root_.Air.Flat.Component.constraintFlushes (c : Component F) (consSep : F) (push pull : σ) :
    List (σ × Vector (CMvPolynomial c.width F) 16) :=
  if c.rowOperations.constraints.isEmpty then []
  else [(push, slotPolys consSep c.width c.rowOperations.constraints),
    (pull, slotPolys consSep c.width [])]

/-- The component `c` as one M3 table: its interactions as flushes, on the side `dir` names for the
channel, with the separator `sep` names, then its constraint flushes under `consSep`; and as count
columns, the coordinate-`1` variables of the interactions on the channels `counted` selects, in
column order and each once. -/
def _root_.Air.Flat.Component.toM3 (c : Component F) (sep : RawChannel F → F)
    (dir : RawChannel F → σ) (counted : RawChannel F → Bool) (consSep : F) (push pull : σ) :
    M3Table F σ where
  width := c.width
  flushes := c.rowOperations.interactions.map (fun i ↦ (dir i.channel, flushPolys sep c.width i)) ++
    c.constraintFlushes consSep push pull
  count := (List.finRange c.width).filter fun k ↦
    c.rowOperations.interactions.any fun i ↦ counted i.channel && countVar c.width i == some k

variable (c : Component F) (sep : RawChannel F → F) (dir : RawChannel F → σ)
  (counted : RawChannel F → Bool) (consSep : F) (push pull : σ)

omit [DecidableEq F] in
/-- Clean's constraints on a row make every `assert` expression of the component vanish there. -/
theorem eval_eq_zero_of_constraintsHold {env : Environment F}
    (h : c.operations.ConstraintsHold env) : ∀ e ∈ c.rowOperations.constraints, e.eval env = 0 :=
  ((Component.constraintsHold_iff env).mp h).1

/-- On a row of `c.width` cells, the constraint flushes evaluate to the push of the `assert`
expressions' values and the pull of zeros, under `consSep`, when the component has any. -/
theorem constraintFlushes_eval (row : Fin c.width → F) (data : ProverData F) :
    (c.constraintFlushes consSep push pull).map (fun f ↦ (f.1, f.2.map (·.eval row))) =
      if c.rowOperations.constraints.isEmpty then []
      else [(push, slotTuple consSep (c.rowOperations.constraints.map
          (·.eval (Environment.fromArray (Array.ofFn row) data)))),
        (pull, slotTuple consSep [])] := by
  unfold Component.constraintFlushes
  split_ifs
  · rfl
  · simp only [List.map_cons, List.map_nil, slotPolys_eval _ row data]

omit [DecidableEq F] in
/-- **The constraints.** For a component without lookups whose `assert` expressions fit in a tuple,
a push of their values under `consSep` that is the pull of zeros gives Clean's constraints on the
row. -/
theorem constraintsHold_of_slotTuple (hl : c.rowOperations.lookups = [])
    (hfit : c.rowOperations.constraints.length ≤ 15) {env : Environment F}
    (hz : slotTuple consSep (c.rowOperations.constraints.map (·.eval env)) =
      slotTuple consSep []) :
    c.operations.ConstraintsHold env := by
  rw [Component.constraintsHold_iff, Operations.ConstraintsHold, hl]
  refine ⟨fun e he ↦ ?_, fun l hl' ↦ absurd hl' List.not_mem_nil⟩
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he
  have h := congrArg (fun v : Vector F 16 ↦ v[m + 1]'(by omega)) hz
  simpa [slotTuple, List.getElem?_map, List.getElem?_eq_getElem hm] using h

/-- A flush's first coordinate is a separator, a constant: it takes one value on every row. -/
theorem toM3_separator {f : σ × Vector (CMvPolynomial c.width F) 16}
    (hf : f ∈ (c.toM3 sep dir counted consSep push pull).flushes) (r r' : Fin c.width → F) :
    (f.2[0]).eval r = (f.2[0]).eval r' := by
  obtain ⟨s, hs⟩ : ∃ s, f.2[0] = CMvPolynomial.C s := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
      exact ⟨_, slotPolys_zero _ _ _⟩
    · unfold Component.constraintFlushes at hf
      split_ifs at hf
      · exact absurd hf List.not_mem_nil
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact ⟨_, slotPolys_zero _ _ _⟩
        · rcases List.mem_singleton.mp hf with rfl
          exact ⟨_, slotPolys_zero _ _ _⟩
  rw [hs]
  show CMvPolynomial.eval₂ (RingHom.id F) r _ = CMvPolynomial.eval₂ (RingHom.id F) r' _
  rw [CMvPolynomial.eval₂_C, CMvPolynomial.eval₂_C]

/-- A count column is the coordinate-`1` variable of a counted interaction. -/
theorem mem_toM3_count_iff (k : Fin c.width) :
    k ∈ (c.toM3 sep dir counted consSep push pull).count ↔
      ∃ i ∈ c.rowOperations.interactions, counted i.channel ∧ countVar c.width i = some k := by
  show k ∈ List.filter _ _ ↔ _
  simp [List.mem_filter, List.any_eq_true]

/-- The flush polynomials' total degree is at most `d` when every message coordinate's and every
`assert` expression's syntactic degree is. -/
theorem toM3_flushes_degree {d : ℕ}
    (hm : ∀ i ∈ c.rowOperations.interactions, ∀ e ∈ i.msg.toList, e.degreeBound ≤ d)
    (ha : ∀ e ∈ c.rowOperations.constraints, e.degreeBound ≤ d) :
    ∀ f ∈ (c.toM3 sep dir counted consSep push pull).flushes, ∀ k,
      (f.2.get k).totalDegree ≤ d := by
  intro f hf k
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact totalDegree_slotPolys_le _ _ (hm i hi) k
  · unfold Component.constraintFlushes at hf
    split_ifs at hf
    · exact absurd hf List.not_mem_nil
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact totalDegree_slotPolys_le _ _ ha k
      · rcases List.mem_singleton.mp hf with rfl
        exact totalDegree_slotPolys_le _ _ (fun e he ↦ absurd he List.not_mem_nil) k

/-- Every counted interaction's coordinate `1` is a variable below the width: no read count
is a constant or out of the row. -/
def CountsAreVariables : Prop :=
  ∀ i ∈ c.rowOperations.interactions, counted i.channel → (countVar c.width i).isSome

instance : Decidable (CountsAreVariables c counted) :=
  inferInstanceAs (Decidable (∀ i ∈ c.rowOperations.interactions, _))

/-- Every interaction's multiplicity mentions no variable and has the value `1` or `-1`: a
flush stands for one message, its side given by `dir`, so a table drops no multiplicity. -/
def UnitMultiplicities : Prop :=
  ∀ i ∈ c.rowOperations.interactions, ∃ m, i.mult.constValue = some m ∧ (m = 1 ∨ m = -1)

instance : Decidable (UnitMultiplicities c) :=
  inferInstanceAs (Decidable (∀ i ∈ c.rowOperations.interactions, _))

end LeanVM.Protocol
