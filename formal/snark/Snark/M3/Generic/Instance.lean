/-
  Snark.M3.Generic.Instance

  M3 over a tuple of columns: an arithmetization's tables, constraints, flushes of any tuple
  width, count columns, rows, boundary blocks and public lines, and the relation it states of a
  tuple of columns, with no stack, layout, derived column or Keccak region; and today's stacked
  M3 relation read through it.
-/

module

public import Snark.M3.Instance

/-!
# M3 over a tuple of columns

`Snark.M3Instance` (`Snark/M3/Instance.lean`) states its relation of one committed stack, read
through a layout, with derived columns, flush tuples of width `16` and an optional Keccak region.
Here the relation is stated of a tuple of columns, one per column of the tables
(`Instance.Cols`), and the instance is only what the relation reads:

* **the data** (`Instance`): tables (`Shape`), constraint polynomials of degree at most `d`, flushes
  of tuple width `w`, count columns, executed rows and the honest padding rows, boundary blocks of
  width `w` (`BoundaryBlock`), and the public lines;
* **the relation** (`M3Holds I input cols`): every constraint vanishes on every row, the pushed
  tuples are a permutation of the pulled ones, every executed cell of a count column is nonzero,
  and the public lines hold; `M3Honest` adds the honest padding rows.

A single stack is a reading of the stack into the tuple (`Snark.M3Instance.column`, through the
layout and the derived columns), and an auxiliary predicate of the stack (the Keccak region's) is a
separate conjunct: today's relation is this one at the stack's reading, with the auxiliary
predicate (`m3Holds_iff`, at `toGeneric`).
-/

namespace Snark.M3.Generic

open LeanVM.Parameters CompPoly CPoly CMlPolynomialEval Iop

@[expose] public section

/-! ## The instance -/

/-- A boundary block: `2 ^ κ` tuples of width `w` on one side of the bus, coordinate by
coordinate. -/
structure BoundaryBlock (S : Shape) (w : ℕ) where
  /-- Log-height of the block. -/
  κ : ℕ
  /-- The side its tuples are on. -/
  side : Side
  /-- The `w` coordinates. -/
  coords : Vector (Coord S κ) w

/-- **An arithmetization over a tuple of columns**: everything its relation reads. -/
structure Instance extends Shape where
  /-- The public statement type. -/
  Stmt : Type
  /-- The width of a flushed tuple. -/
  w : ℕ
  /-- The constraint polynomials of each table, in the row's variables. -/
  constraints : (j : Fin ntab) → List (CMvPolynomial (width j) K)
  /-- The flush tuples of each table: a side and `w` coordinate polynomials. -/
  flushes : (j : Fin ntab) → List (Side × Vector (CMvPolynomial (width j) K) w)
  /-- The degree bound of every constraint and every flush coordinate. -/
  d : ℕ
  /-- Every constraint has total degree at most `d`. -/
  constraints_degree : ∀ j, ∀ C ∈ constraints j, C.totalDegree ≤ d
  /-- Every flush coordinate has total degree at most `d`. -/
  flushes_degree : ∀ j, ∀ f ∈ flushes j, ∀ k, (f.2.get k).totalDegree ≤ d
  /-- The count columns of each table. -/
  counts : (j : Fin ntab) → List (Fin (width j))
  /-- The row count of each table: its rows `x < rows j` are the executed rows. -/
  rows : Fin ntab → ℕ
  /-- A table's rows fit in its height. -/
  rows_le : ∀ j, rows j ≤ 2 ^ τ j
  /-- The public row an honest prover fills a padding row of each table with. -/
  padRow : (j : Fin ntab) → Fin (width j) → K
  /-- The boundary blocks. -/
  boundary : List (BoundaryBlock toShape w)
  /-- How many columns the statement fixes cells of. -/
  nLines : ℕ
  /-- The columns whose first two cells the statement fixes. -/
  publicLines : Stmt → Vector (PublicLine toShape) nLines

namespace Instance

variable (I : Instance)

/-- Log-height of a column: its table's. -/
abbrev κ (c : I.ColumnId) : ℕ := I.τ c.1

/-- **The columns of an instance**, each of its table's height. -/
abbrev Cols : Type := (c : I.ColumnId) → Column (I.κ c)

variable {I} (cols : I.Cols)

/-- Row `x` of table `j`. -/
def row (j : Fin I.ntab) (x : Fin (2 ^ I.τ j)) : Fin (I.width j) → K :=
  fun i ↦ (cols ⟨j, i⟩).values.get x

/-- The value of a boundary coordinate at row `x` of its block. -/
def coordCell {κ : ℕ} : Coord I.toShape κ → Fin (2 ^ κ) → K
  | .const c, _ => c
  | .known col, x => col.values.get x
  | .committed c h, x => (cols c).values.get (Fin.cast (congrArg (2 ^ ·) h.symm) x)

variable (I) in
/-- The executed rows of table `j`, in order. -/
def executed (j : Fin I.ntab) : List (Fin (2 ^ I.τ j)) :=
  (List.finRange (2 ^ I.τ j)).filter fun x ↦ decide (x.val < I.rows j)

/-- The tuples of one side flushed by the tables: every table, every flush of that side, every
executed row. -/
def flushTuples (s : Side) : List (Vector K I.w) :=
  (List.finRange I.ntab).flatMap fun j ↦
    ((I.flushes j).filter fun f ↦ decide (f.1 = s)).flatMap fun f ↦
      (I.executed j).map fun x ↦ f.2.map fun P ↦ P.eval (row cols j x)

/-- The tuples of one side on the boundary blocks. -/
def boundaryTuples (s : Side) : List (Vector K I.w) :=
  (I.boundary.filter fun b ↦ decide (b.side = s)).flatMap fun b ↦
    (List.finRange (2 ^ b.κ)).map fun x ↦ b.coords.map fun co ↦ coordCell cols co x

/-- Every tuple of one side of the bus. -/
def tuples (s : Side) : List (Vector K I.w) := flushTuples cols s ++ boundaryTuples cols s

/-! ## The relation, clause by clause -/

/-- Every constraint vanishes on every row of its table. -/
def ConstraintsVanish : Prop := ∀ j, ∀ C ∈ I.constraints j, ∀ x, C.eval (row cols j x) = 0

/-- The pushed tuples are one multiset with the pulled tuples. -/
def Balanced : Prop := (tuples cols .push).Perm (tuples cols .pull)

/-- Every executed cell of every count column is nonzero. -/
def CountsNonzero : Prop :=
  ∀ j, ∀ i ∈ I.counts j, ∀ x : Fin (2 ^ I.τ j), x.val < I.rows j → (cols ⟨j, i⟩).values.get x ≠ 0

/-- Every padding row holds its table's public padding row. -/
def PaddingHonest : Prop := ∀ j, ∀ x : Fin (2 ^ I.τ j), I.rows j ≤ x.val → row cols j x = I.padRow j

/-- Cells `0` and `1` of every column the statement fixes hold their values. -/
def PublicLinesHold (input : I.Stmt) : Prop :=
  ∀ l ∈ (I.publicLines input).toList,
    (cols l.col).values.get ⟨0, Nat.two_pow_pos _⟩ = l.cell0 ∧
      (cols l.col).values.get ⟨1, Nat.one_lt_two_pow l.pos.ne'⟩ = l.cell1

end Instance

/-- **The M3 relation of a tuple of columns**: the constraints vanish, the bus balances, the
counts are nonzero and the public lines hold. -/
def M3Holds (I : Instance) (input : I.Stmt) (cols : I.Cols) : Prop :=
  Instance.ConstraintsVanish cols ∧ Instance.Balanced cols ∧ Instance.CountsNonzero cols ∧
    Instance.PublicLinesHold cols input

/-- The relation completeness starts from: `M3Holds`, and every padding row holds its public
row. -/
def M3Honest (I : Instance) (input : I.Stmt) (cols : I.Cols) : Prop :=
  M3Holds I input cols ∧ Instance.PaddingHonest cols

/-! ## Today's stacked instance -/

/-- A boundary block of width `16` as a generic one. -/
def ofBlock {S : Shape} (b : Snark.BoundaryBlock S) : BoundaryBlock S 16 := ⟨b.κ, b.side, b.coords⟩

/-- **The data of a stacked instance**: its tables, constraints, flushes of width `16`, counts,
rows, boundary blocks and public lines, without the stack, the layout, the derived columns and
the Keccak region. -/
def toGeneric (I : M3Instance) : Instance where
  toShape := I.toShape
  Stmt := I.Stmt
  w := 16
  constraints := I.constraints
  flushes := I.flushes
  d := I.d
  constraints_degree := I.constraints_degree
  flushes_degree := I.flushes_degree
  counts := I.counts
  rows := I.rows
  rows_le := I.rows_le
  padRow := I.padRow
  boundary := I.boundary.map ofBlock
  nLines := I.nLines
  publicLines := I.publicLines

/-- The tuples of a stacked instance are its generic data's at the stack's columns. -/
theorem tuples_toGeneric (I : M3Instance) (q : Column I.μ) (s : Side) :
    Instance.tuples (I := toGeneric I) (I.column q) s = I.tuples q s := by
  simp only [Instance.tuples, M3Instance.tuples, Instance.flushTuples, M3Instance.flushTuples,
    Instance.boundaryTuples, M3Instance.boundaryTuples, toGeneric, List.filter_map,
    List.flatMap_map, Function.comp_def, ofBlock]
  congr 1
  refine List.flatMap_congr fun b _ ↦ List.map_congr_left fun x _ ↦ ?_
  congr 1
  funext co
  cases co <;> rfl

/-- **Today's stacked relation is the tuple relation at the stack's columns**, with the Keccak
region's predicate. -/
theorem m3Holds_iff (I : M3Instance) (input : I.Stmt) (q : Column I.μ) :
    Snark.M3Holds I input q ↔ M3Holds (toGeneric I) input (I.column q) ∧ I.aux q := by
  unfold Snark.M3Holds M3Holds M3Instance.Balanced Instance.Balanced
  rw [tuples_toGeneric, tuples_toGeneric]
  simp only [and_assoc]
  rfl

/-- The honest relations agree likewise. -/
theorem m3Honest_iff (I : M3Instance) (input : I.Stmt) (q : Column I.μ) :
    Snark.M3Honest I input q ↔ (M3Honest (toGeneric I) input (I.column q) ∧ I.aux q) := by
  unfold Snark.M3Honest M3Honest
  rw [m3Holds_iff]
  constructor
  · rintro ⟨⟨h, ha⟩, hp⟩
    exact ⟨⟨h, hp⟩, ha⟩
  · rintro ⟨⟨h, hp⟩, ha⟩
    exact ⟨⟨h, ha⟩, hp⟩

end
end Snark.M3.Generic
