/-
  Snark.M3.Generic.Instance

  M3 over a tuple of columns: an arithmetization's tables, constraints, flushes of any tuple
  width, count columns, rows, boundary blocks and public lines, the quantities the protocol's
  schedule reads off it, and the relation it states of a tuple of columns, with no stack,
  layout, derived column or Keccak region.
-/

module

public import Snark.Piop.Field
public import Iop.Bridges.ToCompPoly.Multilinear
public import CompPoly.Multivariate.Basic

/-!
# M3 over a tuple of columns

The relation is stated of a tuple of columns, one per column of the tables (`Instance.Cols`), and the instance is only what the relation reads:

* **the data** (`Instance`): tables (`Shape`), constraint polynomials of degree at most `d`, flushes of tuple width `w`, count columns, executed rows and the honest padding rows, boundary blocks of width `w` (`BoundaryBlock`), and the public lines;
* **the schedule**: the *sumcheck tables* are those with a constraint, a flush or a count column; `τmax` is the largest log-height among them, `B` the number of their constraints, `μBus` the log-height of the bus's leaf stacks, and the claim counts (`busClaims`, `tableClaims`, `pubClaims`) are how many claims the phases pool;
* **the relation** (`M3Holds I input cols`): every constraint vanishes on every row, the pushed tuples are a permutation of the pulled ones, every executed cell of a count column is nonzero, and the public lines hold; `M3Honest` adds the honest padding rows.

A single stack is a reading of the stack into the tuple (`Snark.M3Instance.column`, through the layout and the derived columns), and an auxiliary predicate of the stack (the Keccak region's) is a separate conjunct (`m3Holds_iff`).
-/

namespace Snark

open Common.Parameters CompPoly CPoly CMlPolynomialEval Iop

@[expose] public section

/-! ## Columns of an instance -/

/-- A side of the bus: a tuple is provided (`push`) or consumed (`pull`). -/
inductive Side
  | push
  | pull
  deriving DecidableEq, Repr

/-- The tables of an instance: how many, and each one's log-height and width. -/
structure Shape where
  /-- Number of tables. -/
  ntab : ℕ
  /-- Log-height of each table: the announced sizes. -/
  τ : Fin ntab → ℕ
  /-- Width of each table. -/
  width : Fin ntab → ℕ

/-- A column: table `j`, column `i`. -/
abbrev Shape.ColumnId (S : Shape) : Type := Σ j : Fin S.ntab, Fin (S.width j)

/-! ## Boundary blocks and public lines -/

/-- One coordinate of a boundary tuple on a block of height `2 ^ κ`: a constant, a column both
parties know (the index column `g^i`, the bytecode column), or a committed column of the same
height. -/
inductive Coord (S : Shape) (κ : ℕ)
  | const (c : K)
  | known (col : Column κ)
  | committed (c : S.ColumnId) (h : S.τ c.1 = κ)

/-- The committed column a coordinate names, if it names one. -/
def Coord.committed? {S : Shape} {κ : ℕ} : Coord S κ → Option S.ColumnId
  | .committed c _ => some c
  | _ => none

/-- A boundary block (§5.4): `2 ^ κ` tuples of width `w` on one side of the bus, coordinate by
coordinate. -/
structure BoundaryBlock (S : Shape) (w : ℕ) where
  /-- Log-height of the block. -/
  κ : ℕ
  /-- The side its tuples are on. -/
  side : Side
  /-- The `w` coordinates, the separator first. -/
  coords : Vector (Coord S κ) w

/-- A column whose first two cells the public statement fixes (§8.2: the two public words are
the first two memory cells). -/
structure PublicLine (S : Shape) where
  /-- The column. -/
  col : S.ColumnId
  /-- The value cell 0 must hold. -/
  cell0 : K
  /-- The value cell 1 must hold. -/
  cell1 : K
  /-- Whether the proof carries the value claimed for this column on the line through its two
  cells (§8.2: it does for the two low limbs of the memory, and not for the top limb, whose
  value is known to be zero). It fixes the transcript, not the relation. -/
  sent : Bool
  /-- The column has a cell 1. -/
  pos : 0 < S.τ col.1

end

end Snark

namespace Snark.M3.Generic

open Common.Parameters CompPoly CPoly CMlPolynomialEval Iop

@[expose] public section

/-! ## The instance -/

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

/-- The first `m` of `N` indices, by filtering or by casting. -/
theorem filter_finRange_lt : ∀ {N m : ℕ} (h : m ≤ N),
    (List.finRange N).filter (fun x ↦ decide (x.val < m)) = (List.finRange m).map (Fin.castLE h)
  | 0, 0, _ => rfl
  | N + 1, m, h => by
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    by_cases hm : m ≤ N
    · have hl : ¬ (Fin.last N).val < m := by simp; omega
      rw [List.filter_cons_of_neg (by simpa using hl), List.filter_nil, List.append_nil]
      have ih := filter_finRange_lt hm
      rw [show (fun x : Fin (N + 1) ↦ decide (x.val < m)) ∘ Fin.castSucc =
        fun x : Fin N ↦ decide (x.val < m) from rfl, ih, List.map_map]
      rfl
    · have hmN : m = N + 1 := by omega
      subst hmN
      rw [List.filter_cons_of_pos (by simp), List.filter_eq_self.mpr (fun x _ ↦ by simp),
        List.finRange_succ_last, List.map_append, List.map_map, List.map_cons, List.map_nil]
      rfl

/-- The executed rows of table `j` are its first `rows j` rows. -/
theorem executed_eq (I : Instance) (j : Fin I.ntab) :
    I.executed j = (List.finRange (I.rows j)).map (Fin.castLE (I.rows_le j)) :=
  filter_finRange_lt (I.rows_le j)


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

/-! ## What the schedule reads off the instance -/

variable (I : Instance)


/-- A table the table sumcheck visits: one with a constraint, a flush or a count column. The
others are column groups the sumcheck never sees. -/
def SumcheckTable (j : Fin I.ntab) : Prop :=
  I.constraints j ≠ [] ∨ I.flushes j ≠ [] ∨ I.counts j ≠ []

instance instDecidableSumcheckTable (j : Fin I.ntab) : Decidable (I.SumcheckTable j) :=
  decidable_of_iff ((I.constraints j).isEmpty = false ∨ (I.flushes j).isEmpty = false ∨
    (I.counts j).isEmpty = false) (by simp [SumcheckTable])

/-- The sumcheck tables, as a type. -/
abbrev SumcheckTables : Type := {j : Fin I.ntab // I.SumcheckTable j}

/-- The largest log-height among the sumcheck tables: the number of rounds of the table
sumcheck. -/
def τmax : ℕ := Finset.univ.sup fun j : I.SumcheckTables ↦ I.τ j.1

/-- Every sumcheck table's log-height is at most `τmax`. -/
theorem τ_le_τmax (j : I.SumcheckTables) : I.τ j.1 ≤ I.τmax :=
  Finset.le_sup (f := fun j : I.SumcheckTables ↦ I.τ j.1) (Finset.mem_univ j)

/-- The number of constraints of the sumcheck tables: the batching challenge of the table
sumcheck takes one power per constraint, then three for the bus sides. -/
def B : ℕ := ∑ j : I.SumcheckTables, (I.constraints j.1).length

/-- The number of leaves of the push side of the bus: one per row of every pushing boundary
block and of every push flush of every table. -/
def pushLeaves : ℕ :=
  ((I.boundary.filter fun b ↦ decide (b.side = .push)).map fun b ↦ 2 ^ b.κ).sum +
    ((List.finRange I.ntab).map fun j ↦
      ((I.flushes j).filter fun f ↦ decide (f.1 = .push)).length * 2 ^ I.τ j).sum

/-- The log-height of the bus's leaf stacks: the push side's leaves, stacked largest first at
aligned offsets with no floor on the depth (`leaf.rs`). The pull and count trees take
the same depth, which the deployed prover asserts of its layouts (`leaf.rs`, the count
tree padded to it; the verifier's own check, `leaf.rs` at `a386121f`, is removed
at `127510d1`, whose verifier walks the three trees at the push side's depth) and an instance
does not guarantee: the bus phase assumes it of the instance. -/
def μBus : ℕ := Nat.clog 2 I.pushLeaves

/-- The committed columns the boundary blocks name, each once, in the order in which the sides,
their blocks and their coordinates first name it: the columns the bus phase pools a claim on. -/
def boundaryColumns : List I.ColumnId :=
  (([Side.push, Side.pull].flatMap fun s ↦
    (I.boundary.filter fun b ↦ decide (b.side = s)).flatMap fun b ↦
      b.coords.toList.filterMap Coord.committed?)).eraseDups

/-- The number of columns of the sumcheck tables: one claim each after the table sumcheck. -/
def tableColumns : ℕ := ∑ j : I.SumcheckTables, I.width j.1

/-- The claims pooled after the bus phase: one per boundary column. -/
abbrev busClaims : ℕ := I.boundaryColumns.length

/-- The claims pooled after the table sumcheck: the bus phase's and one per column of each
sumcheck table. -/
abbrev tableClaims : ℕ := I.busClaims + I.tableColumns

/-- The claims pooled after the public-input phase: one more per public line. -/
abbrev pubClaims : ℕ := I.tableClaims + I.nLines

variable {I} (cols : I.Cols)

/-! ## The relation, clause by clause -/

/-- Every constraint vanishes on every row of its table. -/
def ConstraintsVanish : Prop := ∀ j, ∀ C ∈ I.constraints j, ∀ x, C.eval (row cols j x) = 0

/-- The pushed tuples are one multiset with the pulled tuples. -/
def Balanced : Prop := (tuples cols .push).Perm (tuples cols .pull)

/-- Every executed cell of every count column is nonzero. -/
def CountsNonzero : Prop :=
  ∀ j, ∀ i ∈ I.counts j, ∀ x : Fin (2 ^ I.τ j), x.val < I.rows j → (cols ⟨j, i⟩).values.get x ≠ 0

/-- Every padding row agrees with its table's public padding row where the bus reads it: its count
cells are the padding row's, and each of its flushes' tuples is the padding row's (§8.3). Another
cell need not be (a derived column's, an index read off the row number there); what an honest
prover commits, and what completeness, not soundness, needs. -/
def PaddingHonest : Prop :=
  ∀ j, ∀ x : Fin (2 ^ I.τ j), I.rows j ≤ x.val →
    (∀ c ∈ I.counts j, row cols j x c = I.padRow j c) ∧
    ∀ f : Fin (I.flushes j).length,
      (I.flushes j)[f].2.map (·.eval (row cols j x)) = (I.flushes j)[f].2.map (·.eval (I.padRow j))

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

-- Every clause is a finite check over computable data.
deriving instance Decidable for Instance.ConstraintsVanish, Instance.Balanced,
  Instance.CountsNonzero, Instance.PaddingHonest, Instance.PublicLinesHold, M3Holds, M3Honest

end
end Snark.M3.Generic
