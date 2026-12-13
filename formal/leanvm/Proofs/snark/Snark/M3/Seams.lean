/-
  Snark.M3.Seams

  An instance over a tuple of columns read off an oracle, with a staged predicate the table
  sumcheck carries; the claims, forms and seams between the phases of the M3 front.
-/

module

public import Snark.M3.Generic.Instance
public import Snark.Bridges.ToArkLib.Oracles

/-!
# Instances read off an oracle

The typed M3 is stated of an oracle `o : O` and a reading of it into the instance's columns, `cols : O → I.Cols` (`OracleInstance`): a stacked instance's oracle is its one committed stack, read through the layout and its derived columns (`Snark.M3Instance.toOracle`).

An oracle may also owe an *auxiliary predicate* that no challenge of the front checks but a later reduction consumes at the table sumcheck's point (a stacked instance's Keccak region, `Snark.M3Instance.keccakStaged`). It is carried along the table sumcheck's challenges as a staged predicate (`Staged`): `full` before the first challenge, `stage ch` after the challenges `ch`, `atPoint pt` at the final point (the challenges reversed), holding at every point when it holds in full, and kept broken by a fresh challenge except at one value at most. The trivial one is `Staged.trivial`.

The relation of an oracle (`OracleInstance.Holds`) is the tuple relation `Holds` of its columns and the auxiliary predicate (`holds_iff`).
-/

namespace Snark.M3.Generic

open Common.Parameters CompPoly CPoly CMlPolynomialEval Iop

@[expose] public section

/-! ## Staged predicates -/

/-- **A predicate of an oracle staged along `n` challenges**: in full, after the challenges drawn
so far (in the order drawn), and at a point (in coordinate order). -/
structure Staged (O : Type) (n : ℕ) where
  /-- The predicate before the first challenge. -/
  full : O → Prop
  /-- The predicate after the challenges drawn so far. -/
  stage : List E → O → Prop
  /-- The predicate at a point. -/
  atPoint : List E → O → Prop
  /-- The predicate in full is decidable. -/
  decFull : DecidablePred full
  /-- Before the first challenge, the predicate in full. -/
  stage_nil : ∀ o, stage [] o ↔ full o
  /-- After the last challenge, the predicate at the point, the challenges reversed. -/
  stage_full : ∀ o {ch : List E}, ch.length = n → (stage ch o ↔ atPoint ch.reverse o)
  /-- The predicate in full holds at every point. -/
  atPoint_of_full : ∀ {o}, full o → ∀ pt, atPoint pt o
  /-- A broken stage stays broken after a fresh challenge but at one value at most. -/
  escape : ∀ o {ch : List E}, ch.length < n → ¬ stage ch o →
    Nat.card {x : E // stage (ch ++ [x]) o} ≤ 1

instance {O : Type} {n : ℕ} (A : Staged O n) : DecidablePred A.full := A.decFull

/-- The predicate that always holds. -/
def Staged.trivial (O : Type) (n : ℕ) : Staged O n where
  full _ := True
  stage _ _ := True
  atPoint _ _ := True
  decFull _ := instDecidableTrue
  stage_nil _ := Iff.rfl
  stage_full _ _ _ := Iff.rfl
  atPoint_of_full _ _ := True.intro
  escape _ _ _ hne := absurd True.intro hne

/-! ## Instances read off an oracle -/

/-- **An instance read off an oracle**: an instance over a tuple of columns, the oracle's type,
its reading into the columns, and the auxiliary predicate the table sumcheck carries. -/
structure OracleInstance extends Instance where
  /-- The oracle. -/
  O : Type
  /-- The columns read off the oracle. -/
  cols : O → toInstance.Cols
  /-- The auxiliary predicate, staged along the table sumcheck's `τmax` challenges. -/
  aux : Staged O toInstance.τmax

namespace OracleInstance

variable (I : OracleInstance)

/-- Row `x` of table `j`, read off the oracle. -/
abbrev row (q : I.O) (j : Fin I.ntab) (x : Fin (2 ^ I.τ j)) : Fin (I.width j) → K :=
  Instance.row (I.cols q) j x

/-- The value of a boundary coordinate at row `x` of its block, read off the oracle. -/
abbrev coordCell (q : I.O) {κ : ℕ} (co : Coord I.toShape κ) (x : Fin (2 ^ κ)) : K :=
  Instance.coordCell (I.cols q) co x

/-- The tuples of one side flushed by the tables, read off the oracle. -/
abbrev flushTuples (q : I.O) (s : Side) : List (Vector K I.w) := Instance.flushTuples (I.cols q) s

/-- The tuples of one side on the boundary blocks, read off the oracle. -/
abbrev boundaryTuples (q : I.O) (s : Side) : List (Vector K I.w) :=
  Instance.boundaryTuples (I.cols q) s

/-- Every tuple of one side of the bus, read off the oracle. -/
abbrev tuples (q : I.O) (s : Side) : List (Vector K I.w) := Instance.tuples (I.cols q) s

/-- A side's tuples: the tables' flushes, then the boundary blocks. -/
theorem tuples_eq (q : I.O) (s : Side) :
    I.tuples q s = I.flushTuples q s ++ I.boundaryTuples q s := rfl

/-- Every constraint vanishes on every row of its table. -/
abbrev ConstraintsVanish (q : I.O) : Prop := Instance.ConstraintsVanish (I.cols q)

/-- The pushed tuples are one multiset with the pulled tuples. -/
abbrev Balanced (q : I.O) : Prop := Instance.Balanced (I.cols q)

/-- Every executed cell of every count column is nonzero. -/
abbrev CountsNonzero (q : I.O) : Prop := Instance.CountsNonzero (I.cols q)

/-- Every padding row agrees with its table's public padding row where the bus reads it. -/
abbrev PaddingHonest (q : I.O) : Prop := Instance.PaddingHonest (I.cols q)

/-- Cells 0 and 1 of every column the statement fixes hold their values. -/
abbrev PublicLinesHold (input : I.Stmt) (q : I.O) : Prop :=
  Instance.PublicLinesHold (I.cols q) input

/-- **The relation of an oracle**: the M3 relation of its columns, and the auxiliary predicate. -/
def Holds (input : I.Stmt) (q : I.O) : Prop :=
  I.ConstraintsVanish q ∧ I.Balanced q ∧ I.CountsNonzero q ∧ I.PublicLinesHold input q ∧
    I.aux.full q

instance (input : I.Stmt) (q : I.O) : Decidable (I.Holds input q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The relation completeness starts from: `Holds`, and every padding row holds its public row. -/
def Honest (input : I.Stmt) (q : I.O) : Prop := I.Holds input q ∧ I.PaddingHonest q

/-- **The relation of an oracle is the tuple relation of its columns** with the auxiliary
predicate. -/
theorem holds_iff (input : I.Stmt) (q : I.O) :
    I.Holds input q ↔ M3Holds I.toInstance input (I.cols q) ∧ I.aux.full q := by
  unfold Holds M3Holds
  simp only [and_assoc]

/-- The honest relations agree likewise. -/
theorem honest_iff (input : I.Stmt) (q : I.O) :
    I.Honest input q ↔ M3Honest I.toInstance input (I.cols q) ∧ I.aux.full q := by
  unfold Honest M3Honest
  rw [holds_iff]
  exact ⟨fun ⟨⟨h, ha⟩, hp⟩ ↦ ⟨⟨h, hp⟩, ha⟩, fun ⟨⟨h, hp⟩, ha⟩ ↦ ⟨⟨h, ha⟩, hp⟩⟩

end OracleInstance

/-! ## Row polynomials and forms -/

namespace Instance

variable (I : Instance)

/-- A polynomial of a row of table `j` within the instance's degree bound. -/
abbrev RowPoly (j : Fin I.ntab) : Type :=
  {p : CMvPolynomial (I.width j) K // p.totalDegree ≤ I.d}

/-- A form on table `j`: a weighted sum, with weights in `E`, of row polynomials. -/
abbrev Form (j : Fin I.ntab) : Type := List (E × I.RowPoly j)

/-- The point of a sumcheck table inside the point of the table sumcheck: its low `τ j`
coordinates. -/
def lowPoint (p : Vector E I.τmax) (j : I.SumcheckTables) : Vector E (I.τ j.1) :=
  Vector.cast (min_eq_left (I.τ_le_τmax j)) (p.take (I.τ j.1))

end Instance

namespace OracleInstance

variable (I : OracleInstance)

/-- The virtual table of a row polynomial: its value on every row of the table, lifted to
`E`. -/
def virtualTable (q : I.O) (j : Fin I.ntab) (P : CMvPolynomial (I.width j) K) :
    CMlPolynomialEval E (I.τ j) :=
  Vector.ofFn fun x ↦ ofK (P.eval (I.row q j x))

/-- The value of a form on the oracle at a point of its table: the weighted sum of the virtual
tables' extensions there. -/
def Form.eval {j : Fin I.ntab} (f : I.Form j) (q : I.O) (z : Vector E (I.τ j)) : E :=
  (f.map fun t ↦ t.1 * evalMle (I.virtualTable q j t.2.1) z).sum

end OracleInstance

end
end Snark.M3.Generic

/-!
# Claims and seams

The oracle protocol's front is four phases, `commit ⟫ bus ⟫ table ⟫ pub`, each a reduction from a statement to a statement over the oracle `q`. The statement types between phases and the relations on them are fixed here, so a phase is built and proved knowing only its two seams. A claim (`ColumnClaim`) says one column's extension at a point of `E` equals a value.

The bus phase hands on more than claims: the point `ζ` it ended at, since the table sumcheck runs at it (§5.5), and the *forms* it built, one per side and sumcheck table, each a weighted sum of row polynomials of the table (`Form`); the forms' values at `ζ` must add up, side by side, to the totals the bus phase computed (`totals`). A row polynomial is one of the instance's degree, at most `d` by type: the table sumcheck's round polynomials have degree `d + 1`, so its completeness is owed only on terms within the bound. No polynomial with coefficients in `E` is built: the row polynomials are over `K` and the weights carry `E`.

* `commit`: the statement is the public input; it holds when `Holds` of the oracle itself. Completeness starts from `commitHonest`, which also asks the padding rows to be honest (`Honest`): soundness cannot extract them.
* `bus`: the point, the forms and totals, and the boundary claims; it holds when every constraint's extension is zero at the point, the forms sum to the totals, every claim holds, and so do the public lines and the auxiliary predicate.
* `table`: column claims and the table sumcheck's point; it holds when every claim and the public lines hold, and the auxiliary predicate at the point (`Staged.atPoint`).
* `pub`: column claims and the point; it holds when every claim holds, and the auxiliary predicate at the point.

The claim pools have the sizes the instance fixes (`busClaims`, `tableClaims`, `pubClaims`): one claim per boundary column, then per column of each sumcheck table, then per public line. A seam says which claims hold, not which values a phase pools: that is fixed by the phase's knowledge soundness. Seams carry no challenge; the escape "violated on the cube, zero at `ζ`" is charged to the bus phase, where `ζ` is drawn (§5.5).
-/

namespace Snark

open Common.Parameters CompPoly CPoly CMlPolynomialEval M3.Generic

@[expose] public section

/-- The one oracle of the protocol, as an oracle family. -/
abbrev TheOracle (I : OracleInstance) : Fin 1 → Type := OneOracle I.O

/-! ## Claims -/

/-- A claim on one column: its extension at a point equals a value. -/
structure ColumnClaim (I : OracleInstance) where
  /-- The column. -/
  col : I.ColumnId
  /-- The point, in `E`. -/
  point : Vector E (I.κ col)
  /-- The claimed value. -/
  value : E

/-- The claim holds of the oracle `q`. -/
def ColumnClaim.Holds {I : OracleInstance} (q : I.O) (c : ColumnClaim I) : Prop :=
  eval₂Mle (I.cols q c.col).values (algebraMap K E) c.point = c.value

/-! ## Seam statements -/

/-- What the bus phase hands on, in the shape of the Rust verifier's `BusResult`: the point `ζ`
the bus phase ended at, the forms it built per side (push, pull, count) and sumcheck table, their
totals per side, and the boundary columns' claims. -/
structure BusOut (I : OracleInstance) where
  /-- The point, on the sumcheck tables' variables. -/
  point : Vector E I.τmax
  /-- The forms, per side and sumcheck table. -/
  forms : Fin 3 → (j : I.SumcheckTables) → I.Form j.1
  /-- The totals the forms must sum to, per side. -/
  totals : Fin 3 → E
  /-- The boundary columns' claims. -/
  columns : Vector (ColumnClaim I) I.busClaims

/-- What the table sumcheck hands on: column claims, and the point it ended at, at which the
auxiliary predicate now holds. -/
structure TableOut (I : OracleInstance) where
  /-- The column claims. -/
  columns : Vector (ColumnClaim I) I.tableClaims
  /-- The sumcheck's final point, in coordinate order. -/
  point : Vector E I.τmax

/-- What the public-input phase hands on: column claims, now with the public lines' claims, and
the table sumcheck's point. -/
structure PubOut (I : OracleInstance) where
  /-- The column claims. -/
  columns : Vector (ColumnClaim I) I.pubClaims
  /-- The table sumcheck's final point. -/
  point : Vector E I.τmax

/-! ## Seam relations

Each is a set of `((statement, oracle), witness)` with the one oracle and the witness trivial:
after the commit phase the oracle is the witness. -/

/-- The oracle behind the one-oracle family. -/
abbrev theStack {I : OracleInstance} (o : ∀ i, TheOracle I i) : I.O := o 0

namespace Seam

variable (I : OracleInstance)

/-- The seam of a predicate of the statement and the oracle. -/
def of {S : Type} (P : S → I.O → Prop) : Set ((S × ∀ i, TheOracle I i) × Unit) :=
  {p | P p.1.1 (theStack p.1.2)}

/-- After the commit phase: `Holds` of the oracle itself, which pins the oracle to the witness
of record. -/
def commit := of I I.Holds

/-- Before the bus phase, for completeness: `Honest`, the padding rows honest too. -/
def commitHonest := of I I.Honest

/-- After the bus phase: every constraint of every sumcheck table has extension zero at the
point, every side's forms sum to the side's total at the point, every boundary claim holds, and
what the bus did not touch. -/
def bus := of I fun (s : I.Stmt × BusOut I) q ↦
  (∀ j : I.SumcheckTables, ∀ C ∈ I.constraints j.1,
    evalMle (I.virtualTable q j.1 C) (I.lowPoint s.2.point j) = 0) ∧
  (∀ side, ∑ j : I.SumcheckTables,
    OracleInstance.Form.eval I (s.2.forms side j) q (I.lowPoint s.2.point j) = s.2.totals side) ∧
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.PublicLinesHold s.1 q ∧ I.aux.full q

/-- After the table sumcheck: every column claim holds, the public lines hold, and the auxiliary
predicate holds at the point. -/
def table := of I fun (s : I.Stmt × TableOut I) q ↦
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.PublicLinesHold s.1 q ∧
    I.aux.atPoint s.2.point.toList q

/-- After the public-input phase: every column claim holds, and the auxiliary predicate at the
table sumcheck's point. -/
def pub := of I fun (s : I.Stmt × PubOut I) q ↦
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.aux.atPoint s.2.point.toList q

end Seam

end
end Snark
