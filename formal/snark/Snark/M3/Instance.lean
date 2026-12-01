/-
  Snark.M3.Instance

  The abstract instance the proof system is stated over, and the relation it proves knowledge of.
-/

module

import Common.Statement.Fast.Keccak
import FastFields.QuadExt
import FastFields.FieldWords
import Iop.RoundByRound.Prog
import Snark.FiatShamir.KeccakHash
import Common.FieldBits
public import Snark.Piop.Field
public import Common.KeccakLanes
public import Snark.Bridges.ToArkLib.Oracles
public import Iop.Bridges.ToCompPoly.Multilinear
public import Iop.Stack
public import CompPoly.Multivariate.Basic
public import Snark.M3.Generic.Instance

/-!
# The M3 instance and the relation `M3Holds`

An `M3Instance` is everything the verifier reads about an arithmetization: the tables with their
log-heights and widths; per table, the constraint polynomials that must vanish on every row
(§5.5) and the bus flushes, each a side and sixteen coordinate polynomials with the domain
separator first (§5.1); a bound `d` on the total degree of both (leanVM's is 2); the count
columns whose cells must be nonzero (§6.2); the boundary blocks, tuples the verifier's side of
the bus provides or consumes, with constant, publicly known or committed coordinates (§5.4); the
layout of every column inside the one committed stack `q`; the columns that are not committed but
derived from the stack (`derived`: for leanISA, the `KECCAK` table's output lanes, Keccak-f[1600]
of its input lanes, which no opening reads; their claims are the Keccak reduction's); the columns
whose first two cells the public statement fixes (§8.2); and, where the arithmetization has one,
the region of the stack the Keccak reduction owns, with the predicate it establishes of it (for
leanISA, that every step's state after twelve rounds, committed in `q_keccak`, is the first
twelve rounds of its input state; the toy has none). Nothing here knows leanISA: leanISA is one
instance, built by the adaptor.

Four kinds of quantity are read off an instance by the protocol's schedule. The *sumcheck
tables* are those with a constraint, a flush or a count column; the others are column groups
the table sumcheck never visits. `τmax` is the largest log-height among them, `B` the number of
their constraints, `μBus` the log-height of the bus's leaf stacks, and the claim counts
(`busClaims`, `tableClaims`, `pubClaims`) are how many claims the phases pool.

Each table also has a row count `rows j ≤ 2 ^ τ j`, the announced one: its rows `x < rows j`
are the *executed* rows, the others *padding* rows, which an honest prover fills with the
public row `padRow j` (§8.3). `M3Holds I input q` is the relation: constraints vanish on every
row, the tuples the executed rows and the boundary push and pull are one multiset (a
permutation, counted in the integers: in characteristic two a tuple pushed twice and never
pulled would sum to zero), executed count cells are nonzero, the public lines hold, the Keccak
predicate holds of its region. A padding row is free (Proposition `prop:pad`); completeness
starts from `M3Honest`, which also asks the padding rows to be `padRow` (`PaddingHonest`). It is decidable, and every value is read from `q` through
`I.layout`, so knowledge of `q` is exactly as strong as the layout is. Polynomials are CompPoly's
computable `CMvPolynomial` and degrees its `totalDegree`; `fromCMvPolynomial` bridges to
Mathlib's, whose degree lemmas prove a concrete instance's bound. The announced sizes are not a
clause: the compiled verifier rejects inadmissible sizes before the protocol starts, so the
protocol is a family over admissible instances.

Written from the specification; nothing here transcribes Rust.
-/

namespace Snark

open LeanVM.Parameters LeanVM.Semantics CompPoly CPoly CMlPolynomialEval Iop

@[expose] public section

/-! ## The Keccak region -/

/-- Where the Keccak reduction's committed column sits: a column of height `2 ^ (h + 6)`, `64`
slots of `2^h` words, slot `l < 25` lane `l` of each step's input state and slot `25 + l` lane `l`
of its state after twelve rounds (`QKECCAK`, `crates/verifier/src/layout.rs`). -/
structure KeccakRegion (S : Shape) where
  /-- The column. -/
  col : S.ColumnId
  /-- The log-count of steps. -/
  logSteps : ℕ
  /-- The column holds `64` slots of `2 ^ logSteps` words. -/
  height : S.τ col.1 = logSteps + 6

/-- Word `x` of slot `slot` of the region's column: cell `x + 2^logSteps · slot`. -/
def KeccakRegion.word {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6)) (slot : ℕ)
    (x : Fin (2 ^ r.logSteps)) : K :=
  c.values.toArray.getD (x.val + 2 ^ r.logSteps * slot) 0

/-- The state a slot range of the region holds at step `x`: lane `l` is slot `base + l`. -/
def KeccakRegion.state {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6))
    (base : ℕ) (x : Fin (2 ^ r.logSteps)) : KeccakState :=
  laneState fun l ↦ r.word c (base + l) x

/-- What the Keccak reduction establishes of the region: at every step, the state committed
after twelve rounds is the first segment of Keccak-f[1600] of the input state. -/
def KeccakRegion.Holds {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6)) : Prop :=
  ∀ x, r.state c 25 x = keccakSegment 0 (r.state c 0 x)

instance {S : Shape} (r : KeccakRegion S) (c : Column (r.logSteps + 6)) : Decidable (r.Holds c) :=
  inferInstanceAs (Decidable (∀ y, r.state c 25 y = keccakSegment 0 (r.state c 0 y)))

/-! ## The instance -/

/-- **A stacked instance**: an arithmetization over a tuple of columns (`M3.Generic.Instance`) with
its columns laid out in one committed stack, some derived from it, and the region the Keccak
reduction owns. -/
structure M3Instance extends M3.Generic.Instance where
  /-- Log-height of the committed stack. -/
  μ : ℕ
  /-- The stack layout. -/
  layout : Layout μ toShape.ColumnId (fun c ↦ τ c.1)
  /-- The columns derived from the stack rather than read off it, with how: for leanISA, the
  `KECCAK` table's output lanes. A derived column's claims are never opened against the stack. -/
  derived : (c : toShape.ColumnId) → Option (Column μ → Column (τ c.1))
  /-- The region the Keccak reduction owns, if the arithmetization has one. -/
  keccak : Option (KeccakRegion toShape)

namespace M3Instance

open M3.Generic

variable (I : M3Instance)

/-- One column of the stack: derived from it, or read off it through the layout. -/
def column (q : Column I.μ) (c : I.ColumnId) : Column (I.κ c) :=
  (I.derived c).elim (I.layout.read q c) fun f ↦ f q

/-- Row `x` of table `j`, read off the stack. -/
abbrev row (q : Column I.μ) (j : Fin I.ntab) (x : Fin (2 ^ I.τ j)) : Fin (I.width j) → K :=
  Instance.row (I.column q) j x

/-- The value of a boundary coordinate at row `x` of its block, read off the stack. -/
abbrev coordCell (q : Column I.μ) {κ : ℕ} (co : Coord I.toShape κ) (x : Fin (2 ^ κ)) : K :=
  Instance.coordCell (I.column q) co x

/-- The tuples of one side flushed by the tables, read off the stack. -/
abbrev flushTuples (q : Column I.μ) (s : Side) : List (Vector K I.w) :=
  Instance.flushTuples (I.column q) s

/-- The tuples of one side on the boundary blocks, read off the stack. -/
abbrev boundaryTuples (q : Column I.μ) (s : Side) : List (Vector K I.w) :=
  Instance.boundaryTuples (I.column q) s

/-- Every tuple of one side of the bus, read off the stack. -/
abbrev tuples (q : Column I.μ) (s : Side) : List (Vector K I.w) := Instance.tuples (I.column q) s

/-- A side's tuples: the tables' flushes, then the boundary blocks. -/
theorem tuples_eq (q : Column I.μ) (s : Side) :
    I.tuples q s = I.flushTuples q s ++ I.boundaryTuples q s := rfl

/-- The Keccak region, read off the stack at its height. -/
def keccakColumn (r : KeccakRegion I.toShape) (q : Column I.μ) : Column (r.logSteps + 6) :=
  ⟨Vector.cast (congrArg (2 ^ ·) r.height) (I.column q r.col).values⟩

/-! ## The relation, clause by clause, of the stack -/

/-- Every constraint vanishes on every row of its table (the zerocheck, §5.5). -/
abbrev ConstraintsVanish (q : Column I.μ) : Prop := Instance.ConstraintsVanish (I.column q)

/-- The pushed tuples are one multiset with the pulled tuples (the bus, §5.2), counted in `ℕ`. -/
abbrev Balanced (q : Column I.μ) : Prop := Instance.Balanced (I.column q)

/-- Every executed cell of every count column is nonzero (the count product `R_c ≠ 0`, §6.2). -/
abbrev CountsNonzero (q : Column I.μ) : Prop := Instance.CountsNonzero (I.column q)

/-- Every padding row holds its table's public padding row: what an honest prover commits
(§8.3), and what completeness, not soundness, needs. -/
abbrev PaddingHonest (q : Column I.μ) : Prop := Instance.PaddingHonest (I.column q)

/-- Cells 0 and 1 of every column the statement fixes hold their values (§8.2). -/
abbrev PublicLinesHold (input : I.Stmt) (q : Column I.μ) : Prop :=
  Instance.PublicLinesHold (I.column q) input

/-- The Keccak predicate holds of the Keccak region, if there is one: what the Keccak reduction
establishes of the committed column (for leanISA, every step's state after twelve rounds is the
first segment of its input state's permutation; that the `KECCAK` rows permute is then the
derived output lanes'). -/
def aux (q : Column I.μ) : Prop := ∀ r ∈ I.keccak, r.Holds (I.keccakColumn r q)

instance instDecidableAux (q : Column I.μ) : Decidable (I.aux q) :=
  inferInstanceAs (Decidable (∀ r ∈ I.keccak, r.Holds (I.keccakColumn r q)))

end M3Instance

/-- The relation the oracle protocol proves knowledge of: what the verifier establishes about
the committed stack `q`. -/
def M3Holds (I : M3Instance) (input : I.Stmt) (q : Column I.μ) : Prop :=
  I.ConstraintsVanish q ∧ I.Balanced q ∧ I.CountsNonzero q ∧ I.PublicLinesHold input q ∧ I.aux q

-- The relation is decidable: every clause is a finite check over computable data.
instance (I : M3Instance) (input : I.Stmt) (q : Column I.μ) : Decidable (M3Holds I input q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The relation completeness starts from: `M3Holds`, and every padding row holds its public row.
Knowledge soundness extracts `M3Holds` only, since a padding row is free (Proposition
`prop:pad`). -/
def M3Honest (I : M3Instance) (input : I.Stmt) (q : Column I.μ) : Prop :=
  M3Holds I input q ∧ I.PaddingHonest q

/-- The one oracle of the protocol from the commit phase on: the stack. -/
abbrev TheOracle (I : M3Instance) : Fin 1 → Type := OneOracle (Column I.μ)

/-- `M3Holds` as ArkLib states relations: the statement is the public input with no oracle, the
witness is the stack. -/
def M3Rel (I : M3Instance) : Set ((I.Stmt × (∀ i, NoOracle i)) × Column I.μ) :=
  {p | M3Holds I p.1.1 p.2}

/-- `M3Honest` as ArkLib states relations: the relation completeness starts from. -/
def M3HonestRel (I : M3Instance) : Set ((I.Stmt × (∀ i, NoOracle i)) × Column I.μ) :=
  {p | M3Honest I p.1.1 p.2}

end
end Snark

namespace Snark.M3.Generic

open LeanVM.Parameters CompPoly CPoly CMlPolynomialEval Iop

@[expose] public section

/-- **The stacked relation is the tuple relation at the stack's columns**, with the Keccak
region's predicate. -/
theorem m3Holds_iff (I : M3Instance) (input : I.Stmt) (q : Column I.μ) :
    Snark.M3Holds I input q ↔ M3Holds I.toInstance input (I.column q) ∧ I.aux q := by
  unfold Snark.M3Holds M3Holds
  simp only [and_assoc]

/-- The honest relations agree likewise. -/
theorem m3Honest_iff (I : M3Instance) (input : I.Stmt) (q : Column I.μ) :
    Snark.M3Honest I input q ↔ (M3Honest I.toInstance input (I.column q) ∧ I.aux q) := by
  unfold Snark.M3Honest M3Honest
  rw [m3Holds_iff]
  constructor
  · rintro ⟨⟨h, ha⟩, hp⟩
    exact ⟨⟨h, hp⟩, ha⟩
  · rintro ⟨⟨h, hp⟩, ha⟩
    exact ⟨⟨h, ha⟩, hp⟩

end
end Snark.M3.Generic
