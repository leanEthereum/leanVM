/-
  Snark.M3.Instance

  The abstract instance the proof system is stated over, and the relation it proves knowledge of.
-/

module

import Spec.Common.Fast.Keccak
import Spec.Common.Fast.Field
import Iop.RoundByRound.Prog
import Snark.Sponge.KeccakHash
import Common.FieldBits
public import Snark.Piop.Field
public import Common.KeccakLanes
public import Snark.Bridges.ToArkLib.Oracles
public import Iop.Bridges.ToCompPoly.Multilinear
public import Iop.Stack
public import CompPoly.Multivariate.Basic
public import Snark.M3.Generic.Instance

/-!
# The stacked M3 instance

An `M3Instance` is an arithmetization over a tuple of columns (`M3.Generic.Instance`: tables, constraints, flushes, counts, rows, boundary blocks, public lines) with what the single stack and the Keccak reduction need: the layout of every column inside the one committed stack `q`; the columns that are not committed but derived from the stack (`derived`), which no opening reads, their claims a later reduction's; and, where the arithmetization has one, the region of the stack the Keccak reduction owns, with the predicate it establishes of it (`aux`: that every step's state after twelve rounds is the first twelve rounds of its input state). Nothing here knows a particular arithmetization: each instance is built by its adaptor.

The columns of a stack are read through the layout and the derived columns (`column`), so knowledge of `q` is exactly as strong as the layout is. The relation of a stack is the relation of the instance read off its stack (`Snark.M3Instance.toOracle`, `Snark/M3/KeccakStaged.lean`): the M3 relation of its columns and the Keccak predicate (`M3.Generic.OracleInstance.holds_iff`).

Written from the specification; nothing here transcribes Rust.
-/

namespace Snark

open Common.Parameters Common CompPoly CPoly CMlPolynomialEval Iop

@[expose] public section

/-! ## The Keccak region -/

/-- Where the Keccak reduction's committed column sits: a column of height `2 ^ (h + 6)`, `64`
slots of `2^h` words, slot `l < 25` lane `l` of each step's input state and slot `25 + l` lane `l`
of its state after twelve rounds. -/
structure KeccakRegion (S : Shape) where
  /-- The column. -/
  col : S.ColumnId
  /-- The log-count of steps. -/
  logSteps : ℕ
  /-- The column holds `64` slots of `2 ^ logSteps` words. -/
  height : S.τ col.1 = logSteps + 6
  /-- The number of output words the Keccak reduction checks per step. -/
  nWords : ℕ
  /-- The output words of a state the Keccak reduction checks, its lanes first. -/
  outWords : KeccakState → List UInt64
  /-- The lanes are among the output words. -/
  lanes_le : 25 ≤ nWords
  /-- Output word `w < 25` is lane `w`. -/
  outWords_lane : ∀ (a : KeccakState) {w : ℕ}, w < 25 → (outWords a).getD w 0 = Keccak.lane a w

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
  /-- The columns derived from the stack rather than read off it, with how. A derived column's
  claims are never opened against the stack. -/
  derived : (c : toShape.ColumnId) → Option (Column μ → Column (τ c.1))
  /-- The region the Keccak reduction owns, if the arithmetization has one. -/
  keccak : Option (KeccakRegion toShape)

namespace M3Instance

variable (I : M3Instance)

/-- One column of the stack: derived from it, or read off it through the layout. -/
def column (q : Column I.μ) (c : I.ColumnId) : Column (I.κ c) :=
  (I.derived c).elim (I.layout.read q c) fun f ↦ f q

/-- The Keccak region, read off the stack at its height. -/
def keccakColumn (r : KeccakRegion I.toShape) (q : Column I.μ) : Column (r.logSteps + 6) :=
  ⟨Vector.cast (congrArg (2 ^ ·) r.height) (I.column q r.col).values⟩

/-- The Keccak predicate holds of the Keccak region, if there is one: what the Keccak reduction
establishes of the committed column (every step's state after twelve rounds is the first segment
of its input state's permutation). -/
def aux (q : Column I.μ) : Prop := ∀ r ∈ I.keccak, r.Holds (I.keccakColumn r q)

instance instDecidableAux (q : Column I.μ) : Decidable (I.aux q) :=
  inferInstanceAs (Decidable (∀ r ∈ I.keccak, r.Holds (I.keccakColumn r q)))

end M3Instance

end
end Snark
