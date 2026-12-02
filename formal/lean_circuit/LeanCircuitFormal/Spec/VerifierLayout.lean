module

public import LeanCircuitFormal.Spec.VerifierArith

/-!
# Where a circuit's columns and bus blocks sit

* `CircuitLayout.new` (`layout.rs`): the one stacked commitment. The Keccak reduction's states
  `q_keccak` take `2^(slotBits + logSteps)` words, a slot per lane per segment; the Keccak table's
  input lanes are its first slots, and its first `qkeccakSpare` committed columns ride the spare
  slots past the states, as leanVM's `KECCAK` columns do. Every other committed column is a block
  of its own, the blocks stacked largest first (`stackOffsets`).
* `busBlocks`, `busDepth` (`verify.rs`): the bus's blocks in the prover's order, the public tuple
  then every table's pushes on the push tree, every table's pulls on the pull tree.
* `stackedClaims`, `batchGrindingBitsFor` (`verify.rs`, `lib.rs`): the stacked opening's claim
  count and the grind its batching challenge takes.
-/

@[expose] public section

namespace LeanCircuitFormal.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The stack of a circuit. -/
structure CircuitLayout where
  /-- `placements[t][c]`: column `c` of table `t`, `none` for a structure column or an output
  lane. -/
  placements : List (List (Option Placement))
  /-- `q_keccak`'s placement. -/
  keccak : Placement
  /-- The Keccak reduction's steps' log, the Keccak table's log-height. -/
  keccakLogSteps : ℕ
  /-- The stack's log size, at least the commitment's least. -/
  stackLog : ℕ

/-- The committed columns of a circuit, as `(table, column)`, in order. -/
def committedColumns (c : Circuit) : List (ℕ × ℕ) :=
  c.tables.zipIdx.flatMap fun (t, i) ↦
    (t.columns.zipIdx.filter (·.1 = .committed)).map fun (_, j) ↦ (i, j)

/-- **`CircuitLayout::new`**: `q_keccak` first, then every committed column that rides no spare
slot, as blocks stacked by `stackOffsets`; `none` without a Keccak table or past the
commitment's largest stack. -/
def CircuitLayout.new (c : Circuit) : Option CircuitLayout :=
  let k := c.keccakTable
  if k < c.tables.length then
    let logSteps := (c.tables.getD k default).logHeight
    let committed := committedColumns c
    -- The Keccak table's first committed columns ride the spare slots; the others are blocks.
    let spare := ((committed.filter (·.1 = k)).take qkeccakSpare).map (·.2)
    let owners := committed.filter fun (t, j) ↦ !(t = k ∧ spare.contains j)
    let sizes := (logSteps + qkeccakSlotBits) ::
      owners.map fun (t, _) ↦ (c.tables.getD t default).logHeight
    let (offsets, totalLog) := stackOffsets sizes
    let stackLog := max totalLog Whir.minLogStack
    if stackLog ≤ Whir.maxLogStack then
      let q : Placement := ⟨logSteps + qkeccakSlotBits, offsets.getD 0 0⟩
      let slot (s : ℕ) : Placement := ⟨logSteps, q.index + s * 2 ^ logSteps⟩
      let placement (t j : ℕ) (column : Column) : Option Placement :=
        match owners.idxOf? (t, j) with
        | some i => some ⟨(c.tables.getD t default).logHeight, offsets.getD (i + 1) 0⟩
        | none =>
          if t = k then
            match column with
            | .keccakIn l => some (slot l)
            | .committed => (spare.idxOf? j).map fun s ↦ slot (qkeccakSlots + s)
            | _ => none
          else none
      some ⟨c.tables.zipIdx.map (fun (table, t) ↦
          table.columns.zipIdx.map fun (column, j) ↦ placement t j column),
        q, logSteps, stackLog⟩
    else none
  else none

/-- One side of the bus: each block's log-size, and the tables' blocks, each its table and
flush. -/
structure BusSide where
  /-- The blocks' log-sizes, the push side's public-tuple block (of one row) first. -/
  sizes : List ℕ
  /-- The tables' blocks, in order. -/
  blocks : List (ℕ × Flush)

/-- **`bus_blocks`**: the push side, the public tuple then each table's pushes; the pull side,
each table's pulls; each table's block of its height. The count tree has no block. -/
def busBlocks (c : Circuit) : List BusSide :=
  let side (direction : LeanCircuit.Ir.Direction) : List (ℕ × Flush) :=
    c.tables.zipIdx.flatMap fun (t, i) ↦
      (t.flushes.filter (·.direction = direction)).map (i, ·)
  let heights (blocks : List (ℕ × Flush)) : List ℕ :=
    blocks.map fun (t, _) ↦ (c.tables.getD t default).logHeight
  [⟨0 :: heights (side .push), side .push⟩, ⟨heights (side .pull), side .pull⟩]

/-- **`bus_depth`**: the depth of the bus's trees, the deeper of the push and pull stacks. -/
def busDepth (c : Circuit) : ℕ :=
  ((busBlocks c).map fun side ↦ (stackOffsets side.sizes).2).foldl max 0

/-- **`stacked_claims`**: the stacked opening's claims, the ring-switched one, one per placed
column, the Keccak reduction's on the committed outputs (when a permutation has more than one
segment), and the OOD sample. -/
def stackedClaims (layout : CircuitLayout) : ℕ :=
  1 + (layout.placements.flatten.filter Option.isSome).length +
    (if 1 < keccakSegments then 1 else 0) + 1

/-- The most claims one stacked opening takes at any grind (`MAX_BATCHED_CLAIMS`). -/
def maxBatchedClaims : ℕ := 2 ^ 13

/-- The loop of `batchGrindingBitsFor`: a bit more for each doubling of the claims covered,
from `covered`, until they cover `claims`. -/
def batchGrindingBitsAux (claims : ℕ) : (fuel covered bits : ℕ) → ℕ
  | 0, _, bits => bits
  | fuel + 1, covered, bits =>
    if covered < claims then batchGrindingBitsAux claims fuel (2 * covered) (bits + 1) else bits

/-- **`batch_grinding_bits`**: the grind before the batching challenge of an opening of `claims`
claims, `Whir.batchGrindingBits` for up to `maxStackedClaims` and a bit more per doubling past
them. `claims` rounds of fuel suffice, `covered` at least doubling each. -/
def batchGrindingBitsFor (claims : ℕ) : ℕ :=
  batchGrindingBitsAux claims claims maxStackedClaims Whir.batchGrindingBits

end LeanCircuitFormal.Verifier

end
