module

public import ProverAsm.Model.KeccakGkr.Open.Model

/-!
# The Keccak GKR witness from the commitment, and the reduction

A model of `Witness::from_committed` and `Witness::layer` (`crates/prover/keccak_gkr/src/witness.rs`)
and of `Witness::prove` (`lib.rs`), in the conventions of `ProverAsm.Model.KeccakGkr.Open.Model`.

`witness::block` (a block of `512` instances run through the rounds, sliced by bit position) is
B1.6's: here it is its contract, `blockRounds`, the sliced states the rounds apply χ to. An
extent's uninitialized words are zero. `prover::prove_layer` is a parameter.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier
open LeanVM.Semantics LeanVM

@[expose] public section

/-! ## A block's rounds -/

/-- The state round `r` applies χ to, rounds counted from `1`, or the input for `r = 0`: the
linear part of the state after `r - 1` rounds. -/
def stateAt (a : KeccakState) : Nat → KeccakState
  | 0 => a
  | r + 1 => Keccak.linear (roundsOf 0 r a)

/-- A block of `512` states sliced by bit position (`BLOCK_LEN` words): bit `i` of word `8j + w` is
bit `j` of instance `64w + i`. -/
def slicedBlock (states : Nat → KeccakState) : Array UInt64 :=
  Array.ofFn (n := 12800) fun k ↦
    UInt64.ofNat (packBits (fun i ↦ bitOf (states (64 * (k.val % 8) + i)) (k.val / 8)) 64)

/-- **`witness::block`'s contract** (B1.6), with a slot: round `r ≤ 24` of the block of `inputs`,
padded with all-zero inputs, sliced. -/
def blockRounds (inputs : Array KeccakState) (r : Nat) : Array UInt64 :=
  slicedBlock fun i ↦ stateAt (inputs.getD i zeroState) r

/-! ## Extents -/

/-- `Extent`: blocks `first .. first + blocks`, round after round, `BLOCK_LEN` words a block. -/
structure Extent where
  first : Nat
  blocks : Nat
  words : Array UInt64

/-- `Extent::new`, its words zero. -/
def Extent.new (first blocks : Nat) : Extent := ⟨first, blocks, Array.replicate (blocks * 25 * 12800) 0⟩

/-- `block` writing its `25` rounds `rounds` into the slot of block `g` (`Extent::slot`): round `r`
at word `(r·blocks + g - first)·BLOCK_LEN`. -/
def Extent.writeBlock (e : Extent) (g : Nat) (rounds : Nat → Array UInt64) : Extent :=
  ⟨e.first, e.blocks, (List.range 25).foldl (fun ws r ↦ (List.range 12800).foldl (fun ws k ↦
    ws.setIfInBounds ((r * e.blocks + g - e.first) * 12800 + k) ((rounds r).getD k 0)) ws) e.words⟩

/-- `Extent::round`: word `k` of block `g` of round `r`. -/
def Extent.round (e : Extent) (r g k : Nat) : UInt64 :=
  e.words.getD ((r * e.blocks + g - e.first) * 12800 + k) 0

/-! ## The witness -/

/-- `Witness` with one extent: blocks below `written` in `extent`, the others the padding block. -/
structure Witness where
  shape : Shape
  extent : Extent
  written : Nat
  padding : Option Extent

/-- `from_committed`'s inputs of block `g`: slot `l` holds lane `l` of every input, a word per
instance. -/
def gatherInputs (committed : Array K) (n g : Nat) : Array KeccakState :=
  (List.range 25).foldl (fun inputs lane ↦ (List.range 512).foldl (fun inputs i ↦
    inputs.modify i fun s ↦ s.setIfInBounds lane (committed.getD (lane * n + g * 512 + i) 0).lane)
    inputs) (Array.replicate 512 zeroState)

/-- `padding`: the one-block extent of the padding block, if blocks follow the first `written`. -/
def paddingExtent (sh : Shape) (written : Nat) : Option Extent :=
  if written < sh.nBlocks then some ((Extent.new written 1).writeBlock written (blockRounds #[]))
  else none

/-- **`Witness::from_committed`**: the first `written` blocks rerun from their committed inputs,
each into its slot of one extent, the rest the padding block. -/
def Witness.fromCommitted (sh : Shape) (instances : Nat) (committed : Array K) : Witness :=
  let written := (instances + 511) / 512
  let extent := (List.range written).foldl (fun e g ↦
    e.writeBlock g (blockRounds (gatherInputs committed sh.n g))) (Extent.new 0 written)
  ⟨sh, extent, written, paddingExtent sh written⟩

/-- **`Witness::layer`**: word `k` of block `g` of the state round `r` applies χ to. -/
def Witness.layer (w : Witness) (r g k : Nat) : UInt64 :=
  if w.written ≤ g then
    match w.padding with
    | some p => p.round r p.first k
    | none => 0
  else w.extent.round r g k

/-! ## The reduction -/

/-- `OutputClaim`: the claim on the permutation's output at `instance` (bit weights `weights`,
value `value`) and the caller's weights on the committed block (`64·slot + z`). -/
structure OutputClaim where
  «instance» : List E
  weights : List E
  value : E
  blockWeights : Array E

/-- `protocol::first_claim`, valued at zero. -/
def firstClaim (rLow point weights : List E) : KeccakClaim := ⟨0, (eqTable rLow).toList, point, weights⟩

/-- `prove`'s loop over the layers `steps`. -/
def layersM (proveLayer : Nat → KeccakClaim → Script KeccakClaim) :
    List Nat → KeccakClaim → Script KeccakClaim
  | [], claim => .ret claim
  | step :: steps, claim => (proveLayer step claim).bind fun c ↦ layersM proveLayer steps c

/-- **`Witness::prove`**: the segment, the first claim and the committed outputs' part of its value,
sent; `depth` layers (`proveLayer`, `prover::prove_layer`); the opening. -/
def Witness.prove (w : Witness) (proveLayer : Witness → Nat → KeccakClaim → Script KeccakClaim)
    (committed : Array K) (output : OutputClaim) : Script Opening :=
  let sh := w.shape
  let inst := output.instance
  (Ps.sampleVec sh.segLog).bind fun segment ↦
  let first := firstClaim (inst.take 4) (inst.drop 4 ++ segment) output.weights
  let eq := eqTable inst
  let atInstance := AtInstance.new sh committed first output.blockWeights
  let committedValue := atInstance.value eq
  (Ps.addScalar committedValue).bind fun _ ↦
  let first := { first with
    value := committedValue + (eqTable segment).getD (sh.segments - 1) 0 * output.value }
  (layersM (proveLayer w) (List.range sh.depth) first).bind fun claim ↦
  «open» sh committed claim eq atInstance

end

end ProverAsm.Model.KeccakGkr
