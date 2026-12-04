/-
  Zkvm.Wire.Encoding

  The proof's wire encoding, transcribed from leanVM's `crates/verifier/src/wire.rs`: the encoding
  `Proof.toBytes` (`Proof::to_bytes`, `write_phase`), which the decoding `Proof.fromBytes`
  (`Zkvm/Statement/Wire.lean`) inverts.
-/

module

public import Common.Statement.Field
public import Common.Statement.Keccak
public import Iop.Statement.Verifier.Program
public import Zkvm.Statement.Wire

/-!
# The proof's wire encoding

The end statements (`Statement/`) are about the structured `Proof`; the wire encoding is a
compression layer on it. Its decoding, `Proof.fromBytes`, is the statement's (`Zkvm/Statement/Wire.lean`), what the deployed verifier reads (`executable/Executable/Statement/ExecutableVerifier.lean`); its encoding is here, and their properties are proved in the other `LeanVM.Wire` modules: the round trip (`LeanVM.Wire.roundTrip`), the one encoding (`LeanVM.Wire.oneEncoding`), and that the honest prover's proofs are within the round trip's hypotheses (`LeanVM.Wire.proveWithHash_wireDecodable`, `executable/Executable/Wire/HonestProver.lean`). That this transcription is the Rust's is test evidence: the wire differential (`scripts/wire-diff.py`).
The pruning idea, and its formalization on leanerVM's main branch, are scaraven's
(https://github.com/scaraven).
-/

open Iop Iop.Proof

@[expose] public section

namespace LeanVM.Prover

open Common.Parameters Common LeanVM.Protocol LeanVM.Protocol.Compile Common.Transcript

/-! ## The proof's wire encoding (`Proof::to_bytes`, `crates/verifier/src/wire.rs`)

The one encoding of a proof, which `Proof.fromBytes` (`Zkvm/Statement/Wire.lean`) decodes. It hashes
nothing: a phase is pruned into the fewest siblings that authenticate all its paths together, a
sibling left out where another path's node gives it. The Rust asserts that the proof is within the
decoding's bounds and every count fits in 32 bits; here a count is written modulo `2^32`, and the
first path of a phase gives its height and leaf width (none for no path, where the Rust panics).
-/

open Common.KeccakHash in
/-- `write_u32`: the four little-endian bytes of a count, modulo `2^32` (`wire.rs`). -/
def u32Bytes (value : ℕ) : List UInt8 :=
  (List.range 4).map fun k ↦ UInt8.ofNat (value / 256 ^ k)

open Common.KeccakHash in
/-- `write_phase` (`wire.rs`): the queries' count and positions, in sampling order; the
height, the leaf width and the row width, the leaf width less the leading zero words every distinct
leaf has; the leaf at each distinct position, ascending (the first path at it), as its last
row-width words; then, level by level from the leaves, the sibling of each node the distinct paths
climb through (the first path's) whose sibling node is not one of them, left to right. -/
def phaseToBytes (paths : List Opening) : List UInt8 :=
  let height := (paths.head?.map fun path ↦ path.path.length).getD 0
  let leafWords := (paths.head?.map fun path ↦ path.leaf.length).getD 0
  let distinct := dedupByKey Opening.leafIndex
    (paths.mergeSort fun a b ↦ a.leafIndex ≤ b.leafIndex)
  let zeros := ((distinct.map fun path ↦
    (path.leaf.takeWhile fun word ↦ decide (word = 0)).length).min?).getD 0
  u32Bytes paths.length ++ paths.flatMap (fun path ↦ u32Bytes path.leafIndex) ++
    u32Bytes height ++ u32Bytes leafWords ++ u32Bytes (leafWords - zeros) ++
    distinct.flatMap (fun path ↦ (path.leaf.drop zeros).flatMap K.toBytes) ++
    (List.range height).flatMap fun level ↦
      let nodes := dedupByKey Prod.fst (distinct.map fun path ↦
        (path.leafIndex >>> level, path.path.getD level default))
      (nodes.filter fun (node, _) ↦ node ^^^ 1 ∉ nodes.map Prod.fst).flatMap
        fun (_, sibling) ↦ digestBytes sibling

/-- **The proof's one encoding** (`Proof::to_bytes`, `wire.rs`): the stream's length, then
each element as its two words; the number of phases, then each phase pruned (`phaseToBytes`). -/
def _root_.Iop.Proof.toBytes (proof : Proof) : List UInt8 :=
  u32Bytes proof.stream.length ++ proof.stream.flatMap E.toBytes ++
    u32Bytes proof.openings.length ++ proof.openings.flatMap phaseToBytes

end LeanVM.Prover

end
