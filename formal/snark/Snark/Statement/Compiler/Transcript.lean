/-
  Snark.Statement.Compiler.Transcript

  What a straight-line extractor reads off an adversary's transcript: its permutation queries, the
  Keccak-256 evaluations their forward chains hold, the answers of its first forward queries, the
  word a Merkle root commits to inverted through those evaluations, and the replay of a verifier
  program on the forward answers.
-/

module

public import Common.Statement.RandomPermutation
public import Common.Statement.Verifier.Transcript

/-!
# Reading a transcript

A straight-line extractor reads the statement, the proof and the adversary's transcript, nothing
else (`Compiler/Snark.lean`). These are the transcript's readings it is built from; every one is
computable and deterministic.

* `permutationQueries`: the transcript's queries to `π` and `π⁻¹` with their answers, its coins
  left out.
* `keccakEvaluationsOfTranscript`, `lookupEvaluation`: the byte strings whose whole padded sponge
  path the transcript holds as a chain of forward queries from the zero state, and their
  Keccak-256 digests.
* `Rpm.firstForward`: the answer of the transcript's first forward query at a state.
* `Extraction.committedWordC`: the word under a Merkle root, the tree inverted top down through
  answered hashes (`committedLeaves`): a node's children are the halves of its unique answered
  64-byte preimage, a leaf the words of its unique answered preimage; zeros elsewhere.
* `replayU`: the verifier program's compiled run with the permutation answered by a partial
  function, commitments absorbed as their roots and openings returned unverified; it needs no
  hash.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open Common (OracleQueryLog PermutationQuery PermutationEdges)

/-! ## The permutation queries -/

/-- The permutation queries of a transcript and their answers, oldest first: its coins left out. -/
def permutationQueries (transcript : OracleQueryLog) : List
    (PermutationQuery KeccakState × KeccakState) :=
  transcript.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr q, y⟩ => some (q, y)

/-! ## The Keccak-256 evaluations -/

/-- The bytes Keccak-256 absorbs for the message `m`: its whole blocks of `136` bytes, then the
padded last block (`padBlock`, as `keccak256With` absorbs them). -/
def keccakPadded (m : Bytes) : Bytes :=
  m.take (rate * (m.length / rate)) ++ padBlock (m.drop (rate * (m.length / rate)))

/-- The message whose padding is `bs`, if any: the prefix of `bs` short of `1` to `136` bytes
that pads to `bs` (there is at most one). -/
def keccakUnpadded (bs : Bytes) : Option Bytes :=
  ((List.range rate).map fun k ↦ bs.take (bs.length - 1 - k)).find? (keccakPadded · = bs)

/-- The extractor's bookkeeping of a transcript: the edges `(x, π x)` fixed so far, newest first,
and the states that a chain of forward queries reaches from the zero state, each with the bytes
its path absorbed, newest first. -/
structure TranscriptReplay where
  /-- The edges `(x, π x)` fixed so far, newest first. -/
  edges : PermutationEdges KeccakState
  /-- The states reached from the zero state, with the bytes their paths absorbed. -/
  spongePaths : List (KeccakState × Bytes)

/-- One query and its answer. A forward query `π x` that fixes a new edge extends the chain of a
state `s` with the capacity of `x` (lanes `17 … 24`), if there is one, by the block that takes
`s` to `x`: the bytes of their rates' XOR, lanes `0 … 16`. An inverse query extends no chain. -/
def TranscriptReplay.step (σ : TranscriptReplay) :
    PermutationQuery KeccakState × KeccakState → TranscriptReplay
  | (.forward x, y) =>
    match Common.forwardLookup σ.edges x with
    | some _ => σ
    | none =>
      match σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
      | some (s, bs) =>
        ⟨(x, y) :: σ.edges, (y, bs ++ (List.range 17).flatMap fun i ↦
          wordBytes (Keccak.lane s i ^^^ Keccak.lane x i)) :: σ.spongePaths⟩
      | none => ⟨(x, y) :: σ.edges, σ.spongePaths⟩
  | (.inverse y, x) =>
    match Common.inverseLookup σ.edges y with
    | some _ => σ
    | none => ⟨(x, y) :: σ.edges, σ.spongePaths⟩

/-- **The Keccak-256 evaluations a transcript holds**: the byte strings whose whole padded sponge
path the transcript (oldest first) holds as a chain of forward queries from the zero state, each
query absorbing the next block into the answer of the one before and each the query that first
fixed its edge (an edge first fixed by an inverse query extends no path), with the first four lanes
of the path's last answer. -/
def keccakEvaluationsOfTranscript (T : List (PermutationQuery KeccakState × KeccakState)) :
    List (Bytes × Digest256) :=
  (T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩).spongePaths.filterMap fun p ↦
    (keccakUnpadded p.2).map fun m ↦ (m, #v[p.1[0], p.1[1], p.1[2], p.1[3]])

/-- The Keccak-256 evaluation of `x` among the paths `P`, if `P` holds one. -/
def lookupEvaluation (P : List (Bytes × Digest256)) (x : Bytes) : Option Digest256 :=
  (P.find? (·.1 = x)).map (·.2)

end LeanVM

namespace LeanVM.Rpm

open LeanVM.Semantics

/-- **The answer of the first forward query of a transcript at `x`.** -/
def firstForward (T : List (Common.PermutationQuery KeccakState × KeccakState)) (x : KeccakState) :
    Option KeccakState :=
  (T.find? fun e ↦ decide (e.1 = .forward x)).map (·.2)

end LeanVM.Rpm

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-! ## The committed word -/

/-- The little-endian 64-bit word of the first eight bytes (the inverse of `wordBytes`). -/
def bytesWord (b : Bytes) : UInt64 :=
  UInt64.ofNat ((b.take 8).foldr (fun x acc ↦ x.toNat + 256 * acc) 0)

/-- The first `L` little-endian 64-bit words of a byte string. -/
def bytesLanes : ℕ → Bytes → List UInt64
  | 0, _ => []
  | L + 1, b => bytesWord b :: bytesLanes L (b.drop 8)

/-- The digest of the first 32 bytes (the inverse of `digestBytes`). -/
def bytesDigest (b : Bytes) : Digest256 := Vector.ofFn fun i : Fin 4 ↦ (bytesLanes 4 b).getD i.val 0

/-- The `w` words of `K` of the first `8w` bytes (the inverse of `flatMap kBytes`). -/
def bytesWords (w : ℕ) (b : Bytes) : List K := (bytesLanes w b).map K.ofLane

/-- The two children of a node, from the 64 bytes it hashes. -/
def splitNode (b : Bytes) : Digest256 × Digest256 := (bytesDigest b, bytesDigest (b.drop 32))

/-- The answered pairs `(x, answers x)` of the keys, one call of `answers` per key. -/
def answerPairs (answers : Bytes → Option Digest256) (keys : List Bytes) : List (Bytes × Digest256) :=
  keys.filterMap fun x ↦ (answers x).map (x, ·)

/-- The byte string of length `len` answered by `d`, if exactly one is; `none` otherwise. -/
def preimage (pairs : List (Bytes × Digest256)) (d : Digest256) (len : ℕ) : Option Bytes :=
  let hit : Bytes × Digest256 → Bool := fun p ↦
    decide (p.2.toList = d.toList) && decide (p.1.length = len)
  match pairs.find? hit with
  | none => none
  | some p => if pairs.all (fun p' ↦ !hit p' || decide (p'.1 = p.1)) then some p.1 else none

/-- The leaf under a digest: the `w` words of its preimage of `8w` bytes, zeros if there is none. -/
def leafOf (pairs : List (Bytes × Digest256)) (w : ℕ) (d : Digest256) : List K :=
  match preimage pairs d (8 * w) with
  | some x => bytesWords w x
  | none => List.replicate w 0

/-- The `2^h` leaves under the digest `d` at height `h`, left to right: a node's children are the
halves of its 64-byte preimage; zero leaves under a node without one. -/
def subtreeLeaves (pairs : List (Bytes × Digest256)) (w : ℕ) : ℕ → Digest256 → Array (List K)
  | 0, d => #[leafOf pairs w d]
  | h + 1, d =>
    match preimage pairs d 64 with
    | some x => subtreeLeaves pairs w h (splitNode x).1 ++ subtreeLeaves pairs w h (splitNode x).2
    | none => Array.replicate (2 ^ (h + 1)) (List.replicate w 0)

/-- **The committed leaves**: the `2^height` leaves of `width` words under `root`, read off the
answers to the keys. -/
def committedLeaves (answers : Bytes → Option Digest256) (keys : List Bytes) (root : Digest256)
    (height width : ℕ) : Array (List K) :=
  subtreeLeaves (answerPairs answers keys) width height root

/-- Position `v` of the committed word: leaf `v mod 2^height` (`width` zeros if absent). -/
def leafAt (leaves : Array (List K)) (height width v : ℕ) : List K :=
  leaves.getD (v % 2 ^ height) (List.replicate width 0)

/-- **The committed word, computed**, as a function of the position: leaf `v mod 2^height` of
`committedLeaves`. (Compiled, it would rebuild the leaves at every position; the extractor binds
`committedLeaves` once and reads it with `leafAt`, which is this by `rfl`.) -/
def committedWordC (answers : Bytes → Option Digest256) (keys : List Bytes) (root : Digest256)
    (height width : ℕ) : ℕ → List K :=
  leafAt (committedLeaves answers keys root height width) height width

end LeanVM.Extraction

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-! ## The replay -/

/-- **The replay**: the compiled run of a program with the permutation answered by `F`, a missing
answer stopping it, commitments absorbed as their roots, openings returned as the proof's leaves
unverified; no hash. -/
def replayU (F : KeccakState → Option KeccakState) {α : Type} :
    VerifierProgram α → VerifierProgramState → Option (α × VerifierProgramState)
  | .ret a, s => some (a, s)
  | .fail, _ => none
  | .read k, s => match s.stream, s.sponge.ground with
    | x :: xs, none => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      replayU F (k x) { s with sponge := sp, stream := xs }
    | _, _ => none
  | .sample k, s => (squeeze (m := Option) F s.sponge).bind fun r ↦
      replayU F (k r.1) { s with sponge := r.2 }
  | .grind bits k, s => match s.stream, s.sponge.ground with
    | n :: xs, none => (absorbNonce (m := Option) F s.sponge n).bind fun r ↦
      if powOk bits r.1 then replayU F k { s with sponge := r.2, stream := xs } else none
    | _, _ => none
  | .commit height width k, s => match s.stream, s.sponge.ground with
    | x0 :: x1 :: xs, none => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
      (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
      let root := digestFromHalves (x0, x1)
      replayU F k { s with sponge := sp1, stream := xs, roots := s.roots ++ [(root, height, width)] }
    | _, _ => none
  | .query i _ k, s => match s.roots[i]?, s.openings with
    | some _, phase :: rest => replayU F (k (phase.map (·.leaf))) { s with openings := rest }
    | _, _ => none

end LeanVM.Protocol.Compile

end
