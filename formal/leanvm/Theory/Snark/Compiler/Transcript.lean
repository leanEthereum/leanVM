/-
  Theory.Snark.Compiler.Transcript

  What a straight-line extractor reads off an adversary's transcript: its permutation queries, the
  Keccak-256 evaluations their forward chains hold, the answers of its first forward queries, the
  word a Merkle root commits to inverted through those evaluations, and the replay of a verifier
  program on the forward answers.
-/

module

public import Common.RandomPermutation
public import Spec.Iop.Verifier.Program

/-!
# Reading a transcript

A straight-line extractor reads the statement, the proof and the adversary's transcript, nothing
else (`Security/Snark.lean`). These are the transcript's readings it is built from; every one is
computable and deterministic.

* `permutationQueriesVcv` (`Theory/Snark/Vcv.lean`): the transcript's queries to `π` and `π⁻¹`
  with their answers, its coins left out.
* `keccakEvaluationsOfTranscript`, `lookupEvaluation`: the byte strings whose whole padded sponge
  path the transcript holds as a chain of forward queries from the zero state, and their
  Keccak-256 digests.
* `RpmVcv.firstForward`: the answer of the transcript's first forward query at a state;
  `RpmVcv.fwdF0`: the answers of the forward queries the simulator answers with `F` (no edge holds
  the input, and it completes no rooted path), which the cut extractor replays on.
* `Extraction.committedWordC`: the word under a Merkle root, the tree inverted top down through
  answered hashes (`committedLeaves`): a node's children are the halves of its unique answered
  64-byte preimage, a leaf the words of its unique answered preimage; zeros elsewhere.
* `replayU`: the verifier program's compiled run with the permutation answered by a partial
  function, commitments absorbed as their roots and openings read off the proof's bytes
  unverified (`skipOpening`: the rows at the distinct positions, then the siblings the pruned
  opening carries, `siblingCount`); it needs no hash.
-/

open Iop Common.Transcript

@[expose] public section

namespace Snark

open Common.Parameters Common
open Common.KeccakHash
open Common (OracleQueryLog PermutationQuery PermutationEdges)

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

end Snark

namespace Snark.RpmVcv

open Common Common.KeccakHash

/-- **The answer of the first forward query of a transcript at `x`.** -/
def firstForward (T : List (Common.PermutationQuery KeccakState × KeccakState)) (x : KeccakState) :
    Option KeccakState :=
  (T.find? fun e ↦ decide (e.1 = .forward x)).map (·.2)


/-! ### The transcript's `F` answers -/

/-- **Whether the simulator answers a forward query at `x` with `F`**, in the replay `σ`: no edge
holds `x`, and the chain with `x`'s capacity, if any, extended by the block to `x`, pads no
message. -/
def answersByF (σ : TranscriptReplay) (x : KeccakState) : Bool :=
  (Common.forwardLookup σ.edges x).isNone &&
    match σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
    | some (s, bs) => (keccakUnpadded (bs ++ (List.range 17).flatMap fun i ↦
        wordBytes (Keccak.lane s i ^^^ Keccak.lane x i))).isNone
    | none => true

/-- One query: the replay's step, and a forward query the simulator answers with `F` booked with
its answer, newest first. -/
def fStep (a : TranscriptReplay × List (KeccakState × KeccakState)) :
    Common.PermutationQuery KeccakState × KeccakState →
      TranscriptReplay × List (KeccakState × KeccakState)
  | (.forward x, y) => (a.1.step (.forward x, y), if answersByF a.1 x then (x, y) :: a.2 else a.2)
  | (.inverse y, x) => (a.1.step (.inverse y, x), a.2)

/-- **The transcript's `F` answers**: at `x`, the answer of the forward query at `x` that the
simulator answers with `F`, if there is one. -/
def fwdF0 (T : List (Common.PermutationQuery KeccakState × KeccakState)) (x : KeccakState) :
    Option KeccakState :=
  ((T.foldl fStep (⟨[], [(Vector.replicate 25 0, [])]⟩, [])).2.find? (·.1 = x)).map (·.2)

end Snark.RpmVcv

namespace Snark.Extraction

open Common.Parameters Common
open Common.KeccakHash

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

end Snark.Extraction

namespace Snark

open Common.Parameters Common Common.KeccakHash

/-! ## An opening skipped

A replay that checks nothing still has to pass over a pruned opening's bytes, read from the back of
the proof (`openWith`), and how many there are depends on the positions: the rows at the distinct
ones, then at each level one sibling per node whose sibling is not the next node. None of it needs
a hash. -/

/-- The distinct positions of an opening, ascending. -/
def distinctPositions (positions : List ℕ) : List ℕ := positions.eraseDups.mergeSort (· ≤ ·)

/-- The leaves an opening reads at the positions `qs`, after the leaves `acc`: each
`width - row` zeros then `row` words; and the bytes left. -/
def readLeaves (width row : ℕ) (qs : List ℕ) (acc : List (ℕ × List K)) (bytes : Bytes) :
    Option (List (ℕ × List K) × Bytes) :=
  qs.foldlM (m := Option) (init := (acc, bytes)) fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)

/-- One level of an opening on its nodes' positions, ascending: the siblings read and the parents'
positions (`pairUp`, without the digests). `paired` says the first node is its predecessor's
sibling, which gives no parent. -/
def levelWalk : Bool → List ℕ → ℕ × List ℕ
  | _, [] => (0, [])
  | true, _ :: rest => levelWalk false rest
  | false, i :: rest =>
    let paired := decide (i % 2 = 0 ∧ rest.head? = some (i + 1))
    let r := levelWalk paired rest
    (if paired then r.1 else r.1 + 1, i / 2 :: r.2)

/-- The siblings an opening of `height` levels reads, from the nodes at `positions`. -/
def siblingCount : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | height + 1, positions =>
    let r := levelWalk false positions
    r.1 + siblingCount height r.2

/-- The bytes before the last `n`, if there are `n`. -/
def dropBytesBack (n : ℕ) (bytes : Bytes) : Option Bytes :=
  if n ≤ bytes.length then some (bytes.take (bytes.length - n)) else none

/-- **An opening skipped**: the rows at `positions`, in the queries' order, each `width - row`
zeros then its row, and the bytes left before the opening, its siblings passed over unread. -/
def skipOpening (height width row : ℕ) (positions : List ℕ) (bytes : Bytes) :
    Option (List (List K) × Bytes) :=
  match readLeaves width row (distinctPositions positions) [] bytes with
  | none => none
  | some (leaves, bytes) =>
    (dropBytesBack (32 * siblingCount height (distinctPositions positions)) bytes).map fun rest ↦
      (positions.map fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD [], rest)

/-! ## The replay -/

/-- **The replay**: the compiled run of a program with the permutation answered by `F`, a missing
answer stopping it, commitments absorbed as their roots, openings read off the proof's bytes
unverified (`skipOpening`); no hash, and nothing recorded (`Read`). -/
def replayU (F : KeccakState → Option KeccakState) {α : Type} :
    VerifierProgram α → VerifierProgramState → Option (α × VerifierProgramState)
  | .ret a, s => some (a, s)
  | .fail, _ => none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      replayU F (k x) { s with sponge := sp, proof := rest }
    | _, _ => none
  | .sample k, s => (squeeze (m := Option) F s.sponge).bind fun r ↦
      replayU F (k r.1) { s with sponge := r.2 }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => (absorbNonce (m := Option) F s.sponge n).bind fun r ↦
      if powOk bits r.1 then replayU F k { s with sponge := r.2, proof := rest } else none
    | _, _ => none
  | .commit height width row k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none => match takeScalar rest0 with
      | some (x1, rest) => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
        (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
        replayU F k { s with sponge := sp1, proof := rest,
                             roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)] }
      | none => none
    | _, _ => none
  | .query i ps k, s => match s.roots[i]? with
    | some (_, height, width, row) => match skipOpening height width row ps s.proof with
      | some (rows, rest) => replayU F (k rows) { s with proof := rest }
      | none => none
    | none => none

end Snark

end
