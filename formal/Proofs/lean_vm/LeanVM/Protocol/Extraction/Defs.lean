/-
  LeanVM.Protocol.Extraction.Defs

  The extractor's reference definitions, proof side: what the computable extractor of
  `LeanVM/Protocol/Extraction/Extractor.lean` is proved against (the committed word as a classical choice over
  openings, the halting run as a least number of steps) and the per-call forms of its pieces.
-/

module

public import LeanVM.Protocol.Extraction.Extractor
public import LeanVM.Protocol.RunWithHash
public import LeanVM.Protocol.HashKit

/-!
# Reference definitions for the extractor

The knowledge extractor's pieces (`Extraction/Extractor.lean`) are computable. Their proofs
compare them with these definitions, which are not computable or not efficient, and are
not part of the statement:

* `committedWord`: leaf `v` of the word a Merkle root commits to under `answers`, in the tree of
  digests of any width, is the leaf of an opening at position `v` that `Merkle.openOne` accepts, if
  there is one (a classical choice), and zeros otherwise; `committedWordC` is the extractor's
  computed word as a function (`leafAt (committedLeaves …)`), equal to it without collisions
  (`MerkleProofs.committedWordC_eq`);
* `Tree`: the extractor's inversion of the Merkle tree (`committedLeaves`, `splitNode`) at any
  digest width, the extractor's own at four words (`MerkleProofs.committedLeaves_eq`);
* `haltingRun`: the run of a memory image for the least number of steps after which it is in the
  final state (`Nat.find`); `haltingRunC` is the extractor's capped search with fresh indices,
  equal to it when the cap is large enough (`Halting.haltingRunC_eq_haltingRun`);
* `candidateExecution`: a stack's execution with indices built per call.
-/

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir

@[expose] public section

/-! ## The code and the candidates -/

/-- The normalized subspace polynomial `Ŵ_i(a) = W_i(a) / W_i(x_{2^i})`. -/
def normSubspacePoly (i : ℕ) (a : K) : K :=
  subspacePoly i a * (subspacePoly i (K.ofBits (2 ^ i)))⁻¹

/-- The novel basis polynomial `X_j(a) = ∏_{i < 64, bit i of j} Ŵ_i(a)`. -/
def novelBasis (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normSubspacePoly i a else 1

/-! ## The committed word -/

open Classical in
/-- The word a Merkle root of `2^height` leaves of `width` words commits to under `answers`, in
the tree of digests of `dw` words: leaf `v` is the leaf of an opening at position `v` that
`Merkle.openOne` accepts against the root, the hash being `answers` (its climb reaches the root
through answered queries), if there is one (a classical choice), and `width` zeros otherwise. -/
noncomputable def committedWord {dw : ℕ} (answers : Bytes → Option (Digest dw)) (root : Digest dw)
    (height width : ℕ) : ℕ → List K := fun v ↦
  if h : ∃ o : Merkle.Opening dw, Merkle.openOne answers root height width v o = some true then
    h.choose.leaf
  else List.replicate width 0

/-- **The committed word, computed**, as a function of the position: leaf `v mod 2^height` of
`committedLeaves`. (Compiled, it would rebuild the leaves at every position; the extractor binds
`committedLeaves` once and reads it with `leafAt`, which is this by `rfl`.) -/
def committedWordC (answers : Bytes → Option Digest256) (keys : List Bytes) (root : Digest256)
    (height width : ℕ) : ℕ → List K :=
  leafAt (committedLeaves answers keys root height width) height width

open Classical in
/-- The byte strings `answers` answers, when they are finitely many (a classical enumeration);
`[]` otherwise. The keys the random-oracle model's extractor is given (`LeanVM.extractor`). -/
noncomputable def supportKeys {dw : ℕ} (answers : Bytes → Option (Digest dw)) : List Bytes :=
  if h : {x | answers x ≠ none}.Finite then h.toFinset.toList else []

/-! ## The tree at any width, inverted

The extractor's inversion of the Merkle tree (`committedLeaves`, `Extraction/Extractor.lean`) in
the tree of digests of `dw` words: a node's children are the two digests its unique answered
preimage of `16 dw` bytes holds. The answers are on the tree's messages. -/

namespace Tree

variable {dw : ℕ}

/-- The digest of the first `8 dw` bytes (the inverse of `Merkle.digestBytes`). -/
def bytesDigest (b : Bytes) : Digest dw := Vector.ofFn fun i : Fin dw ↦ (bytesLanes dw b).getD i.val 0

/-- The two children of a node, from the `16 dw` bytes it hashes. -/
def splitNode (b : Bytes) : Digest dw × Digest dw := (bytesDigest b, bytesDigest (b.drop (8 * dw)))

/-- The answered pairs `(x, answers x)` of the keys, one call of `answers` per key. -/
def answerPairs (answers : Bytes → Option (Digest dw)) (keys : List Bytes) :
    List (Bytes × Digest dw) :=
  keys.filterMap fun x ↦ (answers x).map (x, ·)

/-- The byte string of length `len` answered by `d`, if exactly one is; `none` otherwise. -/
def preimage (pairs : List (Bytes × Digest dw)) (d : Digest dw) (len : ℕ) : Option Bytes :=
  let hit : Bytes × Digest dw → Bool := fun p ↦
    decide (p.2.toList = d.toList) && decide (p.1.length = len)
  match pairs.find? hit with
  | none => none
  | some p => if pairs.all (fun p' ↦ !hit p' || decide (p'.1 = p.1)) then some p.1 else none

/-- The leaf under a digest: the `w` words of its preimage of `8w` bytes, zeros if there is none. -/
def leafOf (pairs : List (Bytes × Digest dw)) (w : ℕ) (d : Digest dw) : List K :=
  match preimage pairs d (8 * w) with
  | some x => bytesWords w x
  | none => List.replicate w 0

/-- The `2^h` leaves under the digest `d` at height `h`, left to right: a node's children are the
halves of its preimage of `16 dw` bytes; zero leaves under a node without one. -/
def subtreeLeaves (pairs : List (Bytes × Digest dw)) (w : ℕ) : ℕ → Digest dw → Array (List K)
  | 0, d => #[leafOf pairs w d]
  | h + 1, d =>
    match preimage pairs d (16 * dw) with
    | some x => subtreeLeaves pairs w h (splitNode x).1 ++ subtreeLeaves pairs w h (splitNode x).2
    | none => Array.replicate (2 ^ (h + 1)) (List.replicate w 0)

/-- **The committed leaves**: the `2^height` leaves of `width` words under `root`, read off the
answers to the keys. -/
def committedLeaves (answers : Bytes → Option (Digest dw)) (keys : List Bytes) (root : Digest dw)
    (height width : ℕ) : Array (List K) :=
  subtreeLeaves (answerPairs answers keys) width height root

/-- **The committed word, computed**, as a function of the position: leaf `v mod 2^height` of
`committedLeaves`. -/
def committedWordC (answers : Bytes → Option (Digest dw)) (keys : List Bytes) (root : Digest dw)
    (height width : ℕ) : ℕ → List K :=
  leafAt (committedLeaves answers keys root height width) height width

end Tree

/-! ## The halting run -/

open Classical in
/-- The execution of `prog` on a memory image: the image, run from the initial state
`(pcInitial, fpInitial)` for the least number of steps after which it halts in the final state
`(pcFinal, fpFinal)`; `none` if it never does. -/
noncomputable def haltingRun (prog : LeanIsaProgram) {κ : ℕ} (image : MemoryImage κ) : Option (Execution prog) :=
  if h : ∃ n, Semantics.run prog image n Registers.initial = some (Registers.final prog) then
    some ⟨κ, image, Nat.find h⟩
  else none

/-- **The capped halting run**, with the indices built per search. -/
def haltingRunC (prog : LeanIsaProgram) {κ : ℕ} (image : MemoryImage κ) (cap : ℕ) : Option (Execution prog) :=
  haltingRunIn (powIndex κ) (powIndex prog.logSize) prog image cap

/-- **The execution of a candidate**, with the indices built per call. -/
def candidateExecution (prog : LeanIsaProgram) (input : PublicInput) (layout : Layout) {μ : ℕ}
    (q : Vector K (2 ^ μ)) : Option (Execution prog) :=
  candidateExecutionIn (powIndex layout.logMemory) (powIndex prog.logSize) prog input layout q

end
end LeanVM.Extraction
