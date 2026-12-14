module

public import NativeVm.Model.Field
public import NativeVm.Transcript.Sort
public import Native.Keccak.Words
public import Statement.Verifier.Transcript
public import Statement.LeanVmVerifier

/-!
# The transcript

The compiled reading of the verifier language (`LeanVM.Protocol.Compile.run`,
`Statement/Verifier/Transcript.lean`) as a state threaded through the verifier: the duplex sponge
(`SpongeW`: the 25 lanes, the waiting scalars with their tags, the ground challenge), the proof's
bytes between its two cursors, and the roots read so far (`TState`). A step that rejects is `none`
(`VM`). Each operation models the language's constructor of the same role:

| model | language | spec of the step |
|---|---|---|
| `readScalar` | `read` | `takeScalar`, `absorb` with `dsObserve` |
| `sampleChallenge` | `sample` | `squeeze` |
| `grind` | `grindProofOfWork` | `takeScalar`, `absorbNonce`, `powOk` |
| `readCommitment` | `commit` | `readDigest`, absorb zero-extended halves, register the root |
| `queryOpenings` | `query` | `openWith` |
| `require` | `require` | |

The front cursor takes scalars (`nextScalar`, 24 bytes) and digests (`readDigest`, 32 bytes);
the back cursor takes the openings, the last bytes left (`back`): an opening's rows, then level by
level each sibling no node of the level gives (`climbLevel`, `backDigest`). The rows are read in
place (`RowsW`): the row of the `k`-th distinct position, ascending (`NativeVm.Transcript.sortD`),
is the `k`-th from the end.

Keccak-256 is `keccak256` of the bytes of words in memory (`Native.Keccak.wordsBytes`): a leaf's
words, or two digests' eight words. The sumcheck rounds (`sumcheckRoundPoly`, `sumcheck`) are here
too, as every phase runs them.
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open NativeVm.Transcript (sortD)

/-- `RootW`: a root read, with its tree's shape: `2^height` leaves of `width` words, each
`width - row` zeros then the `row` words the proof carries. -/
structure RootW where
  digest : Digest256
  height : Nat
  width : Nat
  row : Nat
  deriving Inhabited

/-- The duplex sponge (`Sponge`): the Keccak state, the waiting scalars with their tags (at most
`rateScalars`), and the challenge a grind drew. -/
structure SpongeW where
  state : KeccakState
  pending : Array (EW × UInt64)
  ground : Option EW
  deriving Inhabited

/-- The transcript's state (`VerifierProgramState`): the sponge, the proof's bytes between the
cursors, the roots read. -/
structure TState where
  sponge : SpongeW
  proof : List UInt8
  roots : Array RootW
  deriving Inhabited

/-- The verifier's monad: the transcript threaded, `none` on rejection. -/
abbrev VM := StateT TState Option

/-! ## The sponge -/

namespace SpongeW

/-- `duplexInput`: the waiting scalars' lanes (three limbs, then the tag), zeros up to lane `16`,
the capacity kept. -/
def duplexInput (sp : SpongeW) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 16 then
      match sp.pending[i.val / 4]? with
      | some (x, tag) =>
        if i.val % 4 = 0 then x.c0 else if i.val % 4 = 1 then x.c1
        else if i.val % 4 = 2 then x.c2 else tag
      | none => 0
    else sp.state[i]

/-- `duplex`: permute, the queue emptied. -/
def duplex (sp : SpongeW) : SpongeW := ⟨keccakF1600 sp.duplexInput, #[], sp.ground⟩

/-- `absorb`: a full queue is permuted first. -/
def absorb (sp : SpongeW) (x : EW) (tag : UInt64) : SpongeW :=
  let sp := if sp.pending.size = rateScalars then sp.duplex else sp
  { sp with pending := sp.pending.push (x, tag) }

/-- `challengeOf`: reduce the state's first four lanes modulo `y³ + y + 1`. -/
def challengeOf (state : KeccakState) : EW :=
  ⟨state[0] ^^^ state[3], state[1] ^^^ state[3], state[2]⟩

/-- `squeeze`: the ground challenge, or the challenge from a new permutation. -/
def squeeze (sp : SpongeW) : EW × SpongeW :=
  match sp.ground with
  | some c => (c, { sp with ground := none })
  | none =>
    let sp := sp.duplex
    (challengeOf sp.state, sp)

/-- `absorbNonce`: absorb the nonce with `dsPowNonce` and permute; the fourth lane, and the
sponge with the next challenge ground. -/
def absorbNonce (sp : SpongeW) (nonce : EW) : UInt64 × SpongeW :=
  let sp := (sp.absorb nonce dsPowNonce.toUInt64).duplex
  (sp.state[3], { sp with ground := some (challengeOf sp.state) })

end SpongeW

/-! ## Bytes and Merkle nodes -/

/-- `word_at`: the little-endian word of the eight bytes of `bytes` from byte `start`. -/
def wordAt (bytes : List UInt8) (start : Nat) : UInt64 := littleEndianLane (bytes.drop start) 0

/-- The four little-endian words of a digest token. -/
def digestWords (bytes : List UInt8) : Digest256 :=
  #v[wordAt bytes 0, wordAt bytes 8, wordAt bytes 16, wordAt bytes 24]

/-- Observe a digest's low and high halves, in that order, each zero-extended to a scalar. -/
def SpongeW.observeDigest (sp : SpongeW) (d : Digest256) : SpongeW :=
  (sp.absorb ⟨d[0], d[1], 0⟩ dsObserve.toUInt64).absorb ⟨d[2], d[3], 0⟩ dsObserve.toUInt64

/-- Keccak-256 of the bytes of words (`keccak256_words`). -/
def hashWords (ws : Array UInt64) : Digest256 := keccak256 (Native.Keccak.wordsBytes ws.toList)

/-- `hash_pair`: Keccak-256 of two digests' eight words. -/
def hashPair (left right : Digest256) : Digest256 := hashWords (left.toArray ++ right.toArray)

/-- `Node`: a node of a level, its position and its digest. -/
structure NodeW where
  key : UInt64
  digest : Digest256
  deriving Inhabited

/-- The parent of `node`, `sibling` beside it, the position's low bit choosing the side. -/
def NodeW.parent (node : NodeW) (sibling : Digest256) : NodeW :=
  ⟨node.key >>> 1,
    if node.key % 2 = 0 then hashPair node.digest sibling else hashPair sibling node.digest⟩

/-- `Rows`: the rows an opening read, in place in the proof's bytes, the row of the `k`-th
distinct position the `k`-th from the end; the distinct positions, ascending; a row's words, and
the zero words before them in its leaf. -/
structure RowsW where
  bytes : List UInt8
  positions : Array UInt64
  row : Nat
  zeros : Nat
  deriving Inhabited

namespace RowsW

/-- `row_bytes`: the bytes of the `k`-th distinct position's row. -/
def rowBytes (r : RowsW) (k : Nat) : List UInt8 :=
  let stop := r.bytes.length - k * (8 * r.row)
  (r.bytes.take stop).drop (stop - 8 * r.row)

/-- `leaf_word`: word `i` of the `k`-th distinct position's leaf. -/
def leafWord (r : RowsW) (k i : Nat) : UInt64 :=
  if i < r.zeros then 0 else wordAt (r.rowBytes k) (8 * (i - r.zeros))

/-- The `k`-th distinct position's leaf, its `zeros + row` words. -/
def leafAt (r : RowsW) (k : Nat) : Array UInt64 :=
  (Array.range (r.zeros + r.row)).map (r.leafWord k)

/-- `Rows::leaf`: the leaf at `position`, `none` unless it is a queried one. -/
def leaf (r : RowsW) (position : UInt64) : Option (Array UInt64) :=
  (r.positions.findIdx? (· == position)).map r.leafAt

end RowsW

/-! ## The operations -/

/-- Reject. -/
def reject {α : Type} : VM α := fun _ ↦ none

/-- Reject unless `c`. -/
def require (c : Bool) : VM Unit := if c then pure () else reject

/-- Fail on `none` (`liftOption`). -/
def liftOpt {α : Type} : Option α → VM α
  | some a => pure a
  | none => reject

/-- `nextScalar`: the front cursor's next scalar, its three words, unobserved, rejecting where the
cursors meet or while a grind's challenge waits. -/
def nextScalar : VM EW := do
  let s ← get
  if s.sponge.ground.isSome then reject
  else if 24 ≤ s.proof.length then do
    set { s with proof := s.proof.drop 24 }
    pure ⟨wordAt s.proof 0, wordAt s.proof 8, wordAt s.proof 16⟩
  else reject

/-- `back n`: the back cursor's next token, the last `n` bytes left. -/
def back (n : Nat) : VM (List UInt8) := do
  let s ← get
  if n ≤ s.proof.length then do
    set { s with proof := s.proof.take (s.proof.length - n) }
    pure (s.proof.drop (s.proof.length - n))
  else reject

/-- `back_digest`: the back cursor's next sibling, four words. -/
def backDigest : VM Digest256 := do
  pure (digestWords (← back 32))

/-- `read`: the next scalar, absorbed with `dsObserve`. -/
def readScalar : VM EW := do
  let x ← nextScalar
  modify fun s ↦ { s with sponge := s.sponge.absorb x dsObserve.toUInt64 }
  pure x

/-- `readScalars n`. -/
def readScalars (n : Nat) : VM (Array EW) :=
  (List.range n).foldlM (fun acc _ ↦ do pure (acc.push (← readScalar))) #[]

/-- `sample`. -/
def sampleChallenge : VM EW := do
  let s ← get
  let (c, sp) := s.sponge.squeeze
  set { s with sponge := sp }
  pure c

/-- `sampleChallenges n`. -/
def sampleChallenges (n : Nat) : VM (Array EW) :=
  (List.range n).foldlM (fun acc _ ↦ do pure (acc.push (← sampleChallenge))) #[]

/-- `powOk`: the low `bits` bits of the proof of work are zero. -/
def powOkW (bits : Nat) (pow : UInt64) : Bool :=
  if 64 ≤ bits then pow == 0 else pow &&& ((1 <<< bits.toUInt64) - 1) == 0

/-- `grindProofOfWork bits`: nothing at `0` bits; otherwise the nonce read, absorbed with its tag
and permuted, and the fourth lane checked. -/
def grind (bits : Nat) : VM Unit := do
  if bits = 0 then pure ()
  else
    let nonce ← nextScalar
    let s ← get
    let (pow, sp) := s.sponge.absorbNonce nonce
    set { s with sponge := sp }
    require (powOkW bits pow)

/-- Read a digest from the front and observe its halves without registering it as a root. -/
def readDigest : VM Digest256 := do
  let s ← get
  if s.sponge.ground.isSome then reject
  else if 32 ≤ s.proof.length then do
    let d := digestWords s.proof
    set { s with sponge := s.sponge.observeDigest d, proof := s.proof.drop 32 }
    pure d
  else reject

/-- `readCommitment height width row`: a digest and its Merkle tree shape. -/
def readCommitment (height width row : Nat) : VM Unit := do
  let digest ← readDigest
  modify fun s ↦ { s with roots := s.roots.push ⟨digest, height, width, row⟩ }

/-- `climb_level`: each of a level's nodes, ascending, hashed with its sibling, the next node when
that is its position's other child, else the back cursor's next digest; the parents. -/
def climbLevel : List NodeW → VM (List NodeW)
  | [] => pure []
  | [node] => do
    let sibling ← backDigest
    pure [node.parent sibling]
  | node :: other :: rest =>
    if other.key == node.key ^^^ 1 then do
      let up ← climbLevel rest
      pure (node.parent other.digest :: up)
    else do
      let sibling ← backDigest
      let up ← climbLevel (other :: rest)
      pure (node.parent sibling :: up)
termination_by nodes => nodes.length

/-- `height` levels of `climbLevel`. -/
def climbLevels : Nat → List NodeW → VM (List NodeW)
  | 0, nodes => pure nodes
  | height + 1, nodes => do climbLevels height (← climbLevel nodes)

/-- `queryOpenings i queries` (`query_openings`): the opening of root `i` at `queries`, read from
the back: the rows at the distinct positions, ascending, as one token, then level by level each
sibling no node gives; every node reached at the top is the root. The rows. -/
def queryOpenings (i : Nat) (queries : Array UInt64) : VM RowsW := do
  match (← get).roots[i]? with
  | none => reject
  | some root =>
    require (root.row ≤ root.width)
    let positions := (sortD queries.toList).toArray
    let bytes ← back (8 * root.row * positions.size)
    let rows : RowsW := ⟨bytes, positions, root.row, root.width - root.row⟩
    let leaves := positions.toList.zipIdx.map fun (key, k) ↦
      (⟨key, hashWords (rows.leafAt k)⟩ : NodeW)
    let top ← climbLevels root.height leaves
    require (top.all (·.digest == root.digest))
    pure rows

/-! ## Sumcheck rounds (`transcript.rs`) -/

/-- `sumcheckRoundPoly count claim eq`: the round polynomial, the coefficient the claim fixes
derived; constant first. -/
def sumcheckRoundPoly (count : Nat) (claim : EW) : Option EW → VM (Array EW)
  | none => do
    let constant ← readScalar
    let tail ← readScalars (count - 2)
    pure (#[constant, claim + sumE tail] ++ tail)
  | some eqFactor => do
    let tail ← readScalars (count - 1)
    pure (#[claim + eqFactor * sumE tail] ++ tail)

/-- `sumcheck claim count equalities`: a round per entry; the challenges and the final claim. -/
def sumcheck (claim : EW) (count : Nat) (equalities : Array (Option EW)) :
    VM (Array EW × EW) :=
  equalities.foldlM (fun (acc : Array EW × EW) equality ↦ do
    let message ← sumcheckRoundPoly count acc.2 equality
    let challenge ← sampleChallenge
    pure (acc.1.push challenge, polyEval message challenge)) (#[], claim)

/-- `sumcheck` in plain mode, `rounds` rounds. -/
def sumcheckPlain (claim : EW) (count rounds : Nat) : VM (Array EW × EW) :=
  sumcheck claim count (Array.replicate rounds none)

end NativeVm.Model
