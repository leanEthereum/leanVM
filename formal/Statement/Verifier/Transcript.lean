module

public import Statement.Field

/-!
# The verifier's transcript

The verifier touches the proof through five operations: reading a scalar, sampling a challenge,
checking a proof of work, reading a root, and opening rows of a commitment. It
computes everything else from their results; `VerifierProgram α` is the free monad over them, run
(`run`, `runProof`) as the deployed non-interactive verifier: the challenges squeezed out of the
duplex sponge below, and the rows authenticated by pruned Merkle openings, which the sponge does
not absorb.

The proof is bytes read at both ends, none left over (`doc/leanvm`, `sec:e2e-proof`): what the
sponge absorbs from the front, the openings from the back. The pruning idea is scaraven's
(https://github.com/scaraven).
-/

@[expose] public section

/-! ## The duplex sponge

The Fiat-Shamir sponge of the leanVM verifier and of LeanDA's membership challenges: a duplex
over a permutation `π` of the Keccak state (deployed: Keccak-f[1600]) in overwrite mode, the rate
lanes `0..16`, the capacity lanes `16..25`, and up to four absorbed scalars waiting, each with a
tag, `1` for a scalar the prover sent (`dsObserve`) and `4` for a proof-of-work nonce
(`dsPowNonce`). A permutation writes waiting scalar `i` over lanes `4i..4i+4` (its three limbs,
then its tag), zeroes the rest of the rate, keeps the capacity, and empties the queue; absorbing a
fifth scalar permutes the four waiting first. A challenge is drawn from the first four lanes of a
permutation of its own (`challengeOf`), except after a grind: a nonce is absorbed and permuted at
once, that permutation's fourth lane is the proof of work and its first four the next challenge,
kept until it is squeezed (`ground`). The initial state is `spongeSeedWith`'s (`Lib.lean`). -/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics

def dsObserve : Nat := 1

def dsPowNonce : Nat := 4

/-- At most this many scalars wait to be absorbed: the rate's `16` lanes, four per scalar. -/
def rateScalars : Nat := 4

/-- The duplex sponge: the Keccak state, the scalars waiting to be absorbed (at most
`rateScalars`), each with its tag, and the challenge a grind drew. -/
structure Sponge where
  /-- The Keccak state the last permutation left. -/
  state : KeccakState
  /-- The scalars waiting to be absorbed, each with its tag, in order. -/
  pending : List (E × Nat)
  /-- The challenge a grind's permutation drew, which the next squeeze returns. -/
  ground : Option E := none

def pendingLanes (pending : List (E × Nat)) : List UInt64 :=
  pending.flatMap fun (x, tag) ↦ [(x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane, tag.toUInt64]

def duplexInput (sponge : Sponge) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 16 then (pendingLanes sponge.pending).getD i 0 else Keccak.lane sponge.state i

/-- The challenge a permutation's output gives: its first two cells as words, `cell₀ + y²·cell₁`,
that is `Σ_(i<4) lane_i·y^i`, whose limbs are `lane₀ + lane₃`, `lane₁ + lane₃` and `lane₂`. -/
def challengeOf (state : KeccakState) : E :=
  let lane := Keccak.lane state
  E.ofLimbs (K.ofLane (lane 0 ^^^ lane 3)) (K.ofLane (lane 1 ^^^ lane 3)) (K.ofLane (lane 2))

def seedInput (iv publicInput : Digest256) : KeccakState :=
  Vector.ofFn fun i ↦
    if h : i.val < 4 then iv[i.val] else if h' : i.val < 8 then publicInput[i.val - 4] else 0

section Duplex

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def duplex (sponge : Sponge) : m Sponge := do
  let state ← π (duplexInput sponge)
  pure ⟨state, [], sponge.ground⟩

/-- Absorb a scalar with a tag: a full queue is permuted first. No ground challenge may wait:
the verifier's runs (`run`, below) reject there. -/
def absorb (sponge : Sponge) (x : E) (tag : Nat) : m Sponge := do
  let sponge ← if sponge.pending.length = rateScalars then duplex π sponge else pure sponge
  pure { sponge with pending := sponge.pending ++ [(x, tag)] }

def squeeze (sponge : Sponge) : m (E × Sponge) := do
  match sponge.ground with
  | some c => pure (c, { sponge with ground := none })
  | none => do
    let sponge ← duplex π sponge
    pure (challengeOf sponge.state, sponge)

/-- Absorb a grinding nonce and permute: the output gives the next challenge, kept for `squeeze`,
and its fourth lane, the proof of work, is returned. -/
def absorbNonce (sponge : Sponge) (nonce : E) : m (UInt64 × Sponge) := do
  let sponge ← absorb π sponge nonce dsPowNonce
  let sponge ← duplex π sponge
  pure (Keccak.lane sponge.state 3, { sponge with ground := some (challengeOf sponge.state) })

end Duplex

end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- The verifier language: a program returns a value of type `α` after reading scalars,
sampling challenges, checking proofs of work, reading commitments and opening rows, or fails. -/
inductive VerifierProgram (α : Type) : Type where
  | ret (a : α)
  | fail
  /-- Read the next prover scalar, absorbed into the sponge. -/
  | read (k : E → VerifierProgram α)
  /-- Sample a challenge, squeezed from the sponge. -/
  | sample (k : E → VerifierProgram α)
  /-- Check a proof of work of `bits` bits, the nonce read, absorbed and permuted. The programs
  build it with `bits ≥ 1` only (`grindProofOfWork`). -/
  | grind (bits : Nat) (k : VerifierProgram α)
  /-- Read a Merkle root, absorbed as its two halves (`digestHalves`), the committed matrix being
  `2^height` leaves of `width` words, each `width - row` zeros then its row of `row` words. -/
  | commit (height width row : Nat) (k : VerifierProgram α)
  /-- Open the `i`-th commitment at `positions` (`openWith`); continue with the leaves. -/
  | query (i : Nat) (positions : List Nat) (k : List (List K) → VerifierProgram α)

namespace VerifierProgram

variable {α β γ : Type}

def bind : VerifierProgram α → (α → VerifierProgram β) → VerifierProgram β
  | ret a, f => f a
  | fail, _ => fail
  | read k, f => read fun x ↦ (k x).bind f
  | sample k, f => sample fun x ↦ (k x).bind f
  | grind b k, f => grind b (k.bind f)
  | commit h w r k, f => commit h w r (k.bind f)
  | query i ps k, f => query i ps fun r ↦ (k r).bind f

instance : Monad VerifierProgram where
  pure := ret
  bind := bind

def readScalar : VerifierProgram E := read ret

def readScalars : Nat → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← readScalar
    let xs ← readScalars n
    return x :: xs

def sampleChallenge : VerifierProgram E := sample ret

def sampleChallenges : Nat → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleChallenge
    let xs ← sampleChallenges n
    return x :: xs

/-- Check a proof of work of `bits` bits. A grind of zero bits is nothing: no nonce, no
permutation, no step of the program. -/
def grindProofOfWork (bits : Nat) : VerifierProgram Unit :=
  if bits = 0 then ret () else grind bits (ret ())

/-- Read a commitment to `2^height` leaves of `width` words, each zeros then a row of `row`. -/
def readCommitment (height width row : Nat) : VerifierProgram Unit :=
  commit height width row (ret ())

def queryOpenings (i : Nat) (positions : List Nat) : VerifierProgram (List (List K)) :=
  query i positions ret

def require (c : Prop) [Decidable c] : VerifierProgram Unit := if c then ret () else fail

end VerifierProgram

abbrev Bytes : Type := List UInt8

/-- A proof: the bytes the verifier reads. -/
abbrev Proof : Type := Bytes

/-! ## Proofs and the run -/

/-- The proof-of-work predicate on the fourth lane of the permutation that absorbed the nonce: its
low `bits` bits are zero, all `64` of them from `64` bits on. -/
def powOk (bits : Nat) (pow : UInt64) : Bool := decide (pow.toNat % 2 ^ bits = 0)

/-- One query's opening as the verifier rebuilds it: the position, the leaf's words and the
siblings from the leaf up. -/
structure Opening where
  leafIndex : Nat
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List Digest256

/-- What a run read of the proof, in order: every scalar, nonces and roots' halves included, and
for each opening, each query's. -/
structure Read where
  scalars : List E := []
  openings : List (List Opening) := []

/-- The compiled verifier's state: the sponge, the bytes not yet read, the roots read so far, each
with its tree's height, leaf width and row width, and what was read. -/
structure VerifierProgramState where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest256 × Nat × Nat × Nat)
  read : Read := {}

/-! ## Reading bytes -/

/-- The first `n` bytes and the rest, if there are `n`. -/
def takeBytes (n : Nat) (bytes : Bytes) : Option (Bytes × Bytes) :=
  if (bytes.take n).length = n then some (bytes.take n, bytes.drop n) else none

/-- A word: eight bytes, little-endian. -/
def takeWord (bytes : Bytes) : Option (K × Bytes) :=
  (takeBytes 8 bytes).map fun (word, rest) ↦ (K.ofLane (littleEndianLane word 0), rest)

/-- A scalar: its three words, `y^0` first. -/
def takeScalar (bytes : Bytes) : Option (E × Bytes) := do
  let (c0, bytes) ← takeWord bytes
  let (c1, bytes) ← takeWord bytes
  let (c2, bytes) ← takeWord bytes
  pure (E.ofLimbs c0 c1 c2, bytes)

/-- A digest: 32 bytes, four little-endian words. -/
def takeDigest (bytes : Bytes) : Option (Digest256 × Bytes) :=
  (takeBytes 32 bytes).map fun (d, rest) ↦
    (#v[littleEndianLane d 0, littleEndianLane d 1, littleEndianLane d 2, littleEndianLane d 3],
      rest)

/-- `n` words. -/
def takeWords : Nat → Bytes → Option (List K × Bytes)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes => do
    let (w, bytes) ← takeWord bytes
    let (ws, bytes) ← takeWords n bytes
    pure (w :: ws, bytes)

/-- The last `n` bytes and the bytes before them, if there are `n`. -/
def takeBytesBack (n : Nat) (bytes : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bytes.length then some (bytes.drop (bytes.length - n), bytes.take (bytes.length - n))
  else none

/-- A row of `n` words from the back: the last `8n` bytes, its words little-endian in order. -/
def takeRowBack (n : Nat) (bytes : Bytes) : Option (List K × Bytes) := do
  let (row, rest) ← takeBytesBack (8 * n) bytes
  let (words, _) ← takeWords n row
  pure (words, rest)

/-- A digest from the back: the last 32 bytes, four little-endian words. -/
def takeDigestBack (bytes : Bytes) : Option (Digest256 × Bytes) :=
  (takeBytesBack 32 bytes).map fun (d, rest) ↦
    (#v[littleEndianLane d 0, littleEndianLane d 1, littleEndianLane d 2, littleEndianLane d 3],
      rest)

/-- Node `i` beside its sibling: the parent's index, the left node and the right one. -/
def beside (i : Nat) (node sibling : Digest256) : Nat × Digest256 × Digest256 :=
  if i % 2 = 0 then (i / 2, node, sibling) else (i / 2, sibling, node)

/-- One level of an opening's nodes, ascending, each beside its sibling: the next node where it is
the sibling, else a digest read from the back. -/
def pairUp : List (Nat × Digest256) → Bytes → Option (List (Nat × Digest256 × Digest256) × Bytes)
  | [], bytes => some ([], bytes)
  | [(i, node)], bytes =>
    (takeDigestBack bytes).map fun (sibling, bytes) ↦ ([beside i node sibling], bytes)
  | (i, node) :: (j, next) :: rest, bytes =>
    if i % 2 = 0 ∧ j = i + 1 then
      (pairUp rest bytes).map fun (pairs, bytes) ↦ ((i / 2, node, next) :: pairs, bytes)
    else do
      let (sibling, bytes) ← takeDigestBack bytes
      let (pairs, bytes) ← pairUp ((j, next) :: rest) bytes
      pure (beside i node sibling :: pairs, bytes)
termination_by nodes => nodes.length

section Run

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

abbrev merkleLeafDigestWith (leaf : List K) : m Digest256 :=
  keccak256With π (leaf.flatMap K.toBytes)

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child. -/
def climb : Digest256 → Nat → List Digest256 → m Digest256
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then keccak256With π (digestBytes node ++ digestBytes s)
      else keccak256With π (digestBytes s ++ digestBytes node)
    climb parent (q / 2) ss

/-- Climb `height` levels from `nodes`, ascending, reading from the back each sibling no node gives:
every level's pairs, leaves first, and the nodes they reach. -/
def climbLevels : Nat → List (Nat × Digest256) → Bytes →
    m (Option (List (List (Nat × Digest256 × Digest256)) × List (Nat × Digest256) × Bytes))
  | 0, nodes, bytes => pure (some ([], nodes, bytes))
  | height + 1, nodes, bytes => match pairUp nodes bytes with
    | none => pure none
    | some (pairs, bytes) => do
      let up ← pairs.mapM fun (i, l, r) ↦ do
        pure (i, ← keccak256With π (digestBytes l ++ digestBytes r))
      match ← climbLevels height up bytes with
      | none => pure none
      | some (levels, top, bytes) => pure (some (pairs :: levels, top, bytes))

/-- The sibling of node `q` among a level's pairs. -/
def siblingIn (pairs : List (Nat × Digest256 × Digest256)) (q : Nat) : Digest256 :=
  match pairs.find? (·.1 = q / 2) with
  | some (_, l, r) => if q % 2 = 0 then r else l
  | none => default

/-- **Open a commitment** at `positions` from the back of the proof's bytes, a token at a time:
the leaves at the distinct positions, ascending, each `width - row` zeros then a row of `row` words
read; then, a level at a time from the leaves up, each node beside its sibling, a digest read where
no other node gives it; reject unless every node reached at the top is `root`, or if the bytes run
out. Each query's opening, in order, and the bytes left before those read. -/
def openWith (root : Digest256) (height width row : Nat) (positions : List Nat) (bytes : Bytes) :
    m (Option (List Opening × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (Nat × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← merkleLeafDigestWith π leaf)
    match ← climbLevels π height nodes bytes with
    | none => pure none
    | some (levels, top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦
          ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
            levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes))
      else pure none

/-- The compiled reading of a program: run it on the state, every challenge squeezed out of the
sponge and every opening authenticated; `none` on rejection, the bytes running out included. What
absorbs (a read, a commitment's root, a proof of work's nonce) rejects while a grind's challenge
waits; a sample returns that challenge. A proof of work reads its nonce, unobserved, absorbs it
with its tag and permutes (`absorbNonce`), and checks the permutation's fourth lane (`powOk`). A
commitment reads its root's 32 bytes and absorbs its two halves (`digestHalves`). Every scalar
read, a root's two halves included, and every opening is recorded (`Read`). -/
def run {α : Type} : VerifierProgram α → VerifierProgramState → m (Option (α ×
    VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb π s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      run (k x) { s with sponge := sponge, proof := rest, read := read }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze π s.sponge
    run (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce π s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then run k { s with sponge := sponge, proof := rest, read := read }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeDigest s.proof, s.sponge.ground with
    | some (root, rest), none => do
      let (x0, x1) := digestHalves root
      let sponge ← absorb π s.sponge x0 dsObserve
      let sponge ← absorb π sponge x1 dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x0, x1] }
      let roots := s.roots ++ [(root, height, width, row)]
      run k { s with sponge := sponge, proof := rest, roots := roots, read := read }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWith π root height width row ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        run (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

/-- Run a program on a proof from a seed state, and accept when it returns with every byte read:
the front and back reads meet. -/
def runProof (program : VerifierProgram Unit) (seed : KeccakState) (proof : Proof) : m Bool := do
  match ← run π program ⟨⟨seed, [], none⟩, proof, [], {}⟩ with
  | some (_, s) => pure s.proof.isEmpty
  | none => pure false

end Run

end LeanVM.Protocol.Compile

end
