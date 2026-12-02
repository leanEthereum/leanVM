module

public import Statement.Field

/-!
# The verifier's transcript

The verifier touches the proof through five operations: reading a scalar, sampling a challenge,
checking a proof of work, reading a root as two scalars, and opening rows of a commitment. It
computes everything else from their results; `VerifierProgram α` is the free monad over them, run
(`run`, `runProof`) as the deployed non-interactive verifier: the challenges squeezed out of the
duplex sponge below, and the rows authenticated by Merkle paths, which come from a separate channel
that the sponge does not absorb.

The proof is `Proof`; its openings are grouped in phases, which its
wire encoding (a compression layer formalized in `lean_vm`) needs.
-/

@[expose] public section

/-! ## The duplex sponge

The Fiat-Shamir sponge of the leanVM verifier and of LeanDA's membership challenges: a duplex
over a permutation `π` of the Keccak state (deployed: Keccak-f[1600]) in overwrite mode, the rate
lanes `0..16`, the capacity lanes `16..25`, and up to four absorbed scalars waiting, each with a
tag, `1` for a scalar the prover sent (`dsObserve`) and `4` for a proof-of-work nonce
(`dsPowNonce`). A permutation writes waiting scalar `i` over lanes `4i..4i+4` (its two limbs, a
zero lane, then its tag), zeroes the rest of the rate, keeps the capacity, and empties the queue;
absorbing a fifth scalar permutes the four waiting first. A challenge is the first two lanes of a
permutation of its own, except after a grind: a nonce is absorbed and permuted at once, that
permutation's third lane is the proof of work and its first two the next challenge, kept until it is
squeezed (`ground`). The initial state is `spongeSeedWith`'s (`Lib.lean`). -/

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
  pending.flatMap fun (x, tag) ↦ [(x.limb 0).lane, (x.limb 1).lane, 0, tag.toUInt64]

def duplexInput (sponge : Sponge) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 16 then (pendingLanes sponge.pending).getD i 0 else Keccak.lane sponge.state i

def challengeOf (state : KeccakState) : E :=
  E.ofLimbs (K.ofLane (Keccak.lane state 0)) (K.ofLane (Keccak.lane state 1))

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

/-- Absorb a grinding nonce and permute: the output's first two lanes are the next challenge, kept
for `squeeze`, and its third lane, the proof of work, is returned. -/
def absorbNonce (sponge : Sponge) (nonce : E) : m (UInt64 × Sponge) := do
  let sponge ← absorb π sponge nonce dsPowNonce
  let sponge ← duplex π sponge
  pure (Keccak.lane sponge.state 2, { sponge with ground := some (challengeOf sponge.state) })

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
  /-- Read a Merkle root as two scalars (`digestFromHalves`), the committed matrix being
  `2^height` rows of `width` words. -/
  | commit (height width : Nat) (k : VerifierProgram α)
  /-- Open rows of the `i`-th commitment at `positions`, each with its authentication path;
  continue with the rows. -/
  | query (i : Nat) (positions : List Nat) (k : List (List K) → VerifierProgram α)

namespace VerifierProgram

variable {α β γ : Type}

def bind : VerifierProgram α → (α → VerifierProgram β) → VerifierProgram β
  | ret a, f => f a
  | fail, _ => fail
  | read k, f => read fun x ↦ (k x).bind f
  | sample k, f => sample fun x ↦ (k x).bind f
  | grind b k, f => grind b (k.bind f)
  | commit h w k, f => commit h w (k.bind f)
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

/-- Read a commitment to a matrix of `2^height` rows of `width` words. -/
def readCommitment (height width : Nat) : VerifierProgram Unit := commit height width (ret ())

def queryOpenings (i : Nat) (positions : List Nat) : VerifierProgram (List (List K)) := query i
    positions ret

def require (c : Prop) [Decidable c] : VerifierProgram Unit := if c then ret () else fail

end VerifierProgram

abbrev Bytes : Type := List UInt8

/-! ## Proofs and the run -/

/-- The proof-of-work predicate on the third lane of the permutation that absorbed the nonce: its
low `bits` bits are zero, all `64` of them from `64` bits on. -/
def powOk (bits : Nat) (pow : UInt64) : Bool := decide (pow.toNat % 2 ^ bits = 0)

/-- One Merkle opening: the position it opens, the leaf's words and the siblings from the leaf
up. -/
structure Opening where
  leafIndex : Nat
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List Digest256

/-- A proof: the scalar stream, and the Merkle openings, one phase per commitment opened, each
query's opening in the order the verifier samples the queries. -/
structure Proof where
  /-- The scalars the prover sends, in order. -/
  stream : List E
  /-- The Merkle openings, one list per phase, in order. -/
  openings : List (List Opening)

/-- The compiled verifier's state: the sponge, the scalars and openings not yet read, and the
roots read so far, each with its height and width. -/
structure VerifierProgramState where
  sponge : Sponge
  /-- The scalars not yet read. -/
  stream : List E
  /-- The phases of openings not yet read. -/
  openings : List (List Opening)
  /-- The roots read so far, each with its tree's height and width. -/
  roots : List (Digest256 × Nat × Nat)

section Run

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child. -/
def climb : Digest256 → Nat → List Digest256 → m Digest256
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then keccak256With π (digestBytes node ++ digestBytes s)
      else keccak256With π (digestBytes s ++ digestBytes node)
    climb parent (q / 2) ss

abbrev merkleLeafDigestWith (leaf : List K) : m Digest256 := keccak256With π (leaf.flatMap K.toBytes)

def openOne (root : Digest256) (height width position : Nat) (opening : Opening) : m Bool :=
  if opening.leaf.length = width ∧ opening.path.length = height then do
    let top ← climb π (← merkleLeafDigestWith π opening.leaf) position opening.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Open every position in order, consuming one opening each (`openOne`); the leaves, and the
openings left. -/
def openAll (root : Digest256) (height width : Nat) :
    List Nat → List Opening → m (Option (List (List K) × List Opening))
  | [], os => pure (some ([], os))
  | _ :: _, [] => pure none
  | q :: qs, o :: os => do
    if ← openOne π root height width q o then
      let rest ← openAll root height width qs os
      pure (rest.map fun r ↦ (o.leaf :: r.1, r.2))
    else pure none

/-- Open one phase of a commitment of the given shape at `positions`: reject unless every leaf is
`width` words and every path `height` siblings, then unless the phase's positions are `positions`,
in order, then unless each path climbs to `root`, in order (at its position, which is the
query's); the leaves. -/
def openPhase (root : Digest256) (height width : Nat) (positions : List Nat) (phase : List Opening) :
    m (Option (List (List K))) :=
  if (∀ opening ∈ phase, opening.leaf.length = width ∧ opening.path.length = height) ∧
      phase.map Opening.leafIndex = positions then do
    match ← openAll π root height width positions phase with
    | some (rows, _) => pure (some rows)
    | none => pure none
  else pure none

/-- The compiled reading of a program: run it on the state, every challenge squeezed out of the
sponge and every opening authenticated; `none` on rejection. What absorbs (a read, a commitment's
two halves, a proof of work's nonce) rejects while a grind's challenge waits; a sample returns
that challenge. A proof of work reads its nonce, unobserved, absorbs it with its tag and permutes
(`absorbNonce`), and checks the permutation's third lane (`powOk`). A commitment's root is its two
halves' digest (`digestFromHalves`). -/
def run {α : Type} : VerifierProgram α → VerifierProgramState → m (Option (α ×
    VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match s.stream, s.sponge.ground with
    | x :: xs, none => do
      let sponge ← absorb π s.sponge x dsObserve
      run (k x) { s with sponge := sponge, stream := xs }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze π s.sponge
    run (k c) { s with sponge := sponge }
  | .grind bits k, s => match s.stream, s.sponge.ground with
    | n :: xs, none => do
      let (pow, sponge) ← absorbNonce π s.sponge n
      if powOk bits pow then run k { s with sponge := sponge, stream := xs } else pure none
    | _, _ => pure none
  | .commit height width k, s => match s.stream, s.sponge.ground with
    | x0 :: x1 :: xs, none => do
      let sponge ← absorb π s.sponge x0 dsObserve
      let sponge ← absorb π sponge x1 dsObserve
      let root := digestFromHalves (x0, x1)
      run k { s with sponge := sponge, stream := xs, roots := s.roots ++ [(root, height, width)] }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest => do
      match ← openPhase π root height width ps phase with
      | some rows => run (k rows) { s with openings := rest }
      | none => pure none
    | _, _ => pure none

/-- Run a program on a proof from a seed state, and accept when it returns `true` with the
stream and the openings fully consumed. -/
def runProof (program : VerifierProgram Bool) (seed : KeccakState) (proof : Proof) : m Bool := do
  match ← run π program ⟨⟨seed, [], none⟩, proof.stream, proof.openings, []⟩ with
  | some (true, s) => pure (s.stream.isEmpty && s.openings.isEmpty)
  | _ => pure false

end Run

end LeanVM.Protocol.Compile

end
