module

public import Common.Statement.Field

/-!
# The verifier's transcript

The deployed non-interactive verifier's two channels to the proof: the duplex sponge, which absorbs the prover's scalars and squeezes the challenges, and the Merkle openings, each authenticated by its path, which the sponge does not absorb. The verifier language and its run on a proof are `iop`'s (`Iop.Statement.Verifier.Program`).
-/

@[expose] public section

/-! ## The duplex sponge

The Fiat-Shamir sponge of the verifier and of LeanDA's membership challenges: a duplex
over a permutation `π` of the Keccak state (deployed: Keccak-f[1600]) in overwrite mode, the rate
lanes `0..16`, the capacity lanes `16..25`, and up to four absorbed scalars waiting, each with a
tag, `1` for a scalar the prover sent (`dsObserve`) and `4` for a proof-of-work nonce
(`dsPowNonce`). A permutation writes waiting scalar `i` over lanes `4i..4i+4` (its two limbs, a
zero lane, then its tag), zeroes the rest of the rate, keeps the capacity, and empties the queue;
absorbing a fifth scalar permutes the four waiting first. A challenge is the first two lanes of a
permutation of its own, except after a grind: a nonce is absorbed and permuted at once, that
permutation's third lane is the proof of work and its first two the next challenge, kept until it is
squeezed (`ground`). The initial state is the verifier's seed. -/

namespace Common.Transcript

open Common.Parameters Common

def dsObserve : ℕ := 1

def dsPowNonce : ℕ := 4

/-- At most this many scalars wait to be absorbed: the rate's `16` lanes, four per scalar. -/
def rateScalars : ℕ := 4

/-- The duplex sponge: the Keccak state, the scalars waiting to be absorbed (at most
`rateScalars`), each with its tag, and the challenge a grind drew. -/
structure Sponge where
  /-- The Keccak state the last permutation left. -/
  state : KeccakState
  /-- The scalars waiting to be absorbed, each with its tag, in order. -/
  pending : List (E × ℕ)
  /-- The challenge a grind's permutation drew, which the next squeeze returns. -/
  ground : Option E := none

def pendingLanes (pending : List (E × ℕ)) : List UInt64 :=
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
def absorb (sponge : Sponge) (x : E) (tag : ℕ) : m Sponge := do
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

end Common.Transcript

namespace Common.Transcript

open Common.Parameters Common Common.KeccakHash

abbrev Bytes : Type := List UInt8

/-! ## Proofs of work and Merkle openings -/

/-- The proof-of-work predicate on the third lane of the permutation that absorbed the nonce: its
low `bits` bits are zero, all `64` of them from `64` bits on. -/
def powOk (bits : ℕ) (pow : UInt64) : Bool := decide (pow.toNat % 2 ^ bits = 0)

/-- One Merkle opening: the position it opens, the leaf's words and the siblings from the leaf
up. -/
structure Opening where
  leafIndex : ℕ
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List Digest256

section Run

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child. -/
def climb : Digest256 → ℕ → List Digest256 → m Digest256
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then keccak256With π (digestBytes node ++ digestBytes s)
      else keccak256With π (digestBytes s ++ digestBytes node)
    climb parent (q / 2) ss

abbrev merkleLeafDigestWith (leaf : List K) : m Digest256 := keccak256With π (leaf.flatMap K.toBytes)

def openOne (root : Digest256) (height width position : ℕ) (opening : Opening) : m Bool :=
  if opening.leaf.length = width ∧ opening.path.length = height then do
    let top ← climb π (← merkleLeafDigestWith π opening.leaf) position opening.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Open every position in order, consuming one opening each (`openOne`); the leaves, and the
openings left. -/
def openAll (root : Digest256) (height width : ℕ) :
    List ℕ → List Opening → m (Option (List (List K) × List Opening))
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
def openPhase (root : Digest256) (height width : ℕ) (positions : List ℕ) (phase : List Opening) :
    m (Option (List (List K))) :=
  if (∀ opening ∈ phase, opening.leaf.length = width ∧ opening.path.length = height) ∧
      phase.map Opening.leafIndex = positions then do
    match ← openAll π root height width positions phase with
    | some (rows, _) => pure (some rows)
    | none => pure none
  else pure none

end Run

end Common.Transcript

end
