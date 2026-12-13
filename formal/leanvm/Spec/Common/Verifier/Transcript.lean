module

public import Spec.Common.Field

/-!
# The verifier's transcript

The deployed non-interactive verifier's two channels to the proof: the duplex sponge, which absorbs the prover's scalars and squeezes the challenges, and the pruned Merkle openings, which the sponge does not absorb. The proof is bytes read at both ends, none left over (the specification document's `sec:e2e-proof`): what the sponge absorbs from the front, the openings from the back. The verifier language and its run on a proof are `iop`'s (`Spec.Iop.Verifier.Program`). The pruning idea is scaraven's (https://github.com/scaraven).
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
the verifier's runs (`Iop.run`) reject there. -/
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

end Common.Transcript

namespace Common.Transcript

open Common.Parameters Common Common.KeccakHash

abbrev Bytes : Type := List UInt8

/-! ## Proofs of work -/

/-- The proof-of-work predicate on the third lane of the permutation that absorbed the nonce: its
low `bits` bits are zero, all `64` of them from `64` bits on. -/
def powOk (bits : Nat) (pow : UInt64) : Bool := decide (pow.toNat % 2 ^ bits = 0)

/-! ## Reading bytes -/

/-- The first `n` bytes and the rest, if there are `n`. -/
def takeBytes (n : Nat) (bytes : Bytes) : Option (Bytes × Bytes) :=
  if (bytes.take n).length = n then some (bytes.take n, bytes.drop n) else none

/-- A word: eight bytes, little-endian. -/
def takeWord (bytes : Bytes) : Option (K × Bytes) :=
  (takeBytes 8 bytes).map fun (word, rest) ↦ (K.ofLane (littleEndianLane word 0), rest)

/-- A scalar: its two words, `y^0` first. -/
def takeScalar (bytes : Bytes) : Option (E × Bytes) := do
  let (c0, bytes) ← takeWord bytes
  let (c1, bytes) ← takeWord bytes
  pure (E.ofLimbs c0 c1, bytes)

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

/-! ## Pruned Merkle openings -/

/-- One query's opening as the verifier rebuilds it: the position, the leaf's words and the
siblings from the leaf up. -/
structure Opening where
  leafIndex : Nat
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List Digest256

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

end Run

end Common.Transcript

end
