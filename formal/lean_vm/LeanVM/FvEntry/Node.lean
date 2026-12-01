/-
  LeanVM.FvEntry.Node

  The node `aggregate` builds from the binary's input (`crates/aggregation/src/node.rs`): its statement
  and witness, or the error it returns.
-/

module

public import LeanVM.FvEntry.Input
public import LeanVM.FvEntry.Batch
public import Statement.LeanVmGuestProver
public import LeanVM.Facts.DaWith

/-!
# The node (`aggregate`, `crates/aggregation/src/node.rs`)

`aggregate table seed input` is the Rust's `aggregate` as `leanvm_fv_prove` calls it (no blobs,
`OutputClaims::All`), up to its call of the prover: the error it returns, or the node's statement
and witness and the claims it publishes. The witness streams `aggregate` pushes are
`honestPushes`' (`Statement/LeanVmGuestProver.lean`) on this statement and witness, so
`guestProve` on them proves what `P::prove` proves.

* **The checks**, in the Rust's order: the rate (`MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE`), the
  children's count (`MAX_RECURSIONS`), each child's lists strictly sorted (`is_sorted`), something to
  publish.
* **The coverage** (`coverage.rs`, `Region::plan` under `OutputClaims::All`): each scheme's declared
  claims are its raw signatures' and its children's, sorted, each once; the raw signatures are taken
  sorted on their claims, the first of each repeat kept (`sorted_firsts`). The slots
  (`honestPushes`' `coveragePlan`) follow from them.
* **The DA root** (`OutputClaims::All`, no blobs): the first child's that has one.
* **The children**: each child's carried claim at its proof's point (`bytecode_sums`,
  `DeferredBytecodeClaim::from_sums`), its statement's digest, the fresh point its proof's walk leaves
  (`replayBytecodePoint`), `gen_verify`'s caps, its fresh claim there, and the deferring verifier's
  acceptance of its proof with that claim (`verifyDeferred`).
* **The raw signatures' hint builders** (`lean_xmss_hints`, `lean_sphincs_hints`), which fail on a
  digest that is no codeword (`xmssHintsBuild`, `sphincsHintsBuild`).
* **The deferred claim**: a leaf's (`DeferredBytecodeClaim::leaf`) or the batching's
  (`aggregate_deferred_claims`).

**Where this is not the Rust's.** The fresh point is read by the verifier's own walk up to its bus
phase (`replayBytecodePoint`), its checks included, where the Rust walks the whole proof with no
check (`verifier::replay_unchecked`), and a child is `invalidChild` unless the deferring verifier
accepts it (`verifyDeferred`), where the Rust verifies no child and the guest's run rejects what
its checks catch (`ProvingFailed`, or an error of a later check first). The two agree on every child
the deferring verifier accepts; on another, the Rust can aggregate a child whose proof bytes were
altered where the guest's checks do not read them (a malleable child), which this rejects. A carried
claim's point of another length than the bytecode's variable count is `invalidChild` here in the
child's turn, where the Rust checks it before the request's other checks: the two differ only in
which error they return.
-/

@[expose] public section

namespace LeanVM.FvEntry

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest

/-- Why `aggregate` made no proof (`AggregateError`, `crates/aggregation/src/error.rs`). -/
inductive AggregateError where
  /-- The request is inconsistent; the reason. -/
  | invalidInput (reason : String)
  /-- A raw signature's hint builder failed. -/
  | invalidSignature
  /-- A child's lists are not sorted, its carried claim's point does not have the bytecode's variable
  count, or its proof does not walk, fit the guest's caps or verify. -/
  | invalidChild
  /-- The prover made no proof, or a grind found no nonce. -/
  | provingFailed

/-- `MIN_LOG_INV_RATE` (`crates/verifier/src/whir.rs`). -/
def minLogInvRate : ℕ := 1

/-- `MAX_LOG_INV_RATE` (`crates/verifier/src/whir.rs`). -/
def maxLogInvRate : ℕ := 4

/-- `MU_CAP` (`child.rs`): the most variables of a bus side's stacked leaf cube the guest's buffers
hold. -/
def muCap : ℕ := 40

/-! ## Claims (`Claim`, `statement.rs`) -/

/-- Byte strings compared lexicographically, as the Rust's `Claim`s (`[[u8; 32]; 2]`) compare. -/
def compareBytes : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else compareBytes as bs

/-- Whether claims are strictly increasing by their bytes `key` (`is_sorted_by(a < b)`). -/
def strictlySorted {α : Type} (key : α → List UInt8) (claims : List α) : Bool :=
  (claims.zip claims.tail).all fun (a, b) ↦ compareBytes (key a) (key b) == .lt

/-- **`sorted_firsts`**: the indices that sort `claims` by their bytes `key`, stably (ties in index
order, `sort::order_by_key`), the first of each repeat kept (`dedup_by_key`). -/
def sortedFirsts {α : Type} (key : α → List UInt8) (claims : List α) : List ℕ :=
  let keys := (claims.map key).toArray
  let order := (List.range claims.length).mergeSort fun i j ↦
    match compareBytes (keys.getD i []) (keys.getD j []) with
    | .lt => true
    | .eq => i ≤ j
    | .gt => false
  (order.zip (none :: order.map some)).filterMap fun (i, prev) ↦
    match prev with
    | some p => if keys.getD p [] == keys.getD i [] then none else some i
    | none => some i

/-- `claims[i]` for each `i` of `order` (`pick`). -/
def pick {α : Type} (claims : List α) (order : List ℕ) : List α :=
  order.filterMap (claims[·]?)

/-- The declared claims of one scheme under `OutputClaims::All` (`Region::plan`'s `signers`): the raw
signatures' claims and the children's, sorted by their bytes, each once. -/
def declaredClaims {α : Type} (key : α → List UInt8) (raw : List α)
    (children : List (List α)) : List α :=
  let all := pick raw (sortedFirsts key raw) ++ children.flatten
  pick all (sortedFirsts key all)

/-- A leanXMSS claim's bytes (`Claim`): the key's (`to_bytes`), then the message. -/
def xmssKey (claim : LeanXmssClaim) : List UInt8 := claimBytes xmssPublicKeyBytes claim

/-- A leanSPHINCS claim's bytes. -/
def sphincsKey (claim : LeanSphincsClaim) : List UInt8 := claimBytes Sphincs.PublicKey.toBytes claim

/-! ## The DA digest (`crates/verifier/src/da.rs`) -/

/-- **`verifier::da::digest(root)`**: zeros without a root, else the DA claim's digest of the root
and its membership challenge. -/
def daDigest : Option Digest → Digest
  | none => zeroDigest
  | some root => daClaimDigest ⟨root, Da.membershipChallengeOf root⟩

/-! ## A child -/

/-- **The fresh point of a child's proof**: the point its bus phase leaves the stacked bytecode at
(`BusResult.bytecodePoint`, the walk's `Summary::bytecode_point`), read by the verifier's own steps
up to the bus (`readAnnouncedSizes`, `commitStack`, `readOod`, `verifyBusBalance` with the bytecode
claim unchecked) from the child's sponge under the guest's IV `seed` and its statement's digest. The
Rust reads it with `verifier::replay_unchecked`, which walks the whole proof with its checks left out
(see the module's note); `none` where the walk rejects. -/
def replayBytecodePoint (bytecode : List K) (seed publicInput : Digest) (proof : Proof) :
    Option (List E) :=
  let walk : VerifierProgram (List E) := do
    let (layout, logInverseRate) ← readAnnouncedSizes bytecode
    commitStack layout.stackLog logInverseRate
    let _ ← readOod layout.stackLog
    let bus ← verifyBusBalance (fun _ _ _ ↦ pure ()) layout
    return bus.bytecodePoint
  (Id.run (Compile.run (m := Id) keccakF1600 walk
    ⟨⟨keccakF1600 (seedInput seed publicInput), [], none⟩, proof.stream, proof.openings, []⟩)).map
    (·.1)

/-- **`gen_verify`'s caps**: the proof's stream is at most `STREAM_CAP` scalars and each bus side's
stacked leaf cube at most `MU_CAP` variables (`leaf::layout`'s `mu`, the sides' `busLayout` depths at
the layout the proof announces). -/
def fitsGuestCaps (bytecode : List K) (proof : Proof) : Bool :=
  match announcedLayoutAndRate bytecode proof.stream with
  | none => false
  | some (layout, _) =>
    let framework := [0, layout.logMemory, layout.logBytecode]
    proof.stream.length ≤ Guest.Prover.streamCap &&
      [busLayout framework layout.push, busLayout framework layout.pull, busLayout [] layout.count].all
        (·.depth ≤ muCap)

/-! ## The raw signatures' hint builders (`hints.rs`) -/

/-- **Whether `lean_xmss_hints` builds**: the bottom layer's root (`layer_root`) and the top layer's
codeword (`codeword` of `message_digest` of that root) exist. -/
def xmssHintsBuild (signer : XmssSigner) : Bool :=
  let (pk, message, σ) := signer
  let key := LeanXmss.keyIndexOnLayer σ.leafIndex
  match Id.run (LeanXmss.Verification.layerRoot (m := Id) keccakF1600 pk.parameter LeanXmss.bottomLayer
      (key LeanXmss.bottomLayer) (HashSig.littleEndianBytes 32 message)
      (σ.layers LeanXmss.bottomLayer)) with
  | none => false
  | some root =>
    let top := σ.layers LeanXmss.topLayer
    (Id.run (LeanXmss.Verification.otsLeaf (m := Id) keccakF1600 pk.parameter LeanXmss.topLayer
      (key LeanXmss.topLayer) (HashSig.littleEndianBytes 16 root) top.randomizer
      top.chainValues)).isSome

/-- **Whether `lean_sphincs_hints` builds**: each layer's codeword (`wots_leaf`'s `encode`) exists, the
bottom layer signing the FORS key and each above the root below (`sphincsHints`' walk). -/
def sphincsHintsBuild (signer : SphincsSigner) : Bool :=
  let (pk, message, σ) := signer
  let publicSeed := pk.publicSeed
  let outputs := fun call ↦ Id.run (Sphincs.Verification.messageDigestCall (m := Id) keccakF1600
    σ.randomizer publicSeed pk.root message call)
  let digest := Sphincs.truncateMessageDigest outputs
  let index := Sphincs.digestIndex digest
  let forsKey := Id.run (Sphincs.Verification.forsRecover (m := Id) keccakF1600 publicSeed index
    (Sphincs.digestForsLeaves digest) σ.forsOpening)
  let encodes := fun (layer : Sphincs.Layer) (signed : HashSig.Digest) ↦
    (Id.run (Sphincs.Verification.encode (m := Id) keccakF1600 publicSeed layer
      (Sphincs.treeOfIndex layer index) (Sphincs.leafOfIndex layer index) signed
      (σ.layers layer).counter)).isSome
  let rootBottom := (Guest.Prover.sphincsLayer publicSeed index σ 0 forsKey).2
  let rootMiddle := (Guest.Prover.sphincsLayer publicSeed index σ 1 rootBottom).2
  encodes 0 forsKey && encodes 1 rootBottom && encodes 2 rootMiddle

/-! ## The node -/

/-- What `aggregate` builds: the node's statement and witness (the guest's run on them is the proof
`P::prove` makes), and the claims it publishes. -/
structure Node where
  /-- The statement: the published claims, their DA digest, the deferred claim. -/
  statement : NodeStatement
  /-- The witness: the children, the raw signatures as the guest takes them, the batching's hints. -/
  witness : NodeWitness
  /-- The published claims (`AggregateClaims`): the declared ones and the DA root. -/
  claims : AggregateClaims

/-- The first of a list's results that fails, else every value. -/
def firstError {α ε : Type} (results : List (Except ε α)) : Except ε (List α) :=
  results.mapM id

/-- One child's part of the node: its statement (its claims, their DA digest and its carried claim
at its proof's point), its fresh claim at the point its proof's walk leaves, and the two claims'
sums; `invalidChild` if the carried claim's point does not have the bytecode's `log₂ |table|`
variables (`bytecode_vars`, `ChildrenProven`'s first condition), the walk rejects, the proof
outgrows the guest's caps or the deferring verifier rejects it with that fresh claim
(`ChildrenProven`'s second condition). -/
def childOf (bytecode : List K) (table : Array K) (seed : Digest)
    (child : AggregateClaims × AggregateProof) :
    Except AggregateError (Child × Array E × Array E) := do
  let (claims, proof) := child
  unless proof.bytecodePoint.length = Nat.log2 table.size do throw .invalidChild
  let carriedSums := Batch.bytecodeSums table proof.bytecodePoint
  let statement : NodeStatement := ⟨⟨claims.leanXmss, claims.leanSphincs,
    daDigest claims.daCommitment⟩, Batch.claimFromSums proof.bytecodePoint carriedSums⟩
  let publicInput := statementDigest seed statement
  let some fresh := replayBytecodePoint bytecode seed publicInput proof.proof | throw .invalidChild
  unless fitsGuestCaps bytecode proof.proof do throw .invalidChild
  let freshSums := Batch.bytecodeSums table fresh
  let freshClaim := Batch.claimFromSums fresh freshSums
  unless verifyDeferred bytecode seed publicInput freshClaim proof.proof do throw .invalidChild
  return (⟨statement, freshClaim, proof.proof, claims.daCommitment.isSome⟩, freshSums, carriedSums)

/-- **`aggregate(children, xmss, sphincs, None, OutputClaims::All, log_inv_rate)`**, up to the prover's
call: the node's statement, witness and published claims, or the Rust's error, over the guest's
stacked bytecode `bytecode` (`table`, as an array) and its seed `seed` (`fs_seed`). -/
def aggregate (bytecode : List K) (table : Array K) (seed : Digest) (input : Input) :
    Except AggregateError Node := do
  unless minLogInvRate ≤ input.logInvRate ∧ input.logInvRate ≤ maxLogInvRate do
    throw (.invalidInput "log_inv_rate out of range")
  if Guest.Batch.maxRecursions < input.children.length then
    throw (.invalidInput "more than MAX_RECURSIONS children")
  -- The published root: the first child's that has one.
  let daRoot := (input.children.find? fun (claims, _) ↦ claims.daCommitment.isSome).bind
    fun (claims, _) ↦ claims.daCommitment
  unless input.children.all fun (claims, _) ↦
      strictlySorted xmssKey claims.leanXmss && strictlySorted sphincsKey claims.leanSphincs do
    throw .invalidChild
  let rawXmss := input.xmss.map fun (pk, message, _) ↦ (pk, message)
  let rawSphincs := input.sphincs.map fun (pk, message, _) ↦ (pk, message)
  let xmssOrder := sortedFirsts xmssKey rawXmss
  let sphincsOrder := sortedFirsts sphincsKey rawSphincs
  let declaredXmss := declaredClaims xmssKey rawXmss (input.children.map (·.1.leanXmss))
  let declaredSphincs := declaredClaims sphincsKey rawSphincs (input.children.map (·.1.leanSphincs))
  if declaredXmss.isEmpty && declaredSphincs.isEmpty && daRoot.isNone then
    throw (.invalidInput "nothing to publish")
  -- The witnesses in the Rust's order: the children's, then the raw signatures', leanXMSS first.
  let children ← firstError (input.children.map (childOf bytecode table seed))
  let signedXmss := pick input.xmss xmssOrder
  let signedSphincs := pick input.sphincs sphincsOrder
  unless signedXmss.all xmssHintsBuild && signedSphincs.all sphincsHintsBuild do
    throw .invalidSignature
  let (deferredClaim, batchingHints) ← if children.isEmpty then
      pure (Batch.leafClaim table (Nat.log2 table.size), (⟨0, [], 0⟩ : BatchingHints))
    else
      let childClaims := children.map fun (child, _, _) ↦
        (⟨statementDigest seed child.statement, child.freshClaim,
          child.statement.deferredClaim⟩ : ChildClaims)
      let sums := children.flatMap fun (_, freshSums, carriedSums) ↦ [freshSums, carriedSums]
      match Batch.aggregateDeferredClaims table childClaims sums with
      | some (hints, reduced) => pure (reduced, hints)
      | none => throw .provingFailed
  let statement : NodeStatement := ⟨⟨declaredXmss, declaredSphincs, daDigest daRoot⟩, deferredClaim⟩
  let witness : NodeWitness := ⟨children.map (·.1),
    signedXmss.map (fun (pk, message, σ) ↦ ((pk, message), σ)),
    signedSphincs.map (fun (pk, message, σ) ↦ ((pk, message), σ)), none, batchingHints⟩
  return ⟨statement, witness, ⟨declaredXmss, declaredSphincs, daRoot⟩⟩

end LeanVM.FvEntry

end
