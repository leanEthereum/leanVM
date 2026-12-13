/-
  Guest.AcceptableChild

  What the guest program checks of a child (`AcceptableChild`), and the guest program's
  completeness stated with it (`GuestCompleteOnAcceptableChildren`).
-/

module

public import Guest.Statement.LeanVmGuestCompleteness
public import Guest.Functions.Common.Typed
public import Guest.GuestConst
public import Guest.Batch.Def
public import Guest.Facts.BytecodeShape
public import Guest.Facts.MerkleLeaf

-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import Guest.Data.Consts

/-!
# A child the guest program accepts

`Guest/Statement/LeanVmGuestCompleteness.lean` states the guest program's completeness for children the
verifier accepts. The proofs go through what the guest program checks of a child, defined here on
what the deferring verifier reads of its proof (`Coverage.childRead`: the scalars and each
opening's queries, which are the guest's hints): `ChildrenProven`'s two conditions, a stack log at
least `20`, at most `STREAM_CAP = 8192` scalars, and its openings agreeing at every query step of
its verifier's typed run, wherever two meet in the tree and at one position
(`Limits.OpeningsAgree`, `AcceptableChild`).
`GuestCompleteOnAcceptableChildren` is the guest program's completeness on nodes within the
deployed limits whose children are acceptable, for every iv; `Child/Agree.lean` shows that the
children of a node `NodeRelation` admits are acceptable (`Child.acceptableChildren`).
-/

/-!
## The batching's constants

`Guest/Statement/LeanVmGuestBatching.lean` writes `maxRecursions` as a literal and derives the batching's
grinds from it and from `grindingBits`. Each is pinned here to the guest's constant, which
`guest-export` writes from leanVM's sources, so a change to `MAX_RECURSIONS`, to `grinding_bits` or
to the round's degree fails the build here: `MAX_RECURSIONS`, `BATCH_LAM_GRIND_BITS`,
`ROUND2_GRIND_BITS`, and the words the guest reads of `bc_sumcheck_msgs`, `BC_LAM_WORDS` before the
rounds and `BC_ROUND_WORDS` a round, which the statement's pushes match. The proofs read the current
values through `lambdaGrindNonceCells_eq`, `grindRound_eq`.
-/

@[expose] public section

namespace LeanVM.Guest.Batch

open LeanVM.Parameters Common.Parameters LeanVM.Protocol.Compile LeanVM.Node Iop Common.Grinding

theorem lambdaGrindNonceCells_eq (h : BatchingHints) : lambdaGrindNonceCells h = [h.lambdaGrindNonce] :=
  rfl

theorem sumcheckRoundCells_eq : sumcheckRoundCells = fun g ↦ [g.1, g.2] := rfl

/-- A round's proof of work, of zero bits, is no step. -/
theorem grindRound_eq : VerifierProgram.grindProofOfWork (grindingBits 2) = VerifierProgram.ret () := by
  simp [VerifierProgram.grindProofOfWork, show grindingBits 2 = 0 by decide]

/-- A round of the batching sumcheck, its proof of work of zero bits dropped. -/
theorem sumcheckRoundsProgram_succ (claim : E) (k : ℕ) :
    sumcheckRoundsProgram claim (k + 1) = (do
      let g1 ← VerifierProgram.readScalar
      let gInfinity ← VerifierProgram.readScalar
      let challenge ← VerifierProgram.sampleChallenge
      let rest ← sumcheckRoundsProgram (sumcheckRoundPolynomial claim (g1, gInfinity) challenge) k
      return (challenge :: rest.1, rest.2)) := by
  simp only [sumcheckRoundsProgram, grindRound_eq]
  rfl

end LeanVM.Guest.Batch

end

@[expose] public section

namespace LeanVM.Guest

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
  Common.KeccakHash Common.Parameters
open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.Node Common.Transcript

namespace Coverage

/-- `STREAM_CAP` (`crates/aggregation/src/child.rs`): a child's scalars are zero-padded to
it. -/
def childStreamCap : ℕ := guest_const% STREAM_CAP

/-- The least stack log the guest program has an opening arm for (`min_execution_stacked_log` of
its `2^19` instructions, `crates/verifier`'s `layout.rs`). -/
def minChildStackLog : ℕ := 20

/-- The deferring verifier's initial state on a child's proof under the node's IV
(`verifyDeferredWith`). -/
def childBytesStart (iv : Digest256) (child : Child) : VerifierProgramState :=
  ⟨⟨keccakF1600 (seedInput iv (statementDigest iv child.statement)), [], none⟩, child.proof, [], {}⟩

/-- **What the deferring verifier reads of a child's proof** under the node's IV, the scalars and
each opening's queries (the statement's `childRead`, `ProverGuest.childRead_eq`); none if it
rejects. -/
def childRead (bytecode : List K) (iv : Digest256) (child : Child) : Option Read :=
  match Id.run (Iop.run (m := Id) keccakF1600
      (deferringVerifierProgram child.freshClaim bytecode (statementDigest iv child.statement))
      (childBytesStart iv child)) with
  | some (_, s) => if s.proof.isEmpty then some s.read else none
  | none => none

/-- The scalars the deferring verifier reads of a child's proof; none if it rejects. -/
def childStream (bytecode : List K) (iv : Digest256) (child : Child) : List E :=
  ((childRead bytecode iv child).getD {}).scalars

/-- The openings the deferring verifier rebuilds from a child's proof; none if it rejects. -/
def childOpenings (bytecode : List K) (iv : Digest256) (child : Child) : List (List Opening) :=
  ((childRead bytecode iv child).getD {}).openings

/-- The deferring verifier's initial typed state on what it reads of a child's proof. -/
def childVerifierStart (bytecode : List K) (iv : Digest256) (child : Child) : Functions.TypedState :=
  ⟨⟨keccakF1600 (seedInput iv (statementDigest iv child.statement)), [], none⟩,
    childStream bytecode iv child, childOpenings bytecode iv child, []⟩

/-- The typed start, from what the deferring verifier read. -/
theorem childVerifierStart_of_read {bytecode : List K} {iv : Digest256} {child : Child}
    {read : Read} (h : childRead bytecode iv child = some read) :
    childVerifierStart bytecode iv child =
      ⟨⟨keccakF1600 (seedInput iv (statementDigest iv child.statement)), [], none⟩, read.scalars,
        read.openings, []⟩ := by
  simp only [childVerifierStart, childStream, childOpenings, h, Option.getD_some]

end Coverage

namespace Limits

/-- The heap index of the node at `level` (the leaves at `0`) above the leaf `leafPosition` of a
tree of height `depth`. -/
def merkleHeapIndex (depth leafPosition level : ℕ) : ℕ :=
  2 ^ (depth - level) + leafPosition / 2 ^ level

/-- The heap index of the sibling of the node at `level < depth` above the leaf `leafPosition`. -/
def siblingHeapIndex (depth leafPosition level : ℕ) : ℕ :=
  2 * merkleHeapIndex depth leafPosition (level + 1) + (!leafPosition.testBit level).toNat

/-- **The opening `queryOpening` gives the heap node `heapNode` the digest `digest`**: the node is
on its climb, with the climb's digest there, or is the sibling it carries at a level. -/
def OpeningGivesNode (depth : ℕ) (queryOpening : ℕ × Opening) (heapNode : ℕ) (digest : Digest256) :
    Prop :=
  (∃ level ≤ depth, heapNode = merkleHeapIndex depth queryOpening.1 level ∧
    digest = climbTo (merkleLeafDigest queryOpening.2.leaf) queryOpening.1
      (queryOpening.2.path.take level)) ∨
  ∃ level < depth, heapNode = siblingHeapIndex depth queryOpening.1 level ∧
    digest = queryOpening.2.path.getD level default

/-- The openings of one tree of height `depth`, each at its position, agree: the guest program
opens each distinct position once, and ties its path to the one before it. -/
structure OpeningsAgree (depth : ℕ) (queryOpenings : List (ℕ × Opening)) : Prop where
  /-- Two openings giving one node of the tree a digest give it the same. -/
  nodes : ∀ a ∈ queryOpenings, ∀ b ∈ queryOpenings, ∀ heapNode digest digest',
    OpeningGivesNode depth a heapNode digest → OpeningGivesNode depth b heapNode digest' →
      digest = digest'
  /-- Two queries at one position have one opening. -/
  byPosition : ∀ a ∈ queryOpenings, ∀ b ∈ queryOpenings, a.1 = b.1 → a.2 = b.2

/-- **The query steps of a typed run** (Keccak-256, Keccak-f[1600]): each `query` step as its
tree's height and its positions, each with its opening in the phase it consumes. -/
def queryStepsOf {α : Type} : VerifierProgram α → Functions.TypedState → List (ℕ × List (ℕ × Opening))
  | .ret _, _ => []
  | .fail, _ => []
  | .read k, state => match state.stream, state.sponge.ground with
    | x :: xs, none =>
      queryStepsOf (k x) { state with
        sponge := Id.run (absorb keccakF1600 state.sponge x dsObserve), stream := xs }
    | _, _ => []
  | .sample k, state =>
    let (c, sponge) := Id.run (squeeze keccakF1600 state.sponge)
    queryStepsOf (k c) { state with sponge := sponge }
  | .grind bits k, state => match state.stream, state.sponge.ground with
    | n :: xs, none =>
      let (pow, sponge) := Id.run (absorbNonce keccakF1600 state.sponge n)
      if powOk bits pow then queryStepsOf k { state with sponge := sponge, stream := xs } else []
    | _, _ => []
  | .commit height width row k, state => match state.stream, state.sponge.ground with
    | x0 :: x1 :: xs, none =>
      queryStepsOf k { state with
        sponge :=
          Id.run (absorb keccakF1600
            (Id.run (absorb keccakF1600 state.sponge x0 dsObserve)) x1 dsObserve)
        stream := xs
        roots := state.roots ++ [(digestFromHalves (x0, x1), height, width, row)] }
    | _, _ => []
  | .query i ps k, state => match state.roots[i]?, state.openings with
    | some (root, height, width, row), phase :: rest =>
      match Id.run (Functions.openPhaseWithHash (m := Id) keccak256 root height width row ps phase) with
      | some rows => (height, ps.zip phase) :: queryStepsOf (k rows) { state with openings := rest }
      | none => []
    | _, _ => []

end Limits

/-- **A child the guest program accepts** under the IV `iv`: what the guest program asks of
each child, `ChildrenProven`'s two conditions and the deployed ones, which they give
(`Child/Agree.lean`):
* its stack log is at least `20`: the guest program has one opening arm per stack log in
  `[20, 30]`; the verifier admits stack logs from `Whir.minLogStack`;
* its proof sends at most `STREAM_CAP = 8192` scalars;
* its openings agree: at every query step of its deferring verifier, run under the node's IV, the
  step's openings agree wherever they meet, and two queries at one position have one opening. -/
structure AcceptableChild (bytecode : List K) (iv : Digest256) (child : Child) : Prop where
  /-- Its deferred claim has the bytecode's shape. -/
  deferredClaimShaped : child.statement.deferredClaim.HasBytecodeShape bytecode
  /-- The deferring verifier accepts its proof. -/
  verifies : verifyDeferred bytecode iv (statementDigest iv child.statement) child.freshClaim
    child.proof = true
  /-- Its stack log is at least `20`. -/
  stackLogAtLeastMinimum : ∀ layout r, announcedLayoutAndRate bytecode child.proof = some
      (layout, r) →
    Coverage.minChildStackLog ≤ layout.stackLog
  /-- Its proof sends at most `STREAM_CAP = 8192` scalars. -/
  streamWithinCap : (Coverage.childStream bytecode iv child).length ≤ Coverage.childStreamCap
  /-- Its openings agree at every query step. -/
  openingsAgree : ∀ step ∈ Limits.queryStepsOf
      (deferringVerifierProgram child.freshClaim bytecode (statementDigest iv child.statement))
        (Coverage.childVerifierStart bytecode iv child),
    Limits.OpeningsAgree step.1 step.2

namespace Completeness

open Coverage

/-- **Every node within the deployed limits has a valid execution of the leanISA guest program**:
for every iv, statement and witness with `NodeRelation`, within the deployed limits
(`DeployedLimits`), every child one the guest program accepts (`AcceptableChild`: at one of its
opening arms, its openings agreeing), there is a valid execution of the guest program
on the statement's digest of committed size at most `2^30`. The executor's run gives one
(`LeanVM.Guest.EndExec.execute_guest_complete`). -/
abbrev GuestCompleteOnAcceptableChildren : Prop :=
  ∀ (iv : Digest256) (statement : NodeStatement) (witness : NodeWitness),
    NodeRelation (bytecodeWords guestProgram) iv statement witness →
    DeployedLimits statement witness →
    (∀ child ∈ witness.children, AcceptableChild (bytecodeWords guestProgram) iv child) →
    ∃ execution : Execution guestProgram,
      ValidExecution guestProgram (PublicInput.ofDigest (statementDigest iv statement))
        execution ∧
      execution.committedSize ≤ 2 ^ 30

end Completeness

end LeanVM.Guest

end
