/-
  LeanVM.Aggregate.Child

  A child the aggregate verifier accepts is a child the node reads: its claims are sorted, its
  carried value is the bytecode's, and the deferring verifier accepts
  its proof with the claim `child` reads off it.
-/

module

public import Spec.Aggregate.Prover
import LeanVM.Aggregate.Verifier
import LeanVM.Protocol.Verifier.Defers
import LeanVM.Protocol.Verifier.DeferredShape
import LeanVM.Protocol.WithHashBridge

/-!
# The child of an accepted aggregate proof

The deferring verifier's claim on an accepted run is the prefix's point and value
(`Defers.claim_of_runProof_claimed`). `freshPoint` runs the first four steps of that prefix from the
same state, so it returns that point (`head_link`).
-/

public section

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Protocol.Verifier.Defers

/-! ## The first steps of the verifier -/

/-- The verifier's first four steps: the sizes, the stack's root, the out-of-domain sample and
the bus. -/
private def headProg (bytecode : List K) :
    VerifierProgram (Layout × Nat × StackClaim × BusResult) := do
  let (layout, logInverseRate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog logInverseRate layout.stackLanes
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance layout
  return (layout, logInverseRate, ood, bus)

/-- The verifier's steps after its first four, to the bus's bytecode claim. -/
private def tailProg (publicInput : Digest256) :
    Layout × Nat × StackClaim × BusResult → VerifierProgram Defers.Pre :=
  fun ⟨layout, logInverseRate, ood, bus⟩ ↦ do
    let evaluations ← tablePhase layout bus
    let claims := bus.claims ++ tableColumnClaims evaluations
    let publicClaims ← publicInputPhase layout publicInput
    let claims := claims ++ publicClaims
    let (point, slices) ← keccakPhase layout evaluations
    let (target, weight) ← ringSwitch point slices
    verifyStackedOpening layout.stackLog logInverseRate
      (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
    return ⟨layout, bus.bytecodePoint, bus.bytecodeValue⟩

private theorem prefixProg_eq (bytecode : List K) (publicInput : Digest256) :
    prefixProg bytecode publicInput = (headProg bytecode).bind (tailProg publicInput) := by
  simp only [prefixProg, headProg, tailProg, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

section Run

variable (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState)

/-- **The prefix's run starts with the head's**: the head's run returns, and the prefix's point is
the bus's. -/
private theorem head_link (bytecode : List K) (publicInput : Digest256) {st : VerifierProgramState}
    {y : Defers.Pre} {s1 : VerifierProgramState}
    (h : runWithHash H F (prefixProg bytecode publicInput) st = some (y, s1)) :
    ∃ t s', runWithHash H F (headProg bytecode) st = some (t, s') ∧
      y.bytecodePoint = t.2.2.2.bytecodePoint := by
  rw [prefixProg_eq, runWithHash_bind] at h
  rcases hh : runWithHash H F (headProg bytecode) st with _ | ⟨t, s'⟩
  · rw [hh] at h
    simp at h
  · rw [hh] at h
    simp only [Option.bind_some] at h
    refine ⟨t, s', rfl, ?_⟩
    have hr := VerifierProgram.returns_of_run H F h
    obtain ⟨layout, logInverseRate, ood, bus⟩ := t
    unfold tailProg at hr
    iterate 2 obtain ⟨_, -, hr⟩ := VerifierProgram.returns_bind hr
    obtain ⟨⟨_, _⟩, -, hr⟩ := VerifierProgram.returns_bind hr
    obtain ⟨_, -, hr⟩ := VerifierProgram.returns_bind hr
    obtain ⟨_, -, hr⟩ := VerifierProgram.returns_bind hr
    rw [VerifierProgram.returns_ret hr]

end Run

/-! ## The point a child leaves -/

/-- `freshPoint`'s steps are the head's, then the bus's bytecode point. -/
private def freshPointOf (bytecode : List K) (iv publicInput : Digest256) (proof : Proof) :
    Option (List E) :=
  (Id.run (Compile.run (m := Id) keccakF1600
    ((headProg bytecode).bind fun t ↦ VerifierProgram.ret t.2.2.2.bytecodePoint)
    ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proof, [], {}⟩)).map (·.1)

private theorem freshPoint_eq (iv publicInput : Digest256) (proof : Proof) :
    freshPoint iv publicInput proof = freshPointOf guestBytecode iv publicInput proof := by
  unfold freshPoint freshPointOf headProg
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **An accepted run, abstractly over the bytecode**: a true claim the deferring verifier accepts
under the deployed IV, and the point `freshPoint`'s steps leave. -/
private theorem accepted_core {bytecode : List K} {publicInput : Digest256} {proof : Proof}
    (h : Protocol.Verifier.verifyWith (m := Id) keccakF1600 bytecode publicInput proof = true) :
    ∃ c : BytecodeClaim, c.Holds bytecode ∧
      verifyDeferred bytecode (fiatShamirIv bytecode) publicInput c proof = true ∧
      freshPointOf bytecode (fiatShamirIv bytecode) publicInput proof = some c.bytecodePoint := by
  have h' : Id.run (verifyWithHash (keccak256With keccakF1600) keccakF1600 bytecode publicInput
      proof) = true := by
    rw [← verifyWith_eq_withHash]
    exact h
  obtain ⟨c, hc, hd, -⟩ := verifyDeferredWithHash_of_verifyWithHash _ _ h'
  have hiv : Id.run (fiatShamirIvWithHash (keccak256With keccakF1600) bytecode) =
      fiatShamirIv bytecode := rfl
  rw [hiv] at hd
  have hd' : Id.run (runProofWithHash (keccak256With keccakF1600) keccakF1600
      ((verifyExecution (claimedBytecodeValue c) bytecode publicInput).bind fun _ ↦
        VerifierProgram.ret true) (keccakF1600 (seedInput (fiatShamirIv bytecode) publicInput))
        proof) = true := hd
  obtain ⟨y, s1, hy, rfl⟩ := claim_of_runProof_claimed _ _ bytecode publicInput hd'
  obtain ⟨t, s', ht, hbp⟩ := head_link _ _ bytecode publicInput hy
  refine ⟨_, hc, ?_, ?_⟩
  · have := verifyDeferredWith_eq_withHash (m := Id) keccakF1600 bytecode (fiatShamirIv bytecode)
      publicInput ⟨y.bytecodePoint, y.value⟩ proof
    unfold verifyDeferred
    rw [this]
    exact hd
  · unfold freshPointOf
    rw [run_eq_withHash, runWithHash_bind, ht]
    simp [runWithHash, hbp]

/-! ## The child -/

/-- **What the node reads of a child the aggregate verifier accepts**: its claims are sorted, its
carried value is the bytecode's, and `child` returns `c` with the statement `statement`, which the
deferring verifier accepts with the fresh claim, both claims holding. -/
structure ChildOf (p : AggregateClaims × AggregateProof) (c : Child) : Prop where
  sorted : p.1.Sorted = true
  carried : p.2.deferredClaim.bytecodeValue =
    multilinearEval (guestBytecode.map ofK) p.2.deferredClaim.bytecodePoint
  reads : child (deployedIv Guest.guestProgram) p.1 p.2 = some c
  statement_eq : c.statement = statement p.1 p.2
  accepted : verifyDeferred guestBytecode (deployedIv Guest.guestProgram)
    (statementDigest (deployedIv Guest.guestProgram) c.statement) c.freshClaim c.proof = true
  fresh_holds : c.freshClaim.Holds guestBytecode
  deferred_holds : c.statement.deferredClaim.Holds guestBytecode

/-- **A child the aggregate verifier accepts is one the node reads** (`ChildOf`). -/
theorem child_of_verify {claims : AggregateClaims} {proof : AggregateProof}
    (h : proof.verify claims = true) : ∃ c : Child, ChildOf (claims, proof) c := by
  obtain ⟨hs, hv, hH⟩ := AggregateProof.verify_iff.1 h
  obtain ⟨c0, hc0, hd, hfp⟩ := accepted_core hv
  have hiv : deployedIv Guest.guestProgram = fiatShamirIv guestBytecode := rfl
  have hhon : honestClaim proof.deferredClaim.bytecodePoint = proof.deferredClaim := by
    unfold honestClaim
    rw [hH.2]
  have hhon0 : honestClaim c0.bytecodePoint = c0 := by
    unfold honestClaim
    rw [hc0.2]
  have hstmt : (⟨claims.nodeClaims, honestClaim proof.deferredClaim.bytecodePoint⟩ :
      NodeStatement) = statement claims proof := by
    simp only [statement, hhon]
  have hchild : child (deployedIv Guest.guestProgram) claims proof =
      some ⟨statement claims proof, c0, proof.proof⟩ := by
    unfold child
    dsimp only
    have hfp' : freshPointOf guestBytecode (deployedIv Guest.guestProgram)
        (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)) proof.proof =
          some c0.bytecodePoint := hfp
    rw [hstmt, freshPoint_eq, hfp']
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, hhon0]
  refine ⟨⟨statement claims proof, c0, proof.proof⟩, {
    sorted := hs
    carried := hH.2.symm
    reads := hchild
    statement_eq := rfl
    accepted := ?_
    fresh_holds := hc0
    deferred_holds := hH }⟩
  rw [hiv]
  exact hd

end LeanVM.Aggregate
