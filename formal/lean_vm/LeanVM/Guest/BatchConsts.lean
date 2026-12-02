/-
  LeanVM.Guest.BatchConsts

  The statement's batching constants pinned to the guest's: the child count, the grind bits and
  the words of the batching's messages.
-/

module

public import Statement.LeanVmGuestCompleteness
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The batching's constants

`Statement/LeanVmGuestBatching.lean` writes `maxRecursions` as a literal and derives the batching's
grinds from it and from `grindingBits`. Each is pinned here to the guest's constant, which
`guest-export` writes from leanVM's sources, so a change to `MAX_RECURSIONS`, to `grinding_bits` or
to the round's degree fails the build here: `MAX_RECURSIONS`, `BATCH_LAM_GRIND_BITS`,
`ROUND2_GRIND_BITS`, and the words the guest reads of `bc_sumcheck_msgs`, `BC_LAM_WORDS` before the
rounds and `BC_ROUND_WORDS` a round, which the statement's pushes match. The proofs read the current
values through `lambdaGrindNonceCells_eq`, `sumcheckRoundCells_eq`, `grindRound_eq`: at
`securityBits = 128` a round, of degree two, grinds `grindingBits 2 = 1` bit and sends its nonce.
-/

@[expose] public section

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Node

theorem lambdaGrindNonceCells_eq (h : BatchingHints) : lambdaGrindNonceCells h = [h.lambdaGrindNonce] := by
  simp only [lambdaGrindNonceCells, show batchLambdaGrindBits ≠ 0 by decide, ite_false]

/-- A round, of degree two, grinds one bit. -/
theorem grindingBits_two : grindingBits 2 = 1 := by decide

theorem sumcheckRoundCells_eq : sumcheckRoundCells = fun g ↦ [g.1, g.2.1, g.2.2] := by
  funext g
  simp [sumcheckRoundCells, roundGrindNonceCells, grindingBits_two]

/-- A round's proof of work, of one bit. -/
theorem grindRound_eq :
    VerifierProgram.grindProofOfWork (grindingBits 2) = VerifierProgram.grind 1 (VerifierProgram.ret ()) := by
  simp [VerifierProgram.grindProofOfWork, grindingBits_two]

/-- A round of the batching sumcheck, its proof of work of one bit. -/
theorem sumcheckRoundsProgram_succ (claim : E) (k : ℕ) :
    sumcheckRoundsProgram claim (k + 1) = (do
      let g1 ← VerifierProgram.readScalar
      let gInfinity ← VerifierProgram.readScalar
      VerifierProgram.grind 1 (VerifierProgram.ret ())
      let challenge ← VerifierProgram.sampleChallenge
      let rest ← sumcheckRoundsProgram (sumcheckRoundPolynomial claim (g1, gInfinity) challenge) k
      return (challenge :: rest.1, rest.2)) := by
  simp only [sumcheckRoundsProgram, grindRound_eq]

end LeanVM.Guest.Batch

namespace LeanVM.Guest

/-- The deployed limits' child count, at `maxRecursions = 16`. -/
theorem DeployedLimits.children_le_sixteen {s : LeanVM.Node.NodeStatement} {w : LeanVM.Node.NodeWitness}
    (hl : DeployedLimits s w) : w.children.length ≤ 16 :=
  hl.atMostSixteenChildren

end LeanVM.Guest

end
