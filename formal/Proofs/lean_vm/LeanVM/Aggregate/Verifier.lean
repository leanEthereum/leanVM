module

public import Spec.Aggregate.Verifier
import LeanVM.Guest.Start
public import LeanVM.Protocol.ExperimentRpm
public import Common.RandomPermutation

/-!
# The aggregate verifier is leanVM's

`AggregateProof.verifyWith` (`Spec/Aggregate/Verifier.lean`) on sorted claims is leanVM's verifier on the
guest program and the statement's digest, with the deferred claim's two checks
(`AggregateProof.verifyWith_eq`). On unsorted claims it is `false`. `AggregateProof.verify_iff`
reads the Boolean verifier and `AggregateProof.toOracleComp_verifyWith` the statement's `π` in VCVio.
-/

public section

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest

/-- **The aggregate verifier on sorted claims is leanVM's verifier** on the guest program and the
statement's digest, with the deferred claim's two checks. -/
theorem AggregateProof.verifyWith_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (proof : AggregateProof) (claims : AggregateClaims) :
    proof.verifyWith π claims =
      if claims.Sorted = true then
        (fun b ↦ b && decide (2 ^ proof.deferredClaim.bytecodePoint.length = guestBytecode.length) &&
          decide (multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint =
            proof.deferredClaim.bytecodeValue)) <$>
          leanVmVerifier π guestProgram (PublicInput.ofDigest
            (statementDigest (deployedIv guestProgram) (statement claims proof))) proof.proof
      else pure false := by
  have hv : ∀ d : Digest256, Protocol.Verifier.verifyWith π guestBytecode d proof.proof =
      leanVmVerifier π guestProgram (PublicInput.ofDigest d) proof.proof := fun d ↦ by
    unfold leanVmVerifier guestBytecode
    rw [End.publicDigest_publicInputOf]
  unfold AggregateProof.verifyWith
  by_cases hs : claims.Sorted = true
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv, bind_pure_comp]
  · simp [hs]

/-- **The aggregate verifier, unfolded**: sorted claims, the VM proof verifies on the statement's
digest, and the deferred claim holds. -/
theorem AggregateProof.verify_iff {claims : AggregateClaims} {proof : AggregateProof} :
    proof.verify claims = true ↔ claims.Sorted = true ∧
      Protocol.Verifier.verifyWith (m := Id) keccakF1600 guestBytecode
        (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)) proof.proof =
          true ∧ proof.deferredClaim.Holds guestBytecode := by
  unfold AggregateProof.verify AggregateProof.verifyWith
  by_cases hs : claims.Sorted = true
  · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run, bind, pure,
      Bool.and_eq_true, decide_eq_true_eq, BytecodeClaim.Holds, true_and, and_assoc]
  · simp only [Bool.not_eq_true] at hs
    simp [hs]

/-- **The aggregate verifier over the statement's `π`, read in VCVio, is the one over VCVio's.** -/
theorem AggregateProof.toOracleComp_verifyWith (proof : AggregateProof) (claims : AggregateClaims) :
    Rpm.toOracleComp (proof.verifyWith Rpm.queryPermutation claims) =
      proof.verifyWith Common.queryPermutation claims := by
  simp only [AggregateProof.verifyWith_eq]
  split_ifs
  · rw [Rpm.toOracleComp_map, toOracleComp_leanVmVerifier]
  · rfl

end LeanVM.Aggregate

end
