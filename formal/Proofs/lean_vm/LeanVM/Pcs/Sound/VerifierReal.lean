module

public import LeanVM.Pcs.Sound.Verifier

/-!
# leanPCS's verifier over the calls is the statement's

At SHAKE256-320 and Keccak-256 over the permutation, the verifier with hashes of its own is the
statement's (`verifyWith_eq_withHash`); over the calls answered in the random-permutation model
it is the statement's over the lazily sampled permutation (`pcsV_real`); and the statement's
verifier commutes with the reading of the statement's model in VCVio (`verifierReadsInVcv`).
-/

@[expose] public section

set_option warningAsError false -- TODO(A1a): remove with the last `sorry`

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-- **The statement's verifier is the verifier with SHAKE256-320 and Keccak-256 over the
permutation.** -/
theorem verifyWith_eq_withHash {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    verifyWith π shape commitment claim proof =
      verifyWithHash (shake256_320With π) (keccak256With π) π shape commitment claim proof := by
  sorry -- TODO(A1a)

/-- **The statement's verifier over its `π`, read in VCVio, is the verifier over VCVio's.** -/
theorem verifierReadsInVcv : VerifierReadsInVcv := by
  sorry -- TODO(A1a)

/-- **In the random-permutation model the verifier over the calls is the statement's** over the
lazily sampled permutation. -/
theorem pcsV_real (z : ExtractionInput) :
    simulateQ pcsCallsOverRandomPermutation (pcsV z) =
      simulateQ lazyRandomPermutationOracles
        (verifyWith Common.queryPermutation z.shape z.commitment z.claim z.proof) := by
  sorry -- TODO(A1a)


end LeanPcs

end
