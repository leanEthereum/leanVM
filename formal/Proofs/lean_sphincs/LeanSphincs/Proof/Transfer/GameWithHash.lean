module

public import LeanSphincs.Proof.Transfer.TwoHashes

/-!
# The SUF-CMA game of a two-hash scheme, written with its hashes

The game of a two-hash scheme, its two hashes answered over `π` (`forgeryGameWithHash`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

variable {R₁ R₂ K Seed PK SK Req Resp F : Type}

variable (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂)

def loggedSigningOracleWithHash (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) :=
  QueryImpl.withLogging fun r ↦ simulateQ (twoHashOverPermutation e₁ len rd) (S.sign sk r)

/-- The game in the random-permutation model, the two hashes computed over the permutation. -/
noncomputable def forgeryGameWithHash (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ (twoHashOverPermutation e₁ len rd) (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
      loggedSigningOracleWithHash e₁ len rd S sk) (main pk)).run
  let verified ← simulateQ (twoHashOverPermutation e₁ len rd) (S.verify pk forgery)
  return S.win log forgery && verified

end leanSphincs.Transfer

end
