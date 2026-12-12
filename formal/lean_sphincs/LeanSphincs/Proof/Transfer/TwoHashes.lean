module

public import LeanSphincs.Proof.Transfer.WithWin
public import LeanSphincs.Proof.Generic.DigestBytes
/-!
# A signature scheme with two hashes, over the permutation

A scheme whose algorithms query Keccak-256 and SHAKE256 as two hash oracles (`TwoHashSpec`,
`SchemeWithTwoHashes`), and the same scheme in the random permutation model
(`Model/RandomPermutationModel.lean`), where both are sponges over `π`
(`SchemeWithTwoHashes.overPermutation`, a scheme with a winning condition of
`Proof/Transfer/WithWin.lean`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model Keccak

/-- The two hashes of a signature scheme: `.inl msg` is Keccak-256 of `msg`, answered in `R₁`;
`.inr (msg, k)` is SHAKE256 of `msg` read as a call of kind `k` reads it, answered in `R₂`. -/
abbrev TwoHashSpec (R₁ R₂ K : Type) := (List UInt8 →ₒ R₁) + ((List UInt8 × K) →ₒ R₂)

/-- A signature scheme with the two hashes: a seed sampler, key generation, the signer, the verifier
of a claimed forgery, and the winning condition on the signing transcript and the forgery. -/
structure SchemeWithTwoHashes (R₁ R₂ K Seed PK SK Req Resp F : Type) where
  sample : ProbComp Seed
  keygen : Seed → OracleComp (TwoHashSpec R₁ R₂ K) (PK × SK)
  sign : SK → Req → OracleComp (TwoHashSpec R₁ R₂ K) Resp
  verify : PK → F → OracleComp (TwoHashSpec R₁ R₂ K) Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  win : QueryLog (Req →ₒ Resp) → F → Bool

variable {R₁ R₂ K Seed PK SK Req Resp F : Type}

/-- The two hashes over `π`: the Keccak-256 digest read through `e₁`; SHAKE256 read to the `len k`
bytes of the call's kind `k`, these bytes read through `rd k`. -/
def twoHashOverPermutation (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂) :
    QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp RandomPermutationOracles)
  | .inl m => e₁ <$> keccak256OverPermutation m
  | .inr (m, k) => (fun bytes ↦ rd k bytes.toList) <$> shake256OverPermutation m (len k)

variable (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂)

/-- A two-hash scheme over `π`: its algorithms with the two hashes computed over `π`. -/
def SchemeWithTwoHashes.overPermutation (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) :
    SchemeWithWin Seed PK SK Req Resp F where
  sampleSeed := S.sample
  generateKeys seed := simulateQ (twoHashOverPermutation e₁ len rd) (S.keygen seed)
  sign sk r := simulateQ (twoHashOverPermutation e₁ len rd) (S.sign sk r)
  verify pk f := simulateQ (twoHashOverPermutation e₁ len rd) (S.verify pk f)
  winningCondition := S.win

end leanSphincs.Transfer

end
