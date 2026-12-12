module

public import Common.SufCma
public import Common.DigestBytes
public import Common.TwoHash.Shake

/-!
# A signature scheme with two hashes, over the permutation

A scheme whose key generation and signer query Keccak-256 and SHAKE256 as two hash oracles
(`TwoHashSpec`, `SchemeWithTwoHashes`), and the same scheme over the model's permutation `π`, where
both are sponges over the one `π` (`twoHashOverPermutation`, `SchemeWithTwoHashes.overPermutation`,
a scheme of VCVio's game `Common.SufCma.Scheme`), with its game (`forgeryGameWithHash`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace Common.TwoHash

open LeanVM.Protocol (Digest256)

/-- The two hashes of a signature scheme: `.inl msg` is Keccak-256 of `msg`, answered in `R₁`;
`.inr (msg, k)` is SHAKE256 of `msg` read as a call of kind `k` reads it, answered in `R₂`. -/
abbrev TwoHashSpec (R₁ R₂ K : Type) := (List UInt8 →ₒ R₁) + ((List UInt8 × K) →ₒ R₂)

/-- **A signature scheme with the two hashes**: a seed sampler, key generation, the signer, the
verifier of a claimed forgery, and the winning condition on the signing transcript and the
forgery. -/
structure SchemeWithTwoHashes (R₁ R₂ K Seed PK SK Req Resp F : Type) where
  sample : ProbComp Seed
  keygen : Seed → OracleComp (TwoHashSpec R₁ R₂ K) (PK × SK)
  sign : SK → Req → OracleComp (TwoHashSpec R₁ R₂ K) Resp
  verify : PK → F → OracleComp (TwoHashSpec R₁ R₂ K) Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  win : QueryLog (Req →ₒ Resp) → F → Bool

variable {R₁ R₂ K Seed PK SK Req Resp F : Type}

/-- **The two hashes over `π`**: Keccak-256's digest read through `e₁`; SHAKE256 read to the
`len k` bytes of the call's kind `k`, these bytes read through `rd k`. -/
def twoHashOverPermutation (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂) :
    QueryImpl (TwoHashSpec R₁ R₂ K) (OracleComp RandomPermutationOracles)
  | .inl m => (fun d : Digest256 ↦ e₁ d.toBytes) <$>
      LeanVM.Protocol.KeccakHash.keccak256With queryPermutation m
  | .inr (m, k) => rd k <$> HashSig.OverPermutation.shake256 queryPermutation m (len k)

variable (e₁ : DigestBytes ≃ R₁) (len : K → ℕ) (rd : K → List UInt8 → R₂)

/-- **A two-hash scheme over `π`**: its algorithms with the two hashes computed over `π`. -/
def SchemeWithTwoHashes.overPermutation (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) :
    SufCma.Scheme Seed PK SK Req Resp F where
  sampleSeed := S.sample
  generateKeys seed := simulateQ (twoHashOverPermutation e₁ len rd) (S.keygen seed)
  sign sk r := simulateQ (twoHashOverPermutation e₁ len rd) (S.sign sk r)
  verify pk f := simulateQ (twoHashOverPermutation e₁ len rd) (S.verify pk f)
  winningCondition := S.win

/-- The signing oracle in the random-permutation model. -/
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

/-- VCVio's game of a two-hash scheme over `π` is its game with the hashes over `π`. -/
theorem forgeryGame_overPermutation (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    SufCma.forgeryGame (S.overPermutation e₁ len rd) main = forgeryGameWithHash e₁ len rd S main :=
  rfl

/-- Keccak-256 over `π` answers a query of the first hash. -/
theorem twoHashOverPermutation_inl (m : List UInt8) :
    twoHashOverPermutation e₁ len rd (.inl m) =
      (fun d : Digest256 ↦ e₁ d.toBytes) <$>
        LeanVM.Protocol.KeccakHash.keccak256With queryPermutation m := rfl

/-- SHAKE256 over `π`, read to `len k` bytes, answers a query of the second hash. -/
theorem twoHashOverPermutation_inr (m : List UInt8) (k : K) :
    twoHashOverPermutation e₁ len rd (.inr (m, k)) =
      rd k <$> HashSig.OverPermutation.shake256 queryPermutation m (len k) := rfl

/-- **A kept-key form of a two-hash scheme**: key generation derives `D` from the seed (`derive`)
and continues (`rest`), but the secret key keeps `keep seed d`, from which the signer derives the
value again (`rederive`) and signs as `signWith` of it (`Common.SufCma.KeptKey` with two hashes). -/
structure KeptKey (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F) (D SK' : Type) where
  /-- What the signer needs, derived from the seed. -/
  derive : Seed → OracleComp (TwoHashSpec R₁ R₂ K) D
  /-- The rest of key generation. -/
  rest : Seed → D → OracleComp (TwoHashSpec R₁ R₂ K) (PK × SK)
  /-- The signer, from the derived value. -/
  signWith : D → Req → OracleComp (TwoHashSpec R₁ R₂ K) Resp
  /-- The secret key kept, from the seed and the derived value. -/
  keep : Seed → D → SK'
  /-- What the signer derives again from the kept key. -/
  rederive : SK' → OracleComp (TwoHashSpec R₁ R₂ K) D
  keygen_eq : ∀ seed, S.keygen seed = derive seed >>= rest seed
  sign_eq : ∀ seed d, ∀ keys ∈ support (rest seed d), S.sign keys.2 = signWith d

/-- The scheme with the kept key: key generation as `S`'s, keeping `keep seed d` as the key, the
signer deriving its value from the kept key first. -/
def KeptKey.scheme {S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F} {D SK' : Type}
    (K' : KeptKey S D SK') : SchemeWithTwoHashes R₁ R₂ K Seed PK SK' Req Resp F where
  sample := S.sample
  keygen seed := K'.derive seed >>= fun d ↦ (fun keys ↦ (keys.1, K'.keep seed d)) <$> K'.rest seed d
  sign key request := K'.rederive key >>= fun d ↦ K'.signWith d request
  verify := S.verify
  win := S.win

end Common.TwoHash

end
