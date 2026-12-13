module

public import HashSignatures.Statement.SufCma
public import HashSignatures.SufCma
public import Common.WithHash
public import HashSignatures.TwoHash.Scheme

/-!
# The SUF-CMA game with a hash oracle

The SUF-CMA game in VCVio (`HashSignatures/SufCma.lean`) and the signature schemes are over the
permutation `π` alone: every hash is Keccak-256 over `π`.
The proofs reason with the hash a query of its own (the game's `SufCma.SchemeHashSpec`), which a
random oracle answers in the random-oracle steps and Keccak-256 over `π` in the
random-permutation model (`SufCma.schemeHashOverPermutation`, Keccak-256 over `π` its digest read as a little-endian number, `digestBytesEquivBitVec`). This is the game in that form
(`SufCma.SchemeWithHash`, `forgeryGameWithHash`); each scheme's project writes its algorithms so.
`HashSignatures.AdvBudget` proves the statement's game of a hash-query scheme, the hash Keccak-256 over
`π`, is its hash-query game.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open Common Common.KeccakHash

namespace SufCma

/-- **The digest bytes as a bit vector**, little endian: byte `i` is bits `8 i … 8 i + 7`;
the statement's schemes read Keccak-256's digest so
(`HashSig.OverPermutation.keccakHash`, `digestBytesEquivBitVec_apply`). -/
def digestBytesEquivBitVec : DigestBytes ≃ BitVec 256 :=
  (arrayVectorEquivFin UInt8 32).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <| (finCongr (show 256 ^ 32 = 2 ^ 256 by norm_num)).trans
        ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The little-endian number of a list of bytes is the sum of its bytes' weights. -/
theorem foldr_bytes_eq_sum : ∀ l : List UInt8,
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      ∑ i ∈ Finset.range l.length, (l.getD i 0).toNat * 256 ^ i
  | [] => rfl
  | b :: l => by
    rw [List.foldr_cons, foldr_bytes_eq_sum l, List.length_cons, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- **`digestBytesEquivBitVec` is the bytes' little-endian number**, the fold the statement's
`keccakHash` reads. -/
theorem digestBytesEquivBitVec_apply (d : DigestBytes) :
    digestBytesEquivBitVec d =
      BitVec.ofNat 256 (d.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0) := by
  have hval : (digestBytesEquivBitVec d).toNat =
      ∑ i : Fin 32, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) := by
    change ((finFunctionFinEquiv
      (fun i : Fin 32 ↦ uInt8EquivFin (d[(i : ℕ)])) : Fin (256 ^ 32)) : ℕ) = _
    rw [finFunctionFinEquiv_apply]
    rfl
  have hsum : ∑ i : Fin 32, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) =
      ∑ i ∈ Finset.range d.toList.length, (d.toList.getD i 0).toNat * 256 ^ i := by
    rw [Vector.length_toList,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (d.toList.getD i 0).toNat * 256 ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, foldr_bytes_eq_sum, ← hsum, ← hval,
    Nat.mod_eq_of_lt (digestBytesEquivBitVec d).isLt]

end SufCma

namespace SufCma

/-- The hash of a signature scheme, `H : List UInt8 → BitVec 256`: in the model Keccak-256, its
digest read as a little-endian number (`digestBytesEquivBitVec`). -/
abbrev SchemeHashSpec := List UInt8 →ₒ BitVec 256

/-- **A signature scheme** with the hash `H` (`SchemeHashSpec`): a seed sampler, key generation from
a seed, the signer answering a request `Req` with `Resp`, the verifier of a claimed forgery `F`, and
the winning condition on the signing transcript and the forgery. -/
structure SchemeWithHash (Seed PK SK Req Resp F : Type) where
  /-- Sample the secret seed. -/
  sample : ProbComp Seed
  /-- Generate the keys from the seed. -/
  keygen : Seed → OracleComp SchemeHashSpec (PK × SK)
  /-- Answer a signing request. -/
  sign : SK → Req → OracleComp SchemeHashSpec Resp
  /-- Verify a claimed forgery. -/
  verify : PK → F → OracleComp SchemeHashSpec Bool
  /-- The transcript and the forgery make a win (when the forgery verifies). -/
  win : QueryLog (Req →ₒ Resp) → F → Bool

variable {Seed PK SK Req Resp F : Type}

/-- **A kept-key form of a scheme**: key generation derives `D` from the seed (`derive`, hash
queries only) and continues (`rest`), but the secret key keeps `keep seed d` (leanXMSS's keeps
the seed), from which the signer derives the rest again (`rederive`) and signs as `signWith` of the
derived value. (`HashSignatures.StaticSwap` shows the two have the same success when `rederive`
reruns queries of `derive`.) -/
structure KeptKey (S : SchemeWithHash Seed PK SK Req Resp F) (D SK' : Type) where
  /-- What the signer needs, derived from the seed. -/
  derive : Seed → OracleComp SchemeHashSpec D
  /-- The rest of key generation. -/
  rest : Seed → D → OracleComp SchemeHashSpec (PK × SK)
  /-- The signer, from the derived value. -/
  signWith : D → Req → OracleComp SchemeHashSpec Resp
  /-- The secret key kept, from the seed and the derived value. -/
  keep : Seed → D → SK'
  /-- What the signer derives again from the kept key. -/
  rederive : SK' → OracleComp SchemeHashSpec D
  keygen_eq : ∀ seed, S.keygen seed = derive seed >>= rest seed
  sign_eq : ∀ seed d, ∀ keys ∈ support (rest seed d), S.sign keys.2 = signWith d

/-- The scheme with the kept key: key generation as `S`'s, keeping `keep seed d` as the key, the
signer deriving its value from the kept key first. -/
def KeptKey.scheme {S : SchemeWithHash Seed PK SK Req Resp F} {D SK' : Type}
    (K : KeptKey S D SK') : SchemeWithHash Seed PK SK' Req Resp F where
  sample := S.sample
  keygen seed := K.derive seed >>= fun d ↦ (fun keys ↦ (keys.1, K.keep seed d)) <$> K.rest seed d
  sign key request := K.rederive key >>= fun d ↦ K.signWith d request
  verify := S.verify
  win := S.win

/-- The hash in the random-permutation model: Keccak-256 over `π` (`keccak256OverPermutation`), its
digest read as a bit vector (`digestBytesEquivBitVec`). -/
def schemeHashOverPermutation : QueryImpl SchemeHashSpec (OracleComp RandomPermutationOracles) :=
  fun m ↦ digestBytesEquivBitVec <$> keccak256OverPermutation m

/-- The signing oracle in the random-permutation model. -/
def loggedSigningOracleWithHash (S : SchemeWithHash Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp)
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) :=
  QueryImpl.withLogging fun r ↦ simulateQ schemeHashOverPermutation (S.sign sk r)

/-- **The RPM game**: the game with `H` Keccak-256 over the permutation, and an adversary that
also queries `π` and `π⁻¹`. -/
noncomputable def forgeryGameWithHash (S : SchemeWithHash Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
      OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ schemeHashOverPermutation (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
      loggedSigningOracleWithHash S sk) (main pk)).run
  let verified ← simulateQ schemeHashOverPermutation (S.verify pk forgery)
  return S.win log forgery && verified

end SufCma

end Common
