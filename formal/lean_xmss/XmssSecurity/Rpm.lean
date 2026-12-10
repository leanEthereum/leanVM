module

public import XmssSecurity.Proof.PackedShortBound
public import XmssSecurity.Proof.Bridge.Budget
public import Common.XmssCost
public import Common.TwoHash.AdvBudget
public import Common.TwoHash.KeptKey
public import Common.Transport
public import LeanXmss.Codec
public import LeanXmss.Vcv

/-! # Packed leanXMSS unforgeability in the random-permutation game

The independent-table hash game charges at most two digest units per direct call.
Verification costs at most 173 units on the range needed for the sharp bound. The separate seed and signing-key hybrids use their own query budgets.
-/

@[expose] public section
open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- Verification makes at most 103 hash calls, each charged two digest units. -/
def ownModelSlack : Nat := 2 * verifyHashCalls

theorem ownModelSlack_eq : ownModelSlack = 206 := by decide

end XmssSecurity

namespace XmssSecurity.Bridge
open Seeded

/-- At most `2^143 + 2^112` guesses of a 256-bit seed cost `2^31 + 1` units `2^-144`. -/
theorem guesses_le {n : Nat} (hn : n ≤ 2 ^ 143 + 2 ^ 112) :
    (n : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) ≤ ((2 ^ 31 + 1 : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) :=
  calc
    _ ≤ (((2 ^ 31 + 1) * 2 ^ 112 : Nat) : ℝ≥0∞) / ((2 ^ 144 * 2 ^ 112 : Nat) : ℝ≥0∞) :=
      ENNReal.div_le_div (by exact_mod_cast hn.trans (by norm_num)) (le_of_eq (by norm_num))
    _ = _ := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact ENNReal.mul_div_mul_right _ _ (by positivity) (ENNReal.natCast_ne_top _)

/-! ## The bound -/

/-- The constant of the bound at the adversary's own count: half the model's verifier charge plus the guesses of the secret key `S` and of
`SK.prf`, each at most `2^31 + 1` units `2^-144` (`guesses_le`). -/
def romAdversaryConstant : Nat := 2 ^ 31 + 104

theorem romAdversaryConstant_eq : 2 * romAdversaryConstant = ownModelSlack + 2 * (2 ^ 31 + 1) := by
  rw [ownModelSlack_eq]; rfl

/-- The one-hash game's whole budget at own count `q` and a request per leaf index. -/
def realGameCalls (q : Nat) : Nat :=
  keygenQueries + (q + LeanXmss.lifetime * realSignCalls) + realVerifyCalls

theorem realGameCalls_le (q : Nat) (hq : q < 2 ^ 143) : realGameCalls q ≤ 2 ^ 143 + 2 ^ 112 := by
  have h : keygenQueries + LeanXmss.lifetime * realSignCalls + realVerifyCalls < 2 ^ 112 := by
    norm_num [keygenQueries, realSignCalls, nodeQueries, realVerifyCalls, LeanXmss.lifetime,
      LeanXmss.logLifetime]
  simp only [realGameCalls]
  omega

theorem final_arithmetic (q Q : Nat) (hq : q < 2 ^ 143) (hQ : Q ≤ 2 ^ 143 + 2 ^ 112) :
    ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) +
      ((Q - keygenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) +
        ((q : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) ≤
      ((q + romAdversaryConstant : Nat) : ℝ≥0∞) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
  have hhalf : ((2 * (q + romAdversaryConstant) : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) =
      ((q + romAdversaryConstant : Nat) : ℝ≥0∞) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
    rw [show (2 ^ 144 : Nat) = 2 * 2 ^ 143 by norm_num, Nat.cast_mul, Nat.cast_mul]
    exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
  calc
    _ ≤ ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) +
        ((2 ^ 31 + 1 : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) +
          ((2 ^ 31 + 1 : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) :=
      add_le_add (add_le_add le_rfl (guesses_le (by omega))) (guesses_le (by omega))
    _ = ((2 * q + ownModelSlack + (2 ^ 31 + 1) + (2 ^ 31 + 1) : Nat) : ℝ≥0∞) /
        ((2 ^ 144 : Nat) : ℝ≥0∞) := by
      rw [← ENNReal.add_div, ← ENNReal.add_div]
      norm_cast
    _ = ((2 * (q + romAdversaryConstant) : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) := by
      rw [show 2 * q + ownModelSlack + (2 ^ 31 + 1) + (2 ^ 31 + 1) = 2 * (q + romAdversaryConstant) by
        have := romAdversaryConstant_eq
        omega]
    _ = _ := hhalf

/-- The adversary of the ROM game with both hashes. -/
abbrev Adversary2 := LeanXmss.PublicKeyFields → OracleComp (Common.TwoHash.World HashSig.HashOutput
  LeanXmss.ShakeOutput + LeanXmss.SigningOracleSpecFields) LeanXmss.ForgeryFields

/-- Transfer a digest-unit budget through both seed hybrids. -/
theorem leanXmss_security_of_clean (q units : Nat) (hq : q < 2 ^ 143) (main : Adversary2)
    (hadv : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q)
    (hsign : ∀ pk, IsQueryBoundP (main pk) Request2 LeanXmss.lifetime)
    (clean : OwnBound1 (ShakeBridge.adv1 main) q → Pr{let w ← cleanGame (ShakeBridge.adv1 main)}[w = true] ≤
      (units : ℝ≥0∞) / 2 ^ 144) :
    Pr{let r ← Common.TwoHash.romExperiment LeanXmss.cut
        LeanXmss.RandomPermutationModel.schemeWithHash main}[r.1 = true] ≤
      (units : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) +
        ((realGameCalls q - keygenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) +
        (q : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  have hQ := realGameCalls_le q hq
  set Q := realGameCalls q
  have hown := adv1_own main q hadv
  have hbound : SeededBudget (ShakeBridge.adv1 main) Q :=
    seededBudget (ShakeBridge.adv1 main) q LeanXmss.lifetime hown
      (adv1_requests main LeanXmss.lifetime hsign)
  have hshake : ∀ pk, IsQueryBoundP (main pk) (ShakeBridge.OnW ShakeBridge.AdvShake) q :=
    fun pk => (hadv pk).of_imp fun t ht => by
      rcases t with (_ | _ | _) | _ <;> simp_all [ShakeBridge.OnW, ShakeBridge.AdvShake]
  have hguess : (q : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ =
      ((q : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := (div_eq_mul_inv _ _).symm
  calc _ ≤ _ := ShakeBridge.real_le_game1 main q hshake
    _ ≤ Pr{let x ← cleanGame (ShakeBridge.adv1 main)}[x = true] +
        ((Q - keygenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) +
          ((q : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
      rw [← hguess]
      exact add_le_add (game1_le_clean (ShakeBridge.adv1 main) Q (by omega) hbound) le_rfl
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply add_le_add _ le_rfl
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using clean hown

/-- The two seed-guess losses at the caller's actual budget, before rounding. -/
theorem leanXmss_security_terms (q : Nat) (hq : q < 2 ^ 143) (main : Adversary2)
    (hadv : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q)
    (hsign : ∀ pk, IsQueryBoundP (main pk) Request2 LeanXmss.lifetime) :
    Pr{let r ← Common.TwoHash.romExperiment LeanXmss.cut
        LeanXmss.RandomPermutationModel.schemeWithHash main}[r.1 = true] ≤
      ((2 * q + ownModelSlack : Nat) : ℝ≥0∞) / ((2 ^ 144 : Nat) : ℝ≥0∞) +
        ((realGameCalls q - keygenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) +
        (q : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  apply leanXmss_security_of_clean q _ hq main hadv hsign
  intro budget
  simpa only [ownModelSlack_eq, Nat.mul_add, Nat.reduceMul] using
    PackedAccounting.cleanGame_short_bound _ q budget

theorem leanXmss_security_lt (q : Nat) (hq : q < 2 ^ 143) (main : Adversary2)
    (hadv : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q)
    (hsign : ∀ pk, IsQueryBoundP (main pk) Request2 LeanXmss.lifetime) :
    Pr{let r ← Common.TwoHash.romExperiment LeanXmss.cut
        LeanXmss.RandomPermutationModel.schemeWithHash main}[r.1 = true] ≤
      ((q + romAdversaryConstant : Nat) : ℝ≥0∞) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
  exact (leanXmss_security_terms q hq main hadv hsign).trans
    (final_arithmetic q _ hq (realGameCalls_le q hq))

/-- The published slack, `2^32 - 1`: room above the proof's `2^31 + 104`, so that the slack plus the
sponge's one unit in the random-permutation model is `2^32` (`LeanXmss.RandomPermutationModel.securitySlack`). -/
def romAdversarySlack : Nat := 2 ^ 32 - 1

/-- **leanXMSS at the adversary's own hash calls**, of either hash, for every own count `q`. -/
theorem leanXmss_security (q : Nat) (main : Adversary2)
    (hadv : ∀ pk, IsQueryBoundP (main pk) OwnQuery2 q)
    (hsign : ∀ pk, IsQueryBoundP (main pk) Request2 LeanXmss.lifetime) :
    Pr{let r ← Common.TwoHash.romExperiment LeanXmss.cut
        LeanXmss.RandomPermutationModel.schemeWithHash main}[r.1 = true] ≤
      ((q : ℝ≥0∞) + romAdversarySlack) / ((2 ^ 143 : Nat) : ℝ≥0∞) := by
  by_cases hq : q < 2 ^ 143
  · refine (leanXmss_security_lt q hq main hadv hsign).trans (ENNReal.div_le_div ?_ le_rfl)
    rw [Nat.cast_add]
    exact add_le_add le_rfl (by simp only [romAdversaryConstant, romAdversarySlack]; norm_num)
  · calc
      _ ≤ 1 := prEvent_le_one _
      _ = ((2 ^ 143 : Nat) : ℝ≥0∞) / ((2 ^ 143 : Nat) : ℝ≥0∞) :=
        (ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top _)).symm
      _ ≤ _ := ENNReal.div_le_div ((Nat.cast_le.2 (Nat.le_of_not_gt hq)).trans le_self_add) le_rfl

end XmssSecurity.Bridge
end

@[expose] public section

/-!
## leanXMSS in the random-permutation model

The ROM theorem at the adversary's own count (`Bridge.leanXmss_security`) is
`Common.TwoHash.RomBoundAdv` for the scheme with both hashes (`romBoundAdv`), passes to the secret
key `S` kept (`romBoundAdvFromSeed`), and moves to the random-permutation model by
`Common.TwoHash.stronglyUnforgeable_of_romBoundAdv`, whose indifferentiability term the worst-case
costs of key generation, the signer and the verifier (`Common.XmssCost`) keep below one unit
`2^-143`. The scheme in VCVio's game, on bytes, is the two-hash scheme over `π` through the codecs
(`LeanXmss.RandomPermutationModel.leanXmssStronglyUnforgeable_of_overPermutation`).
-/
open OracleComp OracleSpec ENNReal Common Common.SufCma

namespace LeanXmss

/-- A byte forgery as the proofs' game's: its signature's fields. -/
def Forgery.fields (forgery : Forgery) : ForgeryFields :=
  ⟨forgery.message, forgery.signature.fields⟩

namespace RandomPermutationModel

/-- **The same winning condition**, the log's answers written as bytes. -/
theorem win_eq (log : QueryLog SigningOracleSpecFields) (forgery : Forgery) :
    sufCmaSchemeVcv.winningCondition
        (Transport.mapLog (Option.map SignatureFields.toSignature) log) forgery =
      schemeOverPermutation.winningCondition log forgery.fields := by
  simp only [sufCmaSchemeVcv, schemeOverPermutation, Common.TwoHash.SchemeWithTwoHashes.overPermutation,
    schemeWithHashFromSeed, Common.TwoHash.KeptKey.scheme, schemeWithHash, Forgery.fields,
    Transport.signerReturnedForgery_mapLog (φ := SignatureFields.toSignature)
      SignatureFields.toSignature_fields Signature.fields_toSignature]
  simp only [SigningTranscript.NoLeafIndexReusedVcv, SigningTranscript.NoLeafIndexReusedFields,
    Transport.mapLog, List.map_map, Function.comp_def]

/-- **leanXMSS in the random-permutation model, from the two-hash scheme over `π`**: the
statement's game is the two-hash scheme's against the adversary read through the codecs, which
makes the same queries. -/
theorem forgery_probability_le_of_fields (q : Nat) (bound : ℝ≥0∞)
    (h : ∀ main, (∀ pk, QueryCostAtMost (main pk) adversaryPermutationCost q) →
      (∀ pk, QueryCostAtMost (main pk) signingRequestCost lifetime) →
      Pr{let r ← runWithRandomPermutation (forgeryGame schemeOverPermutation main)}[r = true] ≤ bound)
    (main : PublicKey → OracleComp (RandomPermutationOracles + SigningOracleSpec) Forgery)
    (hq : ∀ pk, QueryCostAtMost (main pk) adversaryPermutationCost q)
    (hn : ∀ pk, QueryCostAtMost (main pk) signingRequestCost lifetime) :
    Pr{let r ← runWithRandomPermutation (forgeryGame sufCmaSchemeVcv main)}[r = true] ≤ bound := by
  have hgame := Transport.forgeryGame_eq_of_scheme schemeOverPermutation sufCmaSchemeVcv id
    LeanXmss.PublicKeyFields.toPublicKey id (Option.map SignatureFields.toSignature)
    Forgery.fields (id_map _).symm
    (fun secretKey ↦ by
      rw [overPermutation_generateKeys]
      simp only [sufCmaSchemeVcv, KeyGenerationAndSigning.keygen, Functor.map_map, id])
    (fun secretKey request ↦ by
      simp only [sufCmaSchemeVcv, id]
      exact congrArg (Option.map SignatureFields.toSignature <$> ·)
        (overPermutation_sign secretKey request).symm)
    (fun publicKey forgery ↦ (Verification.verify_toPublicKey queryPermutation publicKey
      forgery.message forgery.signature).trans
      (overPermutation_verify publicKey forgery.fields).symm)
    win_eq main
  have key := h
    (Transport.mapAdversary LeanXmss.PublicKeyFields.toPublicKey
      (Option.map SignatureFields.toSignature) Forgery.fields main)
    (fun pk ↦ Transport.mapAdversary_cost _ _ Forgery.fields main _ pk (hq _))
    (fun pk ↦ Transport.mapAdversary_cost _ _ Forgery.fields main _ pk (hn _))
  rw [← hgame] at key
  exact key

theorem leanXmssStronglyUnforgeable_of_overPermutation
    (h : StronglyUnforgeable schemeOverPermutation lifetime securitySlack 143) :
    LeanXmssStronglyUnforgeableVcv := by
  intro q main hq hn
  exact forgery_probability_le_of_fields q _ (h q) main hq hn

end RandomPermutationModel

end LeanXmss

namespace XmssSecurity

/- A weight bound of a concrete game must not be unfolded: it recurses through the whole game. -/
attribute [local irreducible] QueryCostAtMost

open Common.TwoHash

/-- **The ROM theorem at the adversary's own count, in the form of
`Common.TwoHash.RomBoundAdv`.** -/
theorem romBoundAdv : RomBoundAdv LeanXmss.cut LeanXmss.RandomPermutationModel.schemeWithHash 143
    Bridge.romAdversarySlack LeanXmss.lifetime := by
  intro q main hq hr
  exact Bridge.leanXmss_security q main
    (fun pk ↦ isQueryBoundP_of_costAtMost _ Common.TwoHash.advHashCalls
      (by rintro ((_ | _ | _) | _) <;> rfl) (hq pk))
    (fun pk ↦ isQueryBoundP_of_costAtMost _ Common.TwoHash.requestCalls
      (by rintro (_ | _) <;> rfl) (hr pk))

/-- A computation of the two hashes, answered by the random oracles, flips no coin. -/
theorem noCoins_hashW {α : Type} (X : OracleComp LeanXmss.TwoHash α) :
    Common.NoCoins (simulateQ (hashW LeanXmss.cut) X :
      OracleComp (World HashSig.HashOutput LeanXmss.ShakeOutput) α) := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using Common.noCoins_pure (hs := RoSpec HashSig.HashOutput LeanXmss.ShakeOutput) a
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    rcases t with m | ⟨m, read⟩
    · exact (Common.noCoins_hq_bind (hs := RoSpec HashSig.HashOutput LeanXmss.ShakeOutput)
        (.inl m) _).mpr ih
    · change Common.NoCoins ((LeanXmss.cut read <$> (liftM ((World HashSig.HashOutput
          LeanXmss.ShakeOutput).query (.inr (.inr m))) : OracleComp _ LeanXmss.ShakeOutput)) >>=
            fun u ↦ simulateQ (hashW LeanXmss.cut) (k u))
      rw [bind_map_left]
      exact (Common.noCoins_hq_bind (hs := RoSpec HashSig.HashOutput LeanXmss.ShakeOutput)
        (.inr m) _).mpr fun u ↦ ih _

/-- leanXMSS's signer derives `P`, `SK.prf` and the root again from the secret key `S`: in the
random-oracle model, after key generation's derivation, cache hits that return them. -/
theorem keptKey_reruns : LeanXmss.RandomPermutationModel.keptKey.Reruns LeanXmss.cut :=
  fun _ c _ hz c' hc' ↦ Common.run_rerun _ (noCoins_hashW _) c hz c' hc'

/-- The ROM theorem at the adversary's own count for the statement's secret key `S`, whose signer
derives `P`, `SK.prf` and the root again at each signature. -/
theorem romBoundAdvFromSeed : RomBoundAdv LeanXmss.cut
    LeanXmss.RandomPermutationModel.schemeWithHashFromSeed 143 Bridge.romAdversarySlack
      LeanXmss.lifetime :=
  LeanXmss.RandomPermutationModel.keptKey.romBoundAdv LeanXmss.cut keptKey_reruns romBoundAdv

/-- How leanXMSS's SHAKE256 calls read its long answer: the first `len k` bytes of the
`18 * 72`-byte answer, within ten blocks of `136` bytes. -/
def xofReading : XofReading LeanXmss.ShakeOutput LeanXmss.ShakeRead 136 10 (18 * LeanXmss.chainCount) where
  e₂ := Equiv.refl _
  len := LeanXmss.ShakeRead.bytes
  cut := LeanXmss.cut
  rd := LeanXmss.shakeOutputOf
  len_le k := by cases k <;> simp [LeanXmss.ShakeRead.bytes, LeanXmss.prfKeyByteCount, LeanXmss.chainCount]
  le_blocks := by simp [LeanXmss.chainCount]
  rate_pos := by norm_num
  long_pos := by simp [LeanXmss.chainCount]
  cut_eq _ _ := rfl

/-- **leanXMSS in the random-permutation model, in VCVio**: an adversary that itself makes at most
`q` calls of `π` and `π⁻¹` and at most `lifetime` signing requests forges with probability at most
`(q + 2^32) / 2^143`. The scheme is the two-hash scheme over `π` through the codecs, whose key
generation, signer and verifier make at most `Common.XmssCost.keygenCost`, `signCost` and
`verifyCost` permutation calls. -/
theorem leanXmss_rpm_security_vcv :
    LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeableVcv := by
  apply LeanXmss.RandomPermutationModel.leanXmssStronglyUnforgeable_of_overPermutation
  exact stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec xofReading
    LeanXmss.RandomPermutationModel.schemeWithHashFromSeed (by norm_num) romBoundAdvFromSeed
    (fun seed ↦ by
      change QueryCostAtMost (LeanXmss.RandomPermutationModel.schemeOverPermutation.generateKeys seed) _ _
      rw [LeanXmss.RandomPermutationModel.overPermutation_generateKeys]
      exact isWeightBound_map _ (Common.XmssCost.KeyGenerationAndSigning.keygenFields_cost seed))
    (fun sk r ↦ by
      change QueryCostAtMost (LeanXmss.RandomPermutationModel.schemeOverPermutation.sign sk r) _ _
      rw [LeanXmss.RandomPermutationModel.overPermutation_sign]
      exact Common.XmssCost.KeyGenerationAndSigning.signFields_cost sk r.leafIndex r.message)
    (fun pk f ↦ by
      change QueryCostAtMost (LeanXmss.RandomPermutationModel.schemeOverPermutation.verify pk f) _ _
      rw [LeanXmss.RandomPermutationModel.overPermutation_verify]
      exact Common.XmssCost.Verification.verifyFields_cost pk f.message f.signature)
    Common.XmssCost.total_le

end XmssSecurity
