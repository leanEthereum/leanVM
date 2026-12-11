module

public import XmssSecurity.PrunedRange
import all XmssSecurity.PrunedRange
import XmssSecurity.Natural

/-! # The byte-level range-key forgery game in VCVio -/

public section
namespace LeanXmss.Pruned

open OracleComp OracleSpec HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open RandomPermutationModel

/-- The range key uses the packed verification rule and signing transcript of the full key. -/
@[expose] noncomputable def schemeVcv (r : LeafRange) :
    Common.SufCma.Scheme SecretKey PublicKey SecretKey SigningRequest (Option Signature) Forgery :=
  { sufCmaSchemeVcv with
    generateKeys := fun sk ↦ (·, sk) <$> prunedKeygen Common.queryPermutation sk r.first r.last
    sign := fun sk req ↦ prunedSign Common.queryPermutation sk r.first r.last req.leafIndex req.message }

open Rpm

private theorem rangeKeys_read (sk : SecretKey) (r : LeafRange) :
    toOracleComp (deriveRangeKeys Rpm.queryPermutation sk r.first r.last) =
      deriveRangeKeys Common.queryPermutation sk r.first r.last := by
  simp only [deriveRangeKeys, toOracleComp_bind, toOracleComp_pure,
    shake256_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind,
    toOracleComp_queryPermutation]

private theorem surrogate_read (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    toOracleComp (surrogate Rpm.queryPermutation p sk l j) =
      surrogate Common.queryPermutation p sk l j := by
  change @toOracleComp (BitVec (8 * 18)) _ = _
  unfold surrogate
  rw [toOracleComp_bind]
  simp only [toOracleComp_pure,
    shake256_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind,
    toOracleComp_queryPermutation]

private theorem node_read (p : PublicParameter) (sk : SecretKey) (r : LeafRange) (l j : Nat) :
    toOracleComp (prunedNode Rpm.queryPermutation p sk r.first r.last l j) =
      prunedNode Common.queryPermutation p sk r.first r.last l j := by
  induction l generalizing j with
  | zero =>
    simp only [prunedNode]
    split
    · simp only [leafNode, toOracleComp_bind,
        oneTimePublicKey_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind,
        leafHash_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind,
        toOracleComp_queryPermutation]
    · exact surrogate_read ..
  | succ l ih =>
    simp only [prunedNode]
    split
    · simp only [toOracleComp_bind, ih, tweakableHash,
        th_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind,
        toOracleComp_queryPermutation]
    · exact surrogate_read ..

private theorem keys_read (r : LeafRange) (sk : SecretKey) :
    toOracleComp ((scheme r).generateKeys sk) = (schemeVcv r).generateKeys sk := by
  simp only [scheme, schemeVcv, prunedKeygen, prunedKeygenFields, toOracleComp_map, toOracleComp_bind,
    toOracleComp_pure, rangeKeys_read, node_read]

private theorem sign_read (r : LeafRange) (sk : SecretKey) (req : SigningRequest) :
    toOracleComp ((scheme r).sign sk req) = (schemeVcv r).sign sk req := by
  simp only [scheme, schemeVcv, prunedSign, toOracleComp_map, prunedSignFields]
  split
  · simp only [toOracleComp_bind, rangeKeys_read, node_read, prunedSignWithKeys,
      otsSign_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind,
      toOracleComp_queryPermutation]
    refine congrArg _ (bind_congr fun keys ↦ bind_congr fun root ↦ bind_congr fun o ↦ ?_)
    split
    · simp only [prunedPath, toOracleComp_bind, toOracleComp_pure,
        sequenceFin_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind, node_read]
    · exact toOracleComp_pure _
  · rfl

/-- Interpreting the byte game preserves its sequence of queries. Its seed sampler here
is the statement's sampler interpreted in VCVio. -/
theorem game_read (r : LeafRange)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) :
    toOracleComp (Rpm.SufCma.forgeryGame (scheme r) a) = Common.SufCma.forgeryGame
      { schemeVcv r with sampleSeed := (scheme r).sampleSeed.toProbComp }
      fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk) :=
  Rpm.SufCma.toOracleComp_forgeryGame _ _ (keys_read r) (sign_read r)
    toOracleComp_verify sufCmaScheme_winningCondition a

/-- The shared-permutation interpretation also preserves events that distinguish the
submitted leaf, with failed requests present in the transcript in both models. -/
theorem game_evalDistEq_for_event (r : LeafRange)
    (event : Rpm.SufCma.SigningLog SigningRequest (Option Signature) → Forgery → Bool)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) :
    Common.runWithRandomPermutation (toOracleComp
      (Rpm.SufCma.forgeryGame { scheme r with winningCondition := event } a)) =ᵈ
      Common.runWithRandomPermutation (Common.SufCma.forgeryGame
        { schemeVcv r with winningCondition := fun log f ↦ event (log.map Rpm.SufCma.logEntry) f }
        fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)) :=
  Rpm.SufCma.run_forgeryGame_evalDistEq { scheme r with winningCondition := event }
    { schemeVcv r with winningCondition := fun log f ↦ event (log.map Rpm.SufCma.logEntry) f }
    toProbComp_sampleSecretKey (keys_read r) (sign_read r) toOracleComp_verify (fun _ _ ↦ rfl) a

/-- Running the range-key game of the byte specification gives the same distribution as
its VCVio interpretation, for every interactive caller, including inverse queries. -/
theorem game_evalDistEq (r : LeafRange)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) :
    Common.runWithRandomPermutation (toOracleComp (Rpm.SufCma.forgeryGame (scheme r) a)) =ᵈ
      Common.runWithRandomPermutation (Common.SufCma.forgeryGame (schemeVcv r)
        fun pk ↦ Rpm.SufCma.adversaryToOracleComp (a pk)) :=
  Rpm.SufCma.run_forgeryGame_evalDistEq _ _ toProbComp_sampleSecretKey (keys_read r) (sign_read r)
    toOracleComp_verify sufCmaScheme_winningCondition a

end LeanXmss.Pruned
end
