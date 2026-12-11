module

public import XmssSecurity.PrunedRange
import XmssSecurity.Natural

/-! # The byte-level range-key forgery game in VCVio

The interpretation preserves the probability of each transcript event on the shared permutation.
-/

public section
namespace LeanXmss.Pruned

open OracleComp OracleSpec HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open RandomPermutationModel

/-- The range key uses the packed verification rule and signing transcript of the full key. -/
@[expose] noncomputable def schemeVcv (r : LeafRange) :
    Common.SufCma.Scheme SecretKey PublicKey SecretKey SigningRequest (Option Signature) Forgery :=
  { sufCmaSchemeVcv with
    generateKeys := fun sk ↦ (·, sk) <$> prunedKeygen Common.queryPermutation sk r.first r.last
    sign := fun sk req ↦ prunedSign Common.queryPermutation sk r.first r.last req.leafIndex
        req.message }

open Rpm

section Natural

open LeanVM.Semantics (KeccakState)

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (x : α), φ (pure x) = pure x)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun v ↦ φ (f v))
  (π : KeccakState → m KeccakState)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
private theorem deriveRangeKeys_natural (sk : SecretKey) (r : LeafRange) :
    φ (deriveRangeKeys π sk r.first r.last) =
        deriveRangeKeys (fun x ↦ φ (π x)) sk r.first r.last := by
  simp only [deriveRangeKeys, hbind, hpure, shake256_natural φ hpure hbind]

/-- Interpreting the range tree commutes with its leaf, parent and surrogate operations. -/
theorem prunedNode_natural (r : LeafRange) (p : PublicParameter) (sk : SecretKey) (l j : Nat) :
    φ (prunedNode π p sk r.first r.last l j) =
      prunedNode (fun x ↦ φ (π x)) p sk r.first r.last l j := by
  apply rangeTree_map _ (fun _ _ => hbind ..)
  · intro j
    simp only [leafNode, hbind, oneTimePublicKey_natural φ hpure hbind,
        leafHash_natural φ hpure hbind]
  · intro l j x y
    simp only [tweakableHash, th_natural φ hpure hbind]
  · intro l j
    change @φ (BitVec (8 * 18)) _ = _
    unfold surrogate
    rw [hbind]
    simp only [hpure, shake256_natural φ hpure hbind]

/-- The serialized range public key commutes with any interpretation preserving pure and bind. -/
theorem prunedKeygen_natural (r : LeafRange) (sk : SecretKey) :
    φ (prunedKeygen π sk r.first r.last) =
      prunedKeygen (fun x ↦ φ (π x)) sk r.first r.last := by
  simp only [prunedKeygen, prunedKeygenFields, map_natural φ hpure hbind, hbind, hpure,
    deriveRangeKeys_natural φ hpure hbind π sk r, prunedNode_natural φ hpure hbind π r]

/-- Interpreting the range signer preserves its failure and its returned signature bytes. -/
theorem prunedSign_natural (r : LeafRange) (sk : SecretKey) (req : SigningRequest) :
    φ (prunedSign π sk r.first r.last req.leafIndex req.message) =
      prunedSign (fun x ↦ φ (π x)) sk r.first r.last req.leafIndex req.message := by
  simp only [prunedSign, prunedSignFields, map_natural φ hpure hbind]
  split
  · simp only [hbind, deriveRangeKeys_natural φ hpure hbind π sk r,
      prunedNode_natural φ hpure hbind π r, prunedSignWithKeys, otsSign_natural φ hpure hbind]
    refine congrArg _ (bind_congr fun keys ↦ bind_congr fun root ↦ bind_congr fun ots ↦ ?_)
    split
    · simp only [prunedPath, hbind, hpure, sequenceFin_natural φ hpure hbind,
        prunedNode_natural φ hpure hbind π r]
    · exact hpure _
  · rw [hpure]

end Natural

private theorem keys_read (r : LeafRange) (sk : SecretKey) :
    toOracleComp ((scheme r).generateKeys sk) = (schemeVcv r).generateKeys sk := by
  simp only [scheme, schemeVcv, toOracleComp_map,
    prunedKeygen_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind _ r,
    toOracleComp_queryPermutation]

private theorem sign_read (r : LeafRange) (sk : SecretKey) (req : SigningRequest) :
    toOracleComp ((scheme r).sign sk req) = (schemeVcv r).sign sk req := by
  simpa only [scheme, schemeVcv, toOracleComp_queryPermutation] using
    prunedSign_natural (fun x ↦ toOracleComp x) toOracleComp_pure toOracleComp_bind
      Rpm.queryPermutation r sk req

/-- For every event on the signing log and submission, the byte game and its VCVio
interpretation have the same distribution under a shared random permutation. -/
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

end LeanXmss.Pruned
end
