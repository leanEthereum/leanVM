module

public import XmssSecurity.PrunedExterior
import XmssSecurity.SigningRequests
import all XmssSecurity.PrunedRange
import all Statement.LeanXmss

/-! # Out-of-range strong forgery with arbitrary signing queries -/

public section
namespace LeanXmss.Pruned

open Common OracleComp OracleSpec

private abbrev Adv := Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery
private abbrev Event := Rpm.SufCma.SigningLog SigningRequest (Option Signature) → Forgery → Bool

/-- The range-key SUF-CMA winning condition with the further requirement that the
submitted signature encodes a leaf outside the key's range. -/
def exteriorForgery (r : LeafRange) :
    Rpm.SufCma.SigningLog SigningRequest (Option Signature) → Forgery → Bool := fun log f =>
  (scheme r).winningCondition log f && outsideRange r f

private theorem read_event (r : LeafRange) (event : Event) (a : Adv) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
        { scheme r with winningCondition := event } a)) (· = true)) =
      Pr{let b ← Common.runWithRandomPermutation (Common.SufCma.forgeryGame
        { schemeVcv r with winningCondition := fun log f => event (log.map Rpm.SufCma.logEntry) f }
        fun pk => Rpm.SufCma.adversaryToOracleComp (a pk))}[b = true] := by
  rw [Rpm.Pr_run]
  exact (game_evalDistEq_for_event r event a).prEvent_eq _

/-- An out-of-range SUF-CMA forgery under a single packed range key needs no hypothesis
on the number of signing requests. Every winning transcript uses distinct signing leaves.
The sponge comparison therefore charges at most a lifetime's worth of honest signing. -/
theorem exterior_forgery_bound (r : LeafRange)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    let Q := Common.XmssCost.KeyGenerationAndSigning.keygenCost +
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * lifetime) + Common.XmssCost.Verification.verifyCost
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
      { scheme r with winningCondition := exteriorForgery r } a)) (· = true) ≤
      ((q+33 : Nat) : Rat)/2^144 + (Q : Rat)^2/2^509 := by
  intro Q
  let event := exteriorForgery r
  let weakened : Event := fun _ => outsideRange r
  let liftEvent := fun (E : Event) (log : QueryLog SigningOracleSpec) f => E (log.map Rpm.SufCma.logEntry) f
  have loses (log : QueryLog SigningOracleSpec) (f : Forgery) (h : lifetime < log.length) :
      liftEvent event log f = false := by
    have reused : ¬ SigningTranscript.NoLeafIndexReused (log.map Rpm.SufCma.logEntry) := by
      intro hn
      have bound := hn.length_le_card
      simp only [List.length_map, Fintype.card_fin] at bound
      omega
    change (decide (SigningTranscript.NoLeafIndexReused (log.map Rpm.SufCma.logEntry) ∧
      ¬Rpm.SufCma.SignerReturnedForgery SigningRequest.message (log.map Rpm.SufCma.logEntry) f.message f.signature) && outsideRange r f) = false
    simp [reused]
  obtain ⟨b,bd,br,keep⟩ := RequestLimit.exists_capped_for_event
    { scheme r with winningCondition := event } { schemeVcv r with winningCondition := liftEvent event }
    (read_event r event) loses a q direct
  apply keep.trans (le_trans _ (exterior_bound r b q lifetime bd br))
  apply (Rat.cast_le (K := ℝ)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (Rpm.Pr_nonneg _ _))).mp
  rw [read_event r event, read_event r weakened]
  apply RequestLimit.forgeryGame_event_mono (schemeVcv r) (liftEvent event) (liftEvent weakened)
  intro log f win
  exact (Bool.and_eq_true_iff.mp win).2

/-- info: 'LeanXmss.Pruned.exterior_forgery_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exterior_forgery_bound

end LeanXmss.Pruned
end
