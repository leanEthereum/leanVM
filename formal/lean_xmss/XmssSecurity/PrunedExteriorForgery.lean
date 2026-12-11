module

public import XmssSecurity.PrunedExterior
import XmssSecurity.SigningRequests
import Statement.LeanXmss

/-! # Strong forgery for a range key with arbitrary signing queries -/

public section
namespace LeanXmss.Pruned

open Common OracleComp OracleSpec HashSig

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

private theorem cap_forgery (r : LeafRange) (eligible : Forgery → Bool) (a : Adv) (q : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    let event : Event := fun log f => (scheme r).winningCondition log f && eligible f
    ∃ b : Adv, (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) ∧
      (∀ pk, (b pk).QueryCostAtMost Rpm.SufCma.signingRequestCost lifetime) ∧
      Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame { scheme r with winningCondition := event } a))
          (· = true) ≤
        Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame { scheme r with winningCondition := event } b))
            (· = true) := by
  intro event
  let liftEvent := fun (E : Event)
      (log : QueryLog SigningOracleSpec) f => E (log.map Rpm.SufCma.logEntry) f
  have loses (log : QueryLog SigningOracleSpec) (f : Forgery) (h : lifetime < log.length) :
      liftEvent event log f = false := by
    have reused : ¬ SigningTranscript.NoLeafIndexReused (log.map Rpm.SufCma.logEntry) :=
      RequestLimit.reused_of_lifetime_lt _ _ (by simpa only [List.length_map] using h)
    change (decide (SigningTranscript.NoLeafIndexReused (log.map Rpm.SufCma.logEntry) ∧
      ¬Rpm.SufCma.SignerReturnedForgery SigningRequest.message
          (log.map Rpm.SufCma.logEntry) f.message f.signature) && eligible f) = false
    simp [reused]
  exact RequestLimit.exists_capped_for_event
    { scheme r with winningCondition := event }
        { schemeVcv r with winningCondition := liftEvent event }
    (read_event r event) loses a q direct

/-- Strong forgery on any chosen subset of submissions reduces to the corresponding
game in the two-hash model with additive loss `Q^2/2^509`. The permutation adversary has a
direct-query budget `q`. The total `Q` includes key generation, a lifetime of signing, those direct
calls and verification. -/
theorem range_forgery_le_rom (r : LeafRange) (eligible : Forgery → Bool)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    let event := fun log f => (scheme r).winningCondition log f && eligible f
    let Q := Common.XmssCost.KeyGenerationAndSigning.keygenCost +
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * lifetime) +
          Common.XmssCost.Verification.verifyCost
    ∃ ideal : PublicKey → OracleComp (Common.TwoHash.World HashOutput ShakeOutput +
        SigningOracleSpec) Forgery,
      (∀ pk, QueryCostAtMost (ideal pk) Common.TwoHash.advHashCalls q) ∧
      ENNReal.ofReal (Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
        { scheme r with winningCondition := event } a)) (· = true)) ≤
        Pr{let z ← (Common.TwoHash.romExperiment cut
          (twoHashScheme r (fun log f => event (log.map Rpm.SufCma.logEntry) f)) ideal)}[z.1 =
              true] +
          (Q : ENNReal)^2 / 2^509 := by
  intro event Q
  obtain ⟨b,bd,br,keep⟩ := cap_forgery r eligible a q direct
  refine ⟨_, ?_, (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr keep)).trans
    (verified_event_le_rom r event b q lifetime bd br)⟩
  intro pk
  apply Common.TwoHash.romAdvOf_advHashCalls
  rw [← Rpm.SufCma.queryCostAtMost_adversary_iff, ← Rpm.SufCma.adversaryPermutationCost_eq]
  exact bd pk

/-- For one range key and at most `q` direct forward or inverse permutation queries, the
probability of a strong forgery outside the range is at most `(q+33)/2^144 + Q^2/2^509`.
Here `Q` includes key generation, a lifetime of signing, verification, and direct queries.
The adversary may make arbitrarily many signing requests. -/
theorem exterior_forgery_bound (r : LeafRange)
    (a : Rpm.SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery) (q : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    let Q := Common.XmssCost.KeyGenerationAndSigning.keygenCost +
      (q + Common.XmssCost.KeyGenerationAndSigning.signCost * lifetime) +
          Common.XmssCost.Verification.verifyCost
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame
      { scheme r with winningCondition := exteriorForgery r } a)) (· = true) ≤
      ((q+33 : Nat) : Rat)/2^144 + (Q : Rat)^2/2^509 := by
  intro Q
  let event := exteriorForgery r
  let weakened : Event := fun _ => outsideRange r
  let liftEvent := fun (E : Event)
      (log : QueryLog SigningOracleSpec) f => E (log.map Rpm.SufCma.logEntry) f
  obtain ⟨b,bd,br,keep⟩ := cap_forgery r (outsideRange r) a q direct
  apply keep.trans (le_trans _ (exterior_bound r b q lifetime bd br))
  apply (Rat.cast_le (K := ℝ)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (Rpm.Pr_nonneg _ _))).mp
  rw [read_event r (fun log f => (scheme r).winningCondition log f && outsideRange r f),
      read_event r weakened]
  apply RequestLimit.forgeryGame_event_mono (schemeVcv r) (liftEvent event) (liftEvent weakened)
  intro log f win
  exact (Bool.and_eq_true_iff.mp win).2

/-- info: 'LeanXmss.Pruned.exterior_forgery_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exterior_forgery_bound

end LeanXmss.Pruned
end
