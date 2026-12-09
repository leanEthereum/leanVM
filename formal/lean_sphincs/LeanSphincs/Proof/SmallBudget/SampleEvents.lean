module

public import LeanSphincs.Proof.SmallBudget.Contact.Bound
public import LeanSphincs.Proof.Classification.RefinedOutcome
public import LeanSphincs.Proof.CoverPotential.FairCoin

@[expose] public section

/-! The events of one sample of the small-budget route: a correct guess or the refined bad event of a valid
finished run is a payoff event of the linear potential, the event A4, or a cover (`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-! ### The pointwise split of the refined bad event -/

section Pointwise

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
  (known : Knowledge Coordinate)
  (hk : known ∈ support (exposeR (aboveList prepared.1)
    (knownOf fixed)))
  (ρ : ℝ) (adversary : Adversary) (q : ℕ)

include hprepared hk in
theorem small_pointwiseF (out : Run HashInput Coordinate HiddenBridge.Outcome × State)
    (hout : out ∈ support (interp (targetingA keyOutput fixed highs remaining prepared.1) prepared.2
      (sampleModel keyOutput highs remaining)
      (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
        (internalize adversary)) q (DebtState.start prepared.2 known)))
    (T : Coordinate → Digest) (hTe : tableExtending out.2.known T = T)
    (h : CorrectGuess T out.2 ∨ badAValid keyOutput fixed highs remaining prepared.1 T
      (((out.1.1, out.1.2.1), out.1.2.2.1), out.2.cache)) :
    payoffA keyOutput fixed highs remaining prepared known ρ T out.2 = 1 ∨
      (∃ outcome, out.1.1 = some outcome ∧ SigningTranscript.Valid outcome.2.1 ∧
        A4ev (ctxA keyOutput fixed highs remaining prepared known ρ)
          (sampleData keyOutput fixed highs remaining).root T out.2 outcome out.1.2.1) ∨
      finalValue (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
        (targetingA keyOutput fixed highs remaining prepared.1) prepared.2 [] out = 1 := by
  set K := ctxA keyOutput fixed highs remaining prepared known ρ with hK
  have hinv := inv_final keyOutput fixed highs remaining prepared known ρ hk
    (targetingA keyOutput fixed highs remaining prepared.1) _ q out hout
  have hfix := knownOf_extending_final (keyOutput := keyOutput) (fixed := fixed) (highs := highs)
    (remaining := remaining) (prepared := prepared) (known := known) hk (tg := targetingA keyOutput fixed highs remaining prepared.1)
    (comp := costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
      (internalize adversary)) (total := q) out hout T hTe
  have hpay : Hit K.tg prepared.2 T out.2 → payoffA keyOutput fixed highs remaining prepared known ρ T out.2 = 1 := by
    intro hh
    unfold payoffA Ctx.payoff
    exact ite_eq_left (Or.inl hh)
  rcases h with hg | ⟨hbad, outcome, hres, hvalid⟩
  · exact Or.inl (hpay (hit_of_correctGuess keyOutput fixed highs remaining prepared known ρ out.2 T hTe hg))
  · rcases badA_split keyOutput fixed highs remaining prepared hprepared known ρ out.2 hinv T hTe hfix
      out.1.1 out.1.2.1 out.1.2.2.1 hbad with hp | ⟨index, c, sp, hrev, hrec⟩ | hpair | ⟨outcome', hres', hnear | hcov⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨outcome, hres, hvalid, Or.inl ⟨index, c, sp, hrev, hrec⟩⟩)
    · exact Or.inr (Or.inl ⟨outcome, hres, hvalid, Or.inr (Or.inr hpair)⟩)
    · exact Or.inr (Or.inl ⟨outcome', hres', hnear.1, Or.inr (Or.inl hnear)⟩)
    · by_cases hreal : Realized K.tg prepared.2 out.2
      · exact Or.inl (hpay (Or.inl hreal))
      · refine Or.inr (Or.inr ?_)
        unfold finalValue
        rw [hres']
        simp only [Option.elim, List.nil_append]
        exact ite_eq_left ⟨hcov, hreal⟩

end Pointwise

/-! ### Helpers -/

section Helpers

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

theorem targetingA_msgF (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) (x : HashInput)
    (h : IsMsgInput x) : (targetingA keyOutput fixed highs remaining results).kind x = .none := by
  show (if SecondOrderInput (truncateHash keyOutput) results x then .none
    else sampleKind keyOutput fixed highs remaining results x) = .none
  split_ifs
  · rfl
  · exact sampleTargeting_msg keyOutput fixed highs remaining results x h

end Helpers

end leanSphincs.Security.ForsPotential
