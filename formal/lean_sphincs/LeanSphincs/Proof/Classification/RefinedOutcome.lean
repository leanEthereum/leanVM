module

public import LeanSphincs.Proof.Classification.WinRefined
public import LeanSphincs.Proof.LazyRun.RouteStart

@[expose] public section

/-! The refined classification, keeping the finished, valid outcome of a winning run. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

open Concrete HiddenGraph


/-- The refined bad event of a finished run with a valid transcript. -/
def badAValid (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) (table : Coordinate → Digest)
    (v : ((Option HiddenBridge.Outcome × List Coordinate) × List (HiddenCost.Entry HashInput)) × QueryCache HashSpec) :
    Prop :=
  badA keyOutput fixed highs remaining results table v ∧
    ∃ outcome, v.1.1.1 = some outcome ∧ SigningTranscript.Valid outcome.2.1

end leanSphincs.Security.HiddenBridge

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal leanSphincs.Base.Domination
open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

set_option maxRecDepth 100000 in
/-- From the stopped experiment with the above-word exposure to the interpreted run. -/
theorem stopped_le_interp_above (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ) (hq : q < 2 ^ 256)
    (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation keyOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate) (known : Knowledge Coordinate)
    (hk : known ∈ support (exposeR (aboveList prepared.1)
      (knownOf fixed))) :
    Pr{let x ← HiddenOutside.stoppedExperiment (sampleModel keyOutput highs remaining)
        (erase (trace (richProgram (internalize adversary) q (truncateHash keyOutput)
          (sampleData keyOutput fixed highs remaining))))
        known prepared.2}[(HiddenReveal.StopOr RichWin) x] ≤
      Pr{let x ←
        interp tg prepared.2 (sampleModel keyOutput highs remaining)
          (costGameX (truncateHash keyOutput) (sampleData keyOutput fixed highs remaining)
            (internalize adversary)) q (DebtState.start prepared.2 known) >>=
          fun result => (fun table => (table, result)) <$> completion result.2.known}[CorrectGuess x.1 x.2.2 ∨
          PairHit (sampleModel keyOutput highs remaining) x.1 x.2.2 ∨
          badAValid keyOutput fixed highs remaining prepared.1 x.1
            (((x.2.1.1, x.2.1.2.1), x.2.1.2.2.1), x.2.2.cache)] := by
  obtain ⟨hknownOf, hknown⟩ := expose_known_support fixed prepared.1 known hk
  refine stopped_le_interp adversary q keyOutput fixed highs remaining prepared.2 tg known
    (fun table r => CorrectGuess table r.2 ∨ PairHit (sampleModel keyOutput highs remaining) table r.2 ∨
      badAValid keyOutput fixed highs remaining prepared.1 table (r.1, r.2.cache)) fun table hagree => ?_
  refine le_trans (le_trans (prEvent_mono_of_support _ _ _ fun r hr hwin => ?_)
    (stopped_le_fixedRun (sampleModel keyOutput highs remaining) table _
      (fun v => badAValid keyOutput fixed highs remaining prepared.1 table v)
      (DebtState.start prepared.2 known) hagree))
    (prEvent_mono_of_support _ _ _ fun _ _ h => h.imp_right (Or.imp_left And.left))
  rcases r with _ | ⟨⟨⟨res, reveals⟩, entries⟩, cacheF⟩
  · trivial
  · obtain ⟨outcome, hres, hw⟩ := hwin
    simp only at hres
    subst hres
    refine ⟨win_implies_badA hb adversary q hq keyOutput fixed highs remaining prepared hprepared known
      hknownOf hknown table ((agrees_iff_extending _ table).1 hagree) outcome reveals entries cacheF hr hw,
      outcome, rfl, ?_⟩
    simp only [outcomeWins, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.1

end leanSphincs.Security.ForsPotential
