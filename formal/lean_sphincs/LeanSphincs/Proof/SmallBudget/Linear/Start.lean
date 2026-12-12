module

public import LeanSphincs.Proof.Classification.Targeting
public import LeanSphincs.Proof.Classification.WinRefined
public import LeanSphincs.Proof.SmallBudget.Linear.Invariant

@[expose] public section

/-! The setting of the linear potential for one sample of the small-budget route: the targeting, the context
and the payoff of the sample's comparison, started from the prepared cache and the above-word exposure. At the
start the invariant holds (`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-- The first-order targeting of the small-budget route: the sample's targets, removed at second-order inputs. -/
noncomputable def targetingA (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) :
    Targeting HashInput HashOutput Coordinate where
  trunc := truncateHash
  kind x := if SecondOrderInput (truncateHash keyOutput) results x then .none
    else sampleKind keyOutput fixed highs remaining results x
  digest := ForsSigner.IsMsgInput

/-- The data of the potential for one sample, preparation and exposure. -/
noncomputable def ctxA (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (known : Knowledge Coordinate) (ρ : ℝ) : Ctx where
  p := truncateHash keyOutput
  R := prepared.1
  initial := prepared.2
  F c := (known c).getD 0
  tg := targetingA keyOutput fixed highs remaining prepared.1
  ρ := ρ
  trunc_eq := rfl

noncomputable def payoffA (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (known : Knowledge Coordinate) (ρ : ℝ) : (Coordinate → Digest) → St → ℝ≥0∞ :=
  (ctxA keyOutput fixed highs remaining prepared known ρ).payoff

section Sample

variable (keyOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (known : Knowledge Coordinate) (ρ : ℝ)

theorem ctxA_sec : ∀ x, SecondOrderInput (ctxA keyOutput fixed highs remaining prepared known ρ).p
    (ctxA keyOutput fixed highs remaining prepared known ρ).R x →
    (ctxA keyOutput fixed highs remaining prepared known ρ).tg.kind x = .none := by
  intro x hx
  exact ite_eq_left hx

theorem fr_start (K : Ctx) (known' : Knowledge Coordinate) (x : HashInput) (u : HashOutput) :
    ¬K.Fr (DebtState.start K.initial known') x u := by
  rintro ⟨h1, h2⟩
  change K.initial x = some u at h1
  rw [h1] at h2
  cases h2

theorem inv_start (hknown : known ∈ support (exposeR (aboveList prepared.1)
      (knownOf fixed))) :
    (ctxA keyOutput fixed highs remaining prepared known ρ).Inv (DebtState.start prepared.2 known) where
  prepared := fun _ _ h => h
  anchored c hc := by
    have hne : known c ≠ none := ((exposeR_known_all _ _ _ hknown).2 c).2 (Or.inr (mem_aboveList.2 hc))
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
    change known c = some ((known c).getD 0)
    rw [hv]
    rfl
  guessed x u q hfr := absurd hfr (fr_start _ known x u)

end Sample

end leanSphincs.Security.PotentialA
