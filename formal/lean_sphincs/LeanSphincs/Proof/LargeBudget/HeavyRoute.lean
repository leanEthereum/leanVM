module

public import LeanSphincs.Proof.LargeBudget.HeavyPotential
public import LeanSphincs.Proof.LargeBudget.Route

@[expose] public section

/-! The start of the large-budget route with one heavy message: the excess forecast of a new pair with one spare
slot (`startExcessH`) bounds the start potential (`potH_start_le`). The route is in `Proof/Own/RouteHeavy.lean`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


section StartH

/-- The one-coin excess forecast of a new pair at the start of the run, with one spare slot. -/
noncomputable def startExcessH (wbar b0 : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (fun I => virtualOnce Finset.univ wbar (excess b0) (signatureLimit + 1) I 0) k []

theorem hValueH_start (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) (wbar b0 : ℝ≥0∞) (s : State)
    (k : ℕ) : hValueH parameter data Qtot wbar b0 s [] [] 0 signatureLimit k = startExcessH wbar b0 k := rfl

theorem start_total (parameter : PublicParameter) (data : PublicData)
    (initial : HiddenOutside.Cache HashInput HashOutput) (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (known : Knowledge Coordinate) (budget : ℕ) :
    TotalInv parameter data budget (DebtState.start initial known) budget := by
  have h0 : totalCount parameter data (DebtState.start initial known) = 0 := by
    unfold totalCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    exact h (hclean p firstCall)
  unfold TotalInv
  rw [h0, zero_add]

theorem potH_start_le (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) (wbar b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (Lmax : ℕ) (s : State) (k : ℕ) :
    potH parameter data Qtot wbar b0 Fail tg initial Lmax s [] [] [] 0 k ≤
      (k * (startExcessH wbar b0 k + failMass Fail) + signatureLimit * failMass Fail) + lam Lmax 0 k := by
  unfold potH
  refine add_le_add ?_ (le_of_eq rfl)
  split_ifs
  · exact bot_le
  · unfold coreH
    simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero]
    rw [hValueH_start]

end StartH

end leanSphincs.Security.ForsPotential
