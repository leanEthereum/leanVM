module

public import LeanSphincs.Proof.Transfer.RomComm

@[expose] public section

/-! # Query costs and coins through simulations -/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)]

theorem isWeightBound_simulateQ {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    {spec₂ : OracleSpec.{0, 0} ι₂} {α : Type} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (w₁ : ι₁ → ℕ) (w₂ : ι₂ → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t) w₂ (w₁ t))
    {X : OracleComp spec₁ α} {Q : ℕ} (h : QueryCostAtMost X w₁ Q) :
    QueryCostAtMost (simulateQ impl X) w₂ Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    exact ((hstep t).bind fun u ↦ ih u (h.2 u)).mono (by omega)

/-! ## Coins through simulations -/

section Coins

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec.{0, 0} ι₁} {hs₂ : OracleSpec.{0, 0} ι₂} {α : Type}

theorem simulateQ_liftM_of_coins (impl : QueryImpl (unifSpec + hs₁) (OracleComp (unifSpec + hs₂)))
    (h : ∀ n, impl (.inl n) = liftM ((unifSpec + hs₂).query (.inl n))) (p : ProbComp α) :
    simulateQ impl (liftM p : OracleComp (unifSpec + hs₁) α) = liftM p := by
  change simulateQ impl (OracleComp.liftComp p _) = OracleComp.liftComp p _
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_bind, simulateQ_bind,
      OracleComp.liftComp_query, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change simulateQ impl (liftM ((unifSpec + hs₁).query (.inl n))) >>= _ =
      liftM ((unifSpec + hs₂).query (.inl n)) >>= _
    rw [simulateQ_spec_query, h n]
    exact bind_congr fun u ↦ ih u

end Coins

end leanSphincs.Transfer
