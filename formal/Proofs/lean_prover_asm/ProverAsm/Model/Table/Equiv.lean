module

public import ProverAsm.Model.Table.Rounds
import Mathlib.Tactic.Ring

/-!
# `table_sumcheck::prove` makes the specification's moves

`prove_eq`: on inputs that are a setup's tables (`InputsOf`), the model's `prove`, its claims
dropped, is the specification's sumcheck from the initial state followed by the tables'
evaluations, as `tableFast` runs them.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- The model's inputs are the setup's tables: their log-heights, summands and columns. -/
structure InputsOf (S : Setup) (inputs : List TableInput) : Prop where
  length : inputs.length = 6
  tau : ∀ t < 6, (inputs.getD t default).tau = S.h t
  summ : ∀ t < 6, Summand.new (inputs.getD t default).form = S.summ t
  cols : ∀ t < 6, (inputs.getD t default).cols = S.mcols t
  n : (inputs.map (·.tau)).foldl max 0 = S.n

/-- The model's initial tables. -/
def initTables (inputs : List TableInput) : List Table :=
  inputs.map fun i ↦ ⟨i.tau, 1, Summand.new i.form, i.cols, none, none⟩

/-- The specification's initial state. -/
def Setup.st0 (S : Setup) : TableState := ⟨S.F0, Array.replicate 6 1, S.n⟩

section

variable {S : Setup} (hS : S.Ok)
include hS

/-- The round's sum at `0` and `1` in the initial state: every table's sum. -/
theorem base_sum (h1 : 1 ≤ S.n) :
    polyEval (S.R S.st0) 0 + polyEval (S.R S.st0) 1 = S.tot := by
  unfold Setup.R tableRound Setup.tot
  simp only [polyEval_sumCoeffs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht := Finset.mem_range.1 ht
  have hle := hS.logs_le t ht
  have hh : S.h t = S.logs.getD t 0 := rfl
  have hzm : S.n - 1 < S.zeta.length := by have := hS.n_le; omega
  simp only [Setup.st0]
  have hw : (Array.replicate 6 (1 : E)).getD t 0 = 1 := by simp [Array.getD_eq_getD_getElem?, ht]
  rw [hw]
  unfold tablePoly
  split
  · rename_i hwait
    rw [polyEval_line, polyEval_line, hS.sigma t ht (by omega)]
    simp
  · rename_i hact
    rw [polyEval_mulLine, polyEval_mulLine]
    have hsplit := activePoly_split S.zeta (S.tm t) (S.F t) hzm
    rw [Nat.sub_add_cancel h1, show S.n = S.h t by omega] at hsplit
    rw [Setup.sig0, ← hsplit]
    grind

theorem rel_init {inputs : List TableInput} (hI : InputsOf S inputs) :
    Rel S S.n ⟨initTables inputs, eqTable (S.zeta.take (S.n - 1)), List.replicate S.n 0, 1, 0, 0⟩
      S.st0 := by
  have hget : ∀ t < 6, (initTables inputs).getD t default =
      ⟨(inputs.getD t default).tau, 1, Summand.new (inputs.getD t default).form,
        (inputs.getD t default).cols, none, none⟩ :=
    fun t ht ↦ list_getD_map _ _ (by rw [hI.length]; exact ht) _ _
  have hw : ∀ t < 6, (Array.replicate 6 (1 : E)).getD t 0 = 1 := fun t ht ↦ by
    simp [Array.getD_eq_getD_getElem?, ht]
  refine ⟨rfl, le_rfl, by simp [initTables, hI.length], by simp, fun t ht ↦ ?_, ?_, fun _ ↦ rfl, ?_⟩
  · have hle := hS.logs_le t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hget t ht]; exact hI.tau t ht
    · rw [hget t ht]; exact hI.summ t ht
    · rw [hget t ht]; exact hI.cols t ht
    · rw [hget t ht]; exact (hw t ht).symm
    · simp only [Setup.st0]
      rw [show S.h t - S.n = 0 by omega, map_foldDown_zero]
    · intro _
      rw [hget t ht]
      exact ⟨rfl, hw t ht⟩
    · intro h; omega
  · refine (Finset.sum_eq_zero fun t ht ↦ ?_).symm
    have := hS.logs_le t (Finset.mem_range.1 ht)
    simp only [show ¬(S.n < S.h t) by omega, ↓reduceIte]
  · intro h1
    have hb := base_sum hS h1
    have hlen4 := length_tableRound S.zeta S.logs S.terms S.sigma (fun t ht ↦ (hS.rep t ht).2) S.st0
    rw [polyEval_four hlen4, polyEval_four hlen4] at hb
    simp only [mul_zero, add_zero, mul_one] at hb
    show (0 : E) = _
    grind

theorem prove_eq {inputs : List TableInput} (hI : InputsOf S inputs) :
    (prove inputs S.zeta).bind (fun _ ↦ .ret ()) =
      (sumcheckBy (tableRound S.zeta S.logs S.terms S.sigma) (tableFold S.zeta S.logs)
        (List.replicate S.n none) S.st0).bind fun r ↦ Script.sendList (tableEvals r.2) := by
  unfold prove
  simp only [hI.n, Script.bind_assoc]
  exact rounds_eq hS S.n _ _ (rel_init hS hI) _ _ fun d' st' _ h ↦ by
    rw [claimsOf_bind, claims_eq hS h]

end

end ProverAsm.Model.Table

end
