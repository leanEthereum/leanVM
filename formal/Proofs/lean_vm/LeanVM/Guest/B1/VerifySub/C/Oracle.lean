/-
  LeanVM.Guest.B1.VerifySub.C.Oracle

  `verify_sub`'s oracle on the value-slot IR: allocations at their buffers, the three `frameAddr`s at
  their runs, the callees' returns from their results, and the valuation's static equations.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Hon
public import LeanVM.Guest.B1.VerifySub.C.Own
public import LeanVM.Guest.B1.KeccakGkr.WinTab
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The oracle

`vsWo kw bs ra outs`: the oracle (`C/Hon`'s `w`) on the own buffers' first words `bs` (`vsAllocVars`' order),
the frame runs' first cells `ra` (the `frameAddr`s `fs0@1~1`, `fs0@2~4`, `sumcheck_target~1`) and the callees' results
`outs` in call order: an allocation's value is the pointer to its buffer, a `frameAddr`'s the pointer to its run, callee
`j`'s return `k` (`vsRetVarsV`) the word `k` of its result, any other value `kw`'s.

On the honest valuation `vsσ rd (vsWo kw bs ra outs) args` of six arguments: the parameters are the
arguments, the allocations and the `frameAddr`s the pointers (`vs_oracle_static`), a callee's returns its
result's words (`vs_oracle_ret`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Core

@[expose] public section

/-- The callees' return values, callee by callee in call order. -/
def vsRetVarsV : List (List ℕ) :=
  [[v% "rate_sel~0"], [v% "g_log_mem"], [v% "g_bus_mu"], [v% "g_total", v% "col_offsets"], [v% "gmv"], [v% "fs0@1"],
    [v% "fs0@2", v% "cursor@1", v% "gkr_leaves"], [v% "fs0@3", v% "cursor@2", v% "g_zc_n", v% "bc_value", v% "r_word",
      v% "col_eval_words"], [],
    [v% "out_claim", v% "in_claim"], [v% "sp", v% "cursor@3", v% "map_first"], [v% "target@1"],
        [v% "sumcheck_target", v% "point", v% "point1", v% "inner_total", v% "yr_at_tail"], []]

theorem vsAllocVars_length : vsAllocVars.length = 17 := by decide +kernel

theorem vsWo_allocIdx : ∀ i < 17, vsAllocVars.getD i 0 ∈ vsAllocVars ∧
    vsAllocVars.idxOf (vsAllocVars.getD i 0) = i ∧ vsAllocVars.getD i 0 ∈ vsWVars := by decide +kernel

theorem vsWo_frames : v% "fs0@1~1" ∉ vsAllocVars ∧ v% "fs0@2~4" ∉ vsAllocVars ∧ v% "sumcheck_target~1" ∉ vsAllocVars ∧
    v% "fs0@1~1" ∈ vsWVars ∧ v% "fs0@2~4" ∈ vsWVars ∧ v% "sumcheck_target~1" ∈ vsWVars := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem vsWo_retNot : ∀ j < 14, ∀ k < 6, k < (vsRetVarsV.getD j []).length →
    (vsRetVarsV.getD j []).getD k 0 ∉ vsAllocVars ∧ (vsRetVarsV.getD j []).getD k 0 ≠ v% "fs0@1~1" ∧
      (vsRetVarsV.getD j []).getD k 0 ≠ v% "fs0@2~4" ∧ (vsRetVarsV.getD j []).getD k 0 ≠ v% "sumcheck_target~1" := by
          decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem vsWo_retIdx : ∀ j < 14, ∀ k < 6, k < (vsRetVarsV.getD j []).length →
      vsRetVarsV.any ((vsRetVarsV.getD j []).getD k 0 ∈ ·) = true ∧
      vsRetVarsV.findIdx ((vsRetVarsV.getD j []).getD k 0 ∈ ·) = j ∧
      (vsRetVarsV.getD j []).idxOf ((vsRetVarsV.getD j []).getD k 0) = k ∧
      (vsRetVarsV.getD j []).getD k 0 ∈ vsWVars := by decide +kernel

end

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1

@[expose] public section

/-- **The oracle**: an allocation's pointer, a `frameAddr`'s run, a callee's return, else `kw`'s. -/
noncomputable def vsWo (kw : ℕ → E) (bs : List ℕ) (ra : ℕ × ℕ × ℕ) (outs : List (List E × Main.Layout))
    (n : ℕ) : E :=
  if n ∈ vsAllocVars then ptr (bs.getD (vsAllocVars.idxOf n) 0)
  else if n = v% "fs0@1~1" then ptr ra.1
  else if n = v% "fs0@2~4" then ptr ra.2.1
  else if n = v% "sumcheck_target~1" then ptr ra.2.2
  else if vsRetVarsV.any (n ∈ ·) then
    (outs.getD (vsRetVarsV.findIdx (n ∈ ·)) ([], [])).1.getD ((vsRetVarsV.getD (vsRetVarsV.findIdx (n ∈ ·)) []).idxOf
        n) 0
  else kw n

section

variable {rd : Reader} {args : List E} (kw : ℕ → E) (bs : List ℕ) (ra : ℕ × ℕ × ℕ)
  (outs : List (List E × Main.Layout))

/-- **The valuation's static equations**: the parameters are the arguments, the allocations the
pointers to `bs`, the three `frameAddr`s the pointers to `ra`. -/
theorem vs_oracle_static (hl : args.length = 6) (hbs : bs.length = 17) :
    (fn% «verify_sub»).params.map (vsσ rd (vsWo kw bs ra outs) args) = args ∧
      vsAllocVars.map (fun a ↦ vsσ rd (vsWo kw bs ra outs) args (.n a)) =
        bs.map (fun b ↦ ofK (addressOfIndex b)) ∧
      (vsσ rd (vsWo kw bs ra outs) args (.n v% "fs0@1~1") = ofK (addressOfIndex ra.1) ∧
        vsσ rd (vsWo kw bs ra outs) args (.n v% "fs0@2~4") = ofK (addressOfIndex ra.2.1) ∧
        vsσ rd (vsWo kw bs ra outs) args (.n v% "sumcheck_target~1") = ofK (addressOfIndex ra.2.2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := vsWo_frames
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [vs_params]
    apply List.ext_getElem (by simp [hl])
    intro i hi _
    simp only [List.length_map, List.length_cons, List.length_nil] at hi
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem args 0 (by omega)]
    interval_cases i <;> exact vsC_param hl (by decide)
  · apply List.ext_getElem (by rw [List.length_map, List.length_map, hbs]; rfl)
    intro i hi _
    have hA : i < vsAllocVars.length := by rw [List.length_map] at hi; exact hi
    have hi' : i < 17 := by rw [vsAllocVars_length] at hA; exact hA
    have hB : i < bs.length := by rw [hbs]; exact hi'
    obtain ⟨hm, hx, hw⟩ := vsWo_allocIdx i hi'
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem vsAllocVars 0 hA, ← List.getD_eq_getElem bs 0 hB, vs_w hl hw, vsWo,
      ite_eq_left_of_eq_true _ _ (eq_true hm), hx]
  · rw [vs_w hl h4, vsWo, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [vs_w hl h5, vsWo, ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [vs_w hl h6, vsWo, ite_eq_right_of_eq_false _ _ (eq_false h3),
        ite_eq_right_of_eq_false _ _ (eq_false (by decide)),
      ite_eq_right_of_eq_false _ _ (eq_false (by decide)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- **A callee's return is its result's word.** -/
theorem vs_oracle_ret (hl : args.length = 6) {j k : ℕ} (hj : j < 14) (hk : k < (vsRetVarsV.getD j []).length) :
    vsσ rd (vsWo kw bs ra outs) args (.n ((vsRetVarsV.getD j []).getD k 0)) = (outs.getD j ([], [])).1.getD k 0 := by
  have hk6 : k < 6 := by
    have : ∀ j < 14, (vsRetVarsV.getD j []).length ≤ 6 := by decide
    exact Nat.lt_of_lt_of_le hk (this j hj)
  obtain ⟨h1, h2, h3, h4⟩ := vsWo_retNot j hj k hk6 hk
  obtain ⟨h5, h6, h7, h8⟩ := vsWo_retIdx j hj k hk6 hk
  rw [vs_w hl h8, vsWo, ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
    ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4),
        ite_eq_left_of_eq_true _ _ (eq_true h5), h6, h7]

end

end
end LeanVM.Guest.B1.VerifySub
