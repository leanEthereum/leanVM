module

public import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices within bounds: the WHIR ladder

The deployed ladder's shapes at every admissible stack and rate (`ladder_facts`, a kernel check)
and **`ladder_le`**: `Whir.ladder.c0.price μ ρ ≤ 80000`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)
open LeanVM.Parameters

@[expose] public section

/-- The atoms the decoders' bounds read. -/
theorem dec_atoms : field = 18 ∧ ctor 0 = 13 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧ closure 0 = 20 ∧
    closure 1 = 32 ∧ closure 2 = 44 ∧ call 0 = 21 ∧ call 4 = 69 ∧ call 5 = 81 ∧ call 7 = 105 ∧
    capture 0 = 0 ∧ capture 1 = 17 ∧ capture 2 = 34 ∧ apply 0 = 51 ∧ fields 0 = 0 ∧ arrGet = 41 ∧
    nth 0 = 688 ∧ capture 4 = 68 ∧ closure 4 = 68 := by
  and_intros <;> rfl

/-- A ladder's levels: small folds, rates and query counts. -/
def LevelsSmall (levels : List Whir.Level) : Prop :=
  ∀ l ∈ levels, l.fold ≤ 8 ∧ l.logInvRate ≤ 64 ∧ l.queries ≤ 256

theorem LevelsSmall.tail {l : Whir.Level} {ls : List Whir.Level} (h : LevelsSmall (l :: ls)) :
    LevelsSmall ls := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
/-! ## The WHIR ladder -/

/-- The deployed ladder's shapes, as a check: at most six levels, small folds, rates and query
counts, a residual of at most `2^5`. -/
def decLadderOK (μ ρ : ℕ) : Bool :=
  decide ((Whir.ladderShape μ ρ).length ≤ 6) &&
    decide (((Whir.queryTable.getD (ρ - 1) []).getD (μ - 16) []).length ≤ 6) &&
    match Whir.ladder μ ρ with
    | some cfg => decide (cfg.length ≤ 6 ∧ 1 ≤ cfg.length ∧
        (cfg.all fun l ↦ decide (l.fold ≤ 8 ∧ l.logInvRate ≤ 64 ∧ l.queries ≤ 256)) = true ∧
        (cfg.map (·.fold)).sum ≤ μ ∧ μ - (cfg.map (·.fold)).sum ≤ 5)
    | none => false

theorem decLadderOK_all :
    (List.range 15).all (fun i ↦ (List.range 4).all fun r ↦ decLadderOK (16 + i) (r + 1)) =
      true := by
  native_decide

/-- The ladder's shapes at every admissible stack and rate. -/
theorem ladder_facts {μ ρ : ℕ} (h : Whir.Admissible μ ρ) :
    (Whir.ladderShape μ ρ).length ≤ 6 ∧
      ((Whir.queryTable.getD (ρ - 1) []).getD (μ - 16) []).length ≤ 6 ∧
      ∃ cfg, Whir.ladder μ ρ = some cfg ∧ cfg.length ≤ 6 ∧ 1 ≤ cfg.length ∧ LevelsSmall cfg ∧
        (cfg.map (·.fold)).sum ≤ μ ∧ μ - (cfg.map (·.fold)).sum ≤ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hok : decLadderOK μ ρ = true := by
    have := decLadderOK_all
    simp only [List.all_eq_true, List.mem_range] at this
    have := this (μ - 16) (by unfold Whir.maxLogStack Whir.minLogStack at *; omega) (ρ - 1)
      (by omega)
    rwa [show 16 + (μ - 16) = μ by unfold Whir.minLogStack at h1; omega,
      show ρ - 1 + 1 = ρ by omega] at this
  unfold decLadderOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hs, hq⟩, hc⟩ := hok
  refine ⟨hs, hq, ?_⟩
  split at hc
  · next cfg hcfg =>
    simp only [decide_eq_true_eq, List.all_eq_true] at hc
    exact ⟨cfg, hcfg, hc.1, hc.2.1, fun l hl ↦ hc.2.2.1 l hl, hc.2.2.2⟩
  · exact absurd hc (by simp)

/-- `levelsFrom`'s recursion, `f` rounds of fuel. -/
theorem levelsFrom_le : ∀ (f rem pf pr red : ℕ), rem ≤ 64 → pf ≤ 8 → red ≤ 8 →
    pr + 8 * f ≤ 2 ^ 32 → Whir.levelsFrom.c0.price f rem pf pr red ≤ 600 * f + 200
  | 0, rem, pf, pr, red, _, _, _, _ => by
    have := op_eq0_le_word (a := 0) (by native_decide)
    rw [Whir.levelsFrom.c0.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [dec_atoms]
  | f + 1, rem, pf, pr, red, hrem, hpf, hred, hpr => by
    have ih := levelsFrom_le f (rem - min Whir.subsequentFold rem) (min Whir.subsequentFold rem)
      (pr + pf - red) Whir.subsequentReduction (by omega)
      (by unfold Whir.subsequentFold; omega) (by native_decide) (by omega)
    have := op_eq0_le_word (a := f + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := f + 1) (b := 1) (by omega) (by native_decide)
    have := op_le_word (o := .lessThan) (a := Whir.residualMaxLog) (b := rem) (by native_decide)
      (by omega)
    have := op_le_word (o := .add) (a := pr) (b := pf) (by omega) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := pr + pf) (b := red) (by omega) (by omega)
    have := op_le_word (o := .lessThan) (a := rem) (b := Whir.subsequentFold) (by omega)
      (by native_decide)
    have := op_le_word (o := .truncatedSubtract) (a := rem) (b := min Whir.subsequentFold rem)
      (by omega) (by omega)
    rw [Whir.levelsFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split
    · kit_omega [dec_atoms]
    · split <;> kit_omega [dec_atoms]

/-- The ladder's shape. -/
theorem ladderShape_le {μ ρ : ℕ} (hμ : μ ≤ 30) (hρ : ρ ≤ 4) :
    Whir.ladderShape.c0.price μ ρ ≤ 20000 := by
  have := op_le_word (o := .truncatedSubtract) (a := μ) (b := Whir.initialFold) (by omega)
    (by native_decide)
  have := levelsFrom_le μ (μ - Whir.initialFold) Whir.initialFold ρ Whir.initialReduction
    (by omega) (by native_decide) (by native_decide) (by omega)
  rw [Whir.ladderShape.c0.price_eq]
  kit_omega [dec_atoms]

/-- The ladder, at an admissible stack and rate. -/
theorem ladder_le {μ ρ : ℕ} (h : Whir.Admissible μ ρ) : Whir.ladder.c0.price μ ρ ≤ 80000 := by
  obtain ⟨hs, hq, -⟩ := ladder_facts h
  have h' := h
  obtain ⟨h1, h2, h3, h4⟩ := h'
  unfold Whir.minLogStack at h1
  unfold Whir.maxLogStack at h2
  have hqt : Whir.queryTable.c0.price ≤ 20000 := by native_decide
  have := ladderShape_le (μ := μ) (ρ := ρ) (by omega) (by omega)
  have := op_le_word (o := .lessThan) (a := μ) (b := Whir.minLogStack) (by omega) (by native_decide)
  have := op_le_word (o := .lessThan) (a := Whir.maxLogStack) (b := μ) (by native_decide) (by omega)
  have := op_le_word (o := .lessThan) (a := ρ) (b := 1) (by omega) (by native_decide)
  have := op_le_word (o := .lessThan) (a := 4) (b := ρ) (by native_decide) (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := ρ) (b := 1) (by omega) (by native_decide)
  have := op_le_word (o := .truncatedSubtract) (a := μ) (b := Whir.minLogStack) (by omega)
    (by native_decide)
  have := (getD_le Whir.queryTable (i := ρ - 1) (by omega) []).trans (nth_mono (i' := 3) (by omega))
  have := (getD_le (Whir.queryTable.getD (ρ - 1) []) (i := μ - Whir.minLogStack) (by omega)
    []).trans (nth_mono (i' := 14) (by unfold Whir.minLogStack; omega))
  have := (length_le (Whir.ladderShape μ ρ) (by omega)).trans (loop_mono (n' := 6) hs le_rfl)
  have := (length_le ((Whir.queryTable.getD (ρ - 1) []).getD (μ - 16) []) (by omega)).trans
    (loop_mono (n' := 6) hq le_rfl)
  have := op_le_word (o := .equal) (a := (Whir.ladderShape μ ρ).length)
    (b := ((Whir.queryTable.getD (ρ - 1) []).getD (μ - Whir.minLogStack) []).length)
    (by omega) (by unfold Whir.minLogStack; omega)
  have := (zipWith_le (fun g q ↦ ({ fold := g.1, logInvRate := g.2, queries := q } : Whir.Level))
    (fun g q ↦ Whir.ladder.c0.lam0.price g q + capture 0) (c := 0) (Whir.ladderShape μ ρ)
    ((Whir.queryTable.getD (ρ - 1) []).getD (μ - Whir.minLogStack) []) fun g q ↦ by
      rw [Whir.ladder.c0.lam0.price_eq]; kit_omega [dec_atoms]).trans
    (loop_mono (n' := 6) hs le_rfl)
  rw [Whir.ladder.c0.price_eq]
  simp only [show Whir.minLogStack ≤ μ by unfold Whir.minLogStack; omega,
    show μ ≤ Whir.maxLogStack by unfold Whir.maxLogStack; omega, show 1 ≤ ρ by omega,
    show Whir.Admissible μ ρ from h, ↓reduceIte, nth_eq, loop_eq] at *
  simp only [show Whir.minLogStack = 16 from rfl] at *
  split <;> kit_omega [dec_atoms]

end

end LeanVM.Ram.Price.Ext
