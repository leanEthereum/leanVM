/-
  Guest.Functions.KeccakGkr.VkCQ

  `verify_keccak`'s twelve steps, completely.
-/

module

public import Guest.Functions.KeccakGkr.VkCC
public import Guest.Functions.KeccakGkr.InterfaceP
import Guest.Functions.KeccakGkr.VkCA
import Guest.Functions.KeccakGkr.VkWin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The steps, completely

On a valuation satisfying the equations of the body:

* `step0_complete`: the first step, on the first claim (its segment weights at `161`, `162`, the
  output words' weights at `4`) and its frame run at `step0I`;
* `step_complete`: step `s ≥ 1`, on claim `s`'s record at `claims·g^(22 s)`;
* `steps_complete`: the twelve, each on its claim's record; the claims' records' pointers the
  steps compute are `claims·g^(22 s)` and `claims·g^(22 (s + 1))` (`stepArgs`).

Each gives its `ι` term and the arguments its call computes.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {rd : Reader} {w : ℕ → E} {σ : Val}

/-- Step `s ≥ 1`'s returned pointer and cursor of the step before, and its claims' records'
pointers: `(tok, cur, cb, pn)` as `vkStepsT` lists them. -/
def stepArgs (s : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  [(0, 0, 0, 0), (255, 256, 84, 254), (286, 287, 254, 285), (316, 317, 285, 315),
    (355, 356, 315, 354), (392, 393, 354, 391), (431, 432, 391, 430), (460, 461, 430, 459),
    (497, 498, 459, 496), (531, 532, 496, 530), (570, 571, 530, 569),
    (607, 608, 569, 606)].getD s (0, 0, 0, 0)

/-- Step `s ≥ 1` as `vkStepsT` lists it. -/
abbrev stepS (s : ℕ) : List Stmt :=
  stepT s (stepB s) (stepArgs s).1 (stepArgs s).2.1 (stepArgs s).2.2.1 (stepArgs s).2.2.2

theorem vkStepsT_eq : vkStepsT = stepT0 ⧺ stepS 1 ⧺ stepS 2 ⧺ stepS 3 ⧺ stepS 4 ⧺ stepS 5 ⧺ stepS 6 ⧺
    stepS 7 ⧺ stepS 8 ⧺ stepS 9 ⧺ stepS 10 ⧺ stepS 11 := rfl

/-- The steps' numbers: where they start, their calls' bases, the pointers they pass on. -/
theorem step_nums : ∀ s, 1 ≤ s → s < 12 →
    13 ≤ stepB s ∧ 13 ≤ stepTI s (stepB s) ∧ (stepArgs s).2.2.1 < stepTI s (stepB s) ∧
      (stepArgs s).2.2.2 < stepTI s (stepB s) ∧
      (s + 1 < 12 → (stepArgs (s + 1)).2.2.1 = (stepArgs s).2.2.2 ∧
        (stepArgs (s + 1)).2.2.2 = stepTI s (stepB s) + 7) := by
  decide +kernel

theorem step_nums0 : (stepArgs 1).2.2.1 = 84 ∧ (stepArgs 1).2.2.2 = step0I + 6 ∧ 84 ≤ step0I := by
  decide +kernel

/-- **Step `s ≥ 1`, completely**, on claim `s`'s record. -/
theorem step_complete {s : ℕ} (hs1 : 1 ≤ s) (hs : s < 12) {tok cur cb pn : ℕ}
    (hcbT : cb < stepTI s (stepB s)) (hpnT : pn < stepTI s (stepB s))
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ stepT s (stepB s) tok cur cb pn, GoodS rd vkSt w σ st)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (h12 : σ (.n 12) = gen ^ (τ - 4)) {c : KeccakClaim}
    (hrec : ClaimRec rd false (σ (.n 84) * gen ^ (22 * s)) c (τ - 3)) :
    σ (.n (stepTI s (stepB s) - 1)) = keccakIota τ s c ∧ σ (.n (stepTI s (stepB s))) = 0 ∧
      σ (.n (stepTI s (stepB s) + 1)) = 0 ∧ σ (.n (stepTI s (stepB s) + 3)) = gen ^ (τ - 3) ∧
      σ (.n (stepTI s (stepB s) + 5)) = σ (.n cb) * gen ^ 22 ∧
      σ (.n (stepTI s (stepB s) + 7)) = σ (.n pn) * gen ^ 22 ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (stepT s (stepB s) tok cur cb pn) next kret := by
  obtain ⟨hb, hT, -, -, -⟩ := step_nums s hs1 hs
  have hk := step_ker s hs1 hs
  obtain ⟨-, hptL, -, -, -, ⟨pp, hpp, hpt⟩, lp, lanes, -, -, hlater⟩ := hrec
  simp only [Bool.false_eq_true, ↓reduceIte] at hlater
  obtain ⟨-, lc, fl, loc, -, -, -, hfl, hws, -⟩ := hlater
  rw [loadHolds_mul_gen_pow] at hpp hfl
  have gC : ∀ st ∈ stepCore s (stepB s), GoodS rd vkSt w σ st := fun st h ↦
    hg st (by rw [stepT_split]; exact List.mem_append_left _ h)
  have gT : ∀ st ∈ stepTailT s (stepTI s (stepB s)) tok cur cb pn (stepTI s (stepB s) - 1),
      GoodS rd vkSt w σ st := fun st h ↦ hg st (by rw [stepT_split]; exact List.mem_append_right _ h)
  obtain ⟨hF, HF⟩ := flipsL_complete (C := fun _ _ _ ↦ True) hs1 hσ gC hk hfl hws
  obtain ⟨hio, HC⟩ := stepCore_of_flips (C := fun _ _ _ ↦ True) hs hb hσ gC hk hτ1 h12 hpp hpt hptL hF HF
  obtain ⟨h0, h1, h3, h5, h7, HT⟩ := tailL_complete hs1 hT hcbT hpnT gT h12 (by omega)
  refine ⟨hio, h0, h1, h3, h5, h7, fun hn ↦ ?_⟩
  rw [stepT_split, holdsList_append]
  exact HC (HT hn)

/-- **The first step, completely**, on the first claim and its frame run. -/
theorem step0_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ st ∈ stepT0, GoodS rd vkSt w σ st)
    {τ : ℕ} (hτ1 : 9 ≤ τ) (h12 : σ (.n 12) = gen ^ (τ - 4)) {c : KeccakClaim}
    (hptL : c.point.length = τ - 3)
    (hg0 : σ (.n 161) = (eqKernel [c.point.getD (τ - 4) 0]).getD 0 0)
    (hg1 : σ (.n 162) = (eqKernel [c.point.getD (τ - 4) 0]).getD 1 0)
    {cs : List E} (hcsL : cs.length = keccakOutputWords) (hcs : ReadsAt rd (σ (.n 4)) cs)
    (hw : c.weights = keccakOutputWeights cs)
    (hA : (Atom.frameAddr (.n step0I) (vRun 68 13)).Holds rd σ) :
    σ (.n (step0I - 1)) = keccakIota τ 0 c ∧ σ (.n (step0I + 2)) = σ (.n 1) * gen ∧
      σ (.n (step0I + 4)) = gen ^ (τ - 3) ∧ σ (.n (step0I + 6)) = σ (.n 84) * gen ^ (22 * 1) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ stepT0 next kret := by
  have hT : 85 ≤ step0I + 1 := by have := step_nums0.2.2; omega
  have gC : ∀ st ∈ stepCore0, GoodS rd vkSt w σ st := fun st h ↦
    hg st (by rw [stepT0_split]; exact List.mem_append_left _ h)
  have gT : ∀ st ∈ stepTailT 0 (step0I + 1) step0I 0 0 0 (step0I - 1), GoodS rd vkSt w σ st :=
    fun st h ↦ hg st (by rw [stepT0_split]; exact List.mem_append_right _ (List.mem_append_right _ h))
  have hw0 : ∀ i < 7, c.weights.getD (2 ^ i - 1) 0 = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1) := by
    intro i hi
    have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hw]
    exact flip0_eq cs (by omega)
  obtain ⟨hF, HF⟩ := flips0_complete (C := fun _ _ _ ↦ True) hσ gC hcsL hcs hw0
  obtain ⟨hio, HC⟩ := stepCore0_of_flips (C := fun _ _ _ ↦ True) hσ gC hτ1 hptL hg0 hg1 hF HF
  obtain ⟨h1, h3, h5, HT⟩ := tail0_complete hT gT h12 (by omega)
  refine ⟨hio, h1, h3, h5, fun hn ↦ ?_⟩
  rw [stepT0_split, holdsList_append, holdsList_append]
  refine HC ?_
  simp only [addrT, Stmt.HoldsList, Stmt.Holds]
  exact ⟨hA, HT hn⟩

end
end LeanVM.Guest.Functions.VerifySub
