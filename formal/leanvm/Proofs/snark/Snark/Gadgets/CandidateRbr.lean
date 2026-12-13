/-
  Snark.Gadgets.CandidateRbr

  The mechanism of the front phases' specifications: the candidates' invalid state ("no candidate
  is alive"), prover moves preserving it, a challenge leaving it with the union bound over the
  candidates, and the loops of reads and samples of the verifier program.
-/

module

public import Iop.RoundByRound.SpecRules.Leaves
public import Snark.Gadgets.ChallengeEscape
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The candidates' invalid state

The front phases' invalid state is that no candidate of the level-0 commitment is *alive*: no
candidate is in the phase's ArkLib knowledge state at the decoded transcript
(`CandidatesInvalid C A h`, `C h` the candidates the history `h` binds). Along a phase's local run
the history gains no commitment, and the candidates do not change (`Stable`).

* `invalidRead`, `invalidReadN`: a prover's scalars preserve the invalid state, with the alive
  predicate unchanged (the ArkLib phase's `toFun_next` is applied where the next challenge is
  bounded, not at the read).
* `invalidSample`: a challenge leaves the invalid state with average at most `L₀ · e` when it
  leaves it for each candidate with average at most `e` (the ArkLib phase's worst-case
  per-challenge bound) and there are at most `L₀` candidates.
* `invalidSampleN`: `n` challenges in a row, the alive predicate on the challenges so far, with
  per-challenge bounds `e i`: entry error `Σ_i L₀ · e i` plus the continuation error.
-/

namespace Snark.Gadgets

open Common.Parameters Iop
open scoped ENNReal

@[expose] public section

variable {β : Type}

/-- No candidate the history binds is alive. -/
def CandidatesInvalid (C : List Ev → Set β) (A : β → Prop) (h : List Ev) : Prop := ∀ q ∈ C h, ¬ A q

/-- The candidates a history binds do not change along a run with no commitment. -/
def Stable (C : List Ev → Set β) : Prop := ∀ h₀ l, commits l = [] → C (h₀ ++ l) = C h₀

/-- The invalid state for a predicate gives the invalid state for a stronger one. -/
theorem CandidatesInvalid.mono {C : List Ev → Set β} {A A' : β → Prop} {h : List Ev}
    (hd : CandidatesInvalid C A h) (hA : ∀ q, A' q → A q) : CandidatesInvalid C A' h :=
  fun q hq ha ↦ hd q hq (hA q ha)

/-- The invalid state is the same after a run with no commitment. -/
theorem CandidatesInvalid.append {C : List Ev → Set β} (hst : Stable C) {A : β → Prop} {h₀ l : List Ev}
    (hl : commits l = []) : CandidatesInvalid C A (h₀ ++ l) ↔ CandidatesInvalid C A h₀ := by
  unfold CandidatesInvalid
  rw [hst h₀ l hl]

/-- The average over a challenge of the indicator of an event, as the calculus counts it. -/
theorem card_filter_eq_avgE (p : E → Prop) [DecidablePred p] :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter p).card : ℝ≥0∞) =
      avgE fun c ↦ indE (p c) := by
  rw [avgE_indE_eq_prEvent, SampleableType.prEvent_uniformSample, div_eq_mul_inv, mul_comm]

variable {C : List Ev → Set β} {εmax T : ℝ≥0∞}

/-! ## Reads -/

/-- A prover's scalar preserves the invalid state. -/
noncomputable def invalidRead (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    Spec VerifierProgram.readScalar (CandidatesInvalid C A) (fun _ h ↦ CandidatesInvalid C A h) εmax 0 T :=
  Spec.readE (fun _ _ hd ↦ (CandidatesInvalid.append hst rfl).mpr hd) hT

/-- `n` prover scalars preserve the invalid state; the entry error is `0` after at least one. -/
noncomputable def invalidReadN (hst : Stable C) (A : β → Prop) (hT : T ≤ εmax) :
    (n : ℕ) → Spec (VerifierProgram.readScalars (n + 1)) (CandidatesInvalid C A)
      (fun xs h ↦ xs.length = n + 1 ∧ CandidatesInvalid C A h) εmax 0 T
  | 0 => (invalidRead hst A hT).bind' fun x ↦
      (Spec.ret (Post := fun xs h ↦ xs = [] ∧ CandidatesInvalid C A h) []).mono
        (fun _ hd ↦ ⟨rfl, hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl
  | n + 1 => (invalidRead hst A (zero_le.trans (zero_le.trans le_rfl))).mono (fun _ h ↦ h)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun x ↦
        (invalidReadN hst A hT n).bind' fun xs ↦
          (Spec.ret (x :: xs)).mono (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl

/-! ## Samples -/

variable [Finite β] {L₀ : ℕ}

/-- **A challenge leaves the invalid state** with average at most `L₀ · e`: for each candidate not
alive, the challenge makes it alive with average at most `e`. -/
noncomputable def invalidSample (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (A : β → Prop) (A' : E → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → avgE (fun c ↦ indE (A' c q)) ≤ e) :
    Spec VerifierProgram.sampleChallenge (CandidatesInvalid C A) (fun c h ↦ CandidatesInvalid C (A' c) h) εmax (L₀ * e +
        T) T := by
  classical
  refine Spec.sampleE (L₀ * e) fun h₀ hd ↦ ?_
  rw [card_filter_eq_avgE]
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
    (avgE_indE_exists_le (Set.toFinite (C h₀)) (hcard h₀) (P := fun q c ↦ A' c q)
      fun q hq ↦ hesc q (hd q hq))
  rw [CandidatesInvalid.append hst rfl] at hc
  by_contra hn
  exact hc fun q hq ha ↦ hn ⟨q, hq, ha⟩

/-- **`n` challenges in a row**, the alive predicate on the challenges drawn so far after `acc`:
each challenge leaves the invalid state with average at most `e` of the number drawn before it. -/
noncomputable def invalidSampleN (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀)
    (A : List E → β → Prop) (e : ℕ → ℝ≥0∞)
    (hesc : ∀ acc q, ¬ A acc q → avgE (fun c ↦ indE (A (acc ++ [c]) q)) ≤ e acc.length) :
    (n : ℕ) → (acc : List E) →
      Spec (VerifierProgram.sampleChallenges n) (CandidatesInvalid C (A acc))
        (fun l h ↦ l.length = n ∧ CandidatesInvalid C (A (acc ++ l)) h) εmax
        ((∑ i ∈ Finset.range n, L₀ * e (acc.length + i)) + T) T
  | 0, acc => (Spec.ret []).mono (fun _ h ↦ ⟨rfl, by simpa using h⟩) (fun _ _ h ↦ h) le_rfl
      (by simp) le_rfl
  | n + 1, acc =>
    ((invalidSample (εmax := εmax) (T := (∑ i ∈ Finset.range n, L₀ * e (acc.length + 1 + i)) + T)
        hst hcard (A acc) (fun c ↦ A (acc ++ [c])) (e acc.length)
        (fun q hq ↦ hesc acc q hq)).bind' fun c ↦
      (invalidSampleN hst hcard A e hesc n (acc ++ [c])).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
        (by simp [add_assoc]) le_rfl |>.bind' fun cs ↦
          (Spec.ret (c :: cs)).mono (fun _ h ↦ ⟨by simp [h.1], by simpa using h.2⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by
        rw [Finset.sum_range_succ', add_zero, ← add_assoc, add_comm (L₀ * e acc.length)]
        gcongr with i hi
        exact le_of_eq (by rw [add_assoc, add_comm 1 i]))
      le_rfl

end
end Snark.Gadgets
