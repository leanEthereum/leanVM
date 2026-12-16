module

public import LeanVM.Pcs.Complete.Experiment
public import LeanVM.Pcs.Complete.PotLook
public import LeanVM.Protocol.Compile.Rom.Complete

/-!
# The rejections of the honest opening in the random-oracle model

Against the two random oracles, the honest opening fails only two ways: a proof of work whose
`2^25` nonces all fail, and a code switch whose pad weights `β` are all zero. Each is bounded by a
potential of the oracles' log:

* `powPot` (`Compile/Rom/Complete.lean`): over the proof-of-work positions in the log, the chance
  that the untried nonces all fail;
* `zeroPot`: the number of permutation answers in the log whose challenge (`challengeOf`) is zero.
  A fresh answer adds one with probability `2^-192` (`zeroPot_stepF`). Every challenge of a run is
  the challenge of an answer in the log, so an all-zero `β` makes `zeroPot` at least one.

`one_le_pot_of_look`: if the honest side rejects a ticket of a valid shape with every query answered
from a log, the sum of the two potentials is at least one. `prEvent_romExperiment_le_pot`: the
rejection's probability is at most `(1 - 2^-17)^(2^25) + 2^-192` per query.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

/-- **The zero challenges of a log**: the number of its permutation answers whose challenge is
zero. -/
noncomputable def zeroPot (ℓ : Log) : ℝ≥0∞ :=
  ((rightOf ℓ).filter fun e ↦ challengeOf e.2 = 0).length

/-- **The potential of the honest opening**: the proofs of work's and the zero challenges'. -/
noncomputable def pot (ℓ : Log) : ℝ≥0∞ :=
  powPot Whir.queryGrindingBits proverFuel ℓ + zeroPot ℓ

theorem pot_nil : pot [] = 0 := by
  simp [pot, powPot_nil, zeroPot]

/-- **A rejection costs a whole proof of work or a zero challenge.** If the honest side rejects a
ticket of a valid shape with every query answered from the log `ℓ`, the potential of `ℓ` is at
least one. -/
theorem one_le_pot_of_look {ℓ : Log} {t : Ticket} (ht : t.shape.Valid)
    (hV : simulateQ (lookImpl ℓ) (honestV t) = some false) : 1 ≤ pot ℓ := by
  rcases look_reject ht hV with h | ⟨e, he, h0⟩
  · exact h.trans le_self_add
  · refine le_trans ?_ le_add_self
    have h1 : 1 ≤ ((rightOf ℓ).filter fun e ↦ challengeOf e.2 = 0).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨he, by simp [h0]⟩)
    unfold zeroPot
    exact_mod_cast h1

/-! ## The step -/

/-- A hash entry does not change the zero challenges. -/
theorem zeroPot_append_inl (ℓ : Log) (e : Bytes × Digest256) :
    zeroPot (ℓ ++ [.inl e]) = zeroPot ℓ := by
  simp [zeroPot]

/-- A permutation entry adds one zero challenge if its answer's challenge is zero. -/
theorem zeroPot_append_inr (ℓ : Log) (t u : KeccakState) :
    zeroPot (ℓ ++ [.inr (t, u)]) = zeroPot ℓ + ind (challengeOf u = 0) := by
  by_cases h : challengeOf u = 0 <;> simp [zeroPot, List.filter_append, h, ind]

/-- **A fresh permutation entry raises the zero challenges by `2^-192` in expectation.** -/
theorem zeroPot_stepF (ℓ : Log) (t : KeccakState) :
    (∑ u, zeroPot (ℓ ++ [.inr (t, u)])) / Fintype.card KeccakState =
      zeroPot ℓ + (2 : ℝ≥0∞)⁻¹ ^ 192 := by
  have hc : (Fintype.card KeccakState : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hct : (Fintype.card KeccakState : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [zeroPot_append_inr]
  rw [Finset.sum_add_distrib, ENNReal.add_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm, mul_div_assoc, ENNReal.div_self hc hct, mul_one,
    sum_challengeOf_div fun c ↦ ind (c = 0)]
  congr 1
  have h1 : (∑ c : E, ind (c = 0)) = 1 := by
    rw [Finset.sum_eq_single (0 : E) (fun b _ hb ↦ ind_of_not hb) (by simp)]
    exact ind_of rfl
  rw [h1, E.card, ENNReal.div_eq_inv_mul, mul_one]
  push_cast
  rw [← ENNReal.inv_pow]
  norm_num

/-- The potential rises by at most `missProb ^ fuel + 2^-192` in expectation at a fresh query. -/
theorem pot_freshStepBound :
    LogFreshStepBound pot (missProb Whir.queryGrindingBits ^ proverFuel + (2 : ℝ≥0∞)⁻¹ ^ 192) := by
  have hb : Whir.queryGrindingBits ≤ 64 := by decide
  have hfuel : proverFuel ≤ 2 ^ 64 := by decide
  rw [logFreshStepBound_iff]
  refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s hs ↦ ?_⟩
  · simp only [pot, powPot_append_inl, zeroPot_append_inl]
    exact (avg_le_of_le fun _ ↦ le_rfl).trans le_self_add
  · have h1 := powPot_stepF hb hfuel ((lookR_eq_none_iff ℓ s).mpr hs)
    have h2 := zeroPot_stepF ℓ s
    have hc : (Fintype.card KeccakState : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [pot, Finset.sum_add_distrib, ENNReal.add_div]
    calc _ ≤ (powPot Whir.queryGrindingBits proverFuel ℓ + missProb Whir.queryGrindingBits ^ proverFuel) +
          (zeroPot ℓ + (2 : ℝ≥0∞)⁻¹ ^ 192) := add_le_add h1 h2.le
      _ = _ := by ring

/-- Every query of a run against a log from `ℓ`, and the run's value, are those of the final log. -/
private theorem look_of_mem_support {α : Type} {A : OracleComp KeccakCalls α}
    {V : α → OracleComp KeccakCalls Bool} {ℓ₀ : Log} {z : (α × Bool) × Log}
    (hz : z ∈ support ((simulateQ loggedRO (A >>= fun a ↦ (a, ·) <$> V a)).run ℓ₀)) :
    simulateQ (lookImpl z.2) A = some z.1.1 ∧ simulateQ (lookImpl z.2) (V z.1.1) = some z.1.2 := by
  have h := (simulateQ_look_of_mem_support _ ℓ₀ z hz).2 z.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a, hA, h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.mp h
  rw [← hab]
  exact ⟨hA, hb⟩

/-- **The rejection bound in the random-oracle model**: an adversary `A` of `QA` queries, then the
honest side of at most `QV`, reject a valid shape with probability at most
`(QA + QV) ((1 - 2^-17)^(2^25) + 2^-192)`. -/
theorem prEvent_romExperiment_le_pot (A : OracleComp KeccakCalls Ticket) {QA QV : Nat}
    (hA : IsTotalQueryBound A QA) (hV : ∀ t, IsTotalQueryBound (honestV t) QV) :
    Pr{let z ← romExperiment A honestV}[z.1.1.shape.Valid ∧ z.1.2 = false] ≤
      ((QA + QV : Nat) : ℝ≥0∞) *
        (missProb Whir.queryGrindingBits ^ proverFuel + (2 : ℝ≥0∞)⁻¹ ^ 192) := by
  refine (le_of_eq (prEvent_romExperiment_eq_logExperiment A honestV
    fun (r : Ticket × Bool) _ ↦ r.1.shape.Valid ∧ r.2 = false)).trans ?_
  have h := prEvent_run_loggedRO_le_of_freshStepBound pot_freshStepBound _ (QA + QV)
    (isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (honestV a) _ QV _ _).mpr (hV a)) []
    (fun (r : Ticket × Bool) _ ↦ r.1.shape.Valid ∧ r.2 = false) fun z hz hev ↦ by
      obtain ⟨-, hV'⟩ := look_of_mem_support hz
      exact one_le_pot_of_look hev.1 (hev.2 ▸ hV')
  rw [pot_nil, zero_add] at h
  exact h

end LeanPcs.Complete

end
