/-
  LeanVM.Protocol.Whir.Params.OpeningBudget

  The ring-switch and first-opening batch budget for the actual stacked-claim count.
-/

module

public import LeanVM.Protocol.Whir.Params.Deployed
import Mathlib.Tactic

/-!
# Opening budget for 137 claims

The ring-switch and first-opening random-power batch terms together fit the
message error budget when evaluated at twelve grinding bits. Twelve is the least
uniform exponent for the integer test across admissible stack shapes. The
deployed setting remains thirteen bits.
-/

namespace LeanVM.Protocol.Whir.Params

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open scoped ENNReal

/-- The ring-switch term has numerator two. The random-power batch term has numerator
`(J - 1) * L`, where `J` includes the stack's ring and OOD claims. -/
private def groupNumerator (J L : Nat) : Nat := 2 + (J - 1) * L

private def schedule (J μ R : Nat) : Nat := grindingBits (groupNumerator J (listMax₀ μ R))

/-- The arithmetic test for a 125-bit group bound over a 128-bit challenge. -/
private def coversRow (J μ R g : Nat) : Prop := groupNumerator J (listMax₀ μ R) ≤ 2 ^ (g + 3)

private instance (J μ R g : Nat) : Decidable (coversRow J μ R g) :=
  inferInstanceAs (Decidable (_ ≤ _))

private theorem allRows :
    ∀ μ < 31, ∀ R < 5, Whir.Admissible μ R →
      15 ≤ listMax₀ μ R ∧ listMax₀ μ R ≤ 127 ∧
        coversRow 137 μ R (schedule 137 μ R) ∧ schedule 137 μ R ≤ 12 ∧
        0 < schedule 137 μ R ∧ ¬ coversRow 137 μ R (schedule 137 μ R - 1) := by
  decide +kernel

private theorem scheduleMinimal {μ R : Nat} (h : Whir.Admissible μ R) :
    IsLeast {g | coversRow 137 μ R g} (schedule 137 μ R) := by
  obtain ⟨_, _, hc, _, hp, hf⟩ :=
    allRows μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h
  refine ⟨hc, fun g hg => ?_⟩
  by_contra hn
  apply hf
  change coversRow 137 μ R g at hg
  exact Nat.le_trans hg (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega))

private theorem uniformOptimal :
    IsLeast {g | ∀ μ R, Whir.Admissible μ R → coversRow 137 μ R g} 12 := by
  refine ⟨fun μ R h => ?_, fun g hg => ?_⟩
  · obtain ⟨_, _, hc, hg, _, _⟩ :=
      allRows μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h
    exact Nat.le_trans hc (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega))
  · have hp : schedule 137 23 1 = 12 := by decide +kernel
    have hg' := (scheduleMinimal (μ := 23) (R := 1) (by decide)).2 (hg 23 1 (by decide))
    simpa [hp] using hg'

/-- Convert the integer requirement to the round-by-round error inequality
for exactly the ring-switch and first-opening batch terms. -/
private theorem coversRow_error {J μ R g : Nat} (h : coversRow J μ R g) :
    (2 : ENNReal)⁻¹ ^ g * ((2 : ENNReal) / Fintype.card E + eBatch J (listMax₀ μ R)) ≤ εmsg := by
  rw [eBatch, ENNReal.div_add_div_same,
    show (2 : ENNReal) + ((J - 1) * listMax₀ μ R : Nat) =
      (groupNumerator J (listMax₀ μ R) : ENNReal) by simp [groupNumerator]]
  exact grind_count_le (by simpa only [countBits_eq, coversRow] using h)

public section

/-- Twelve grinding bits suffice for the ring-switch and random-power batch bounds
when the opening has 137 claims, at every admitted stack shape. This is a
bound for these two error terms evaluated with twelve bits. -/
theorem stackedOpening_batchBudget {μ R : Nat} (h : Whir.Admissible μ R) :
    (2 : ENNReal)⁻¹ ^ (12 : Nat) *
      ((2 : ENNReal) / Fintype.card E + eBatch 137 (listMax₀ μ R)) ≤ εmsg :=
  coversRow_error (uniformOptimal.1 μ R h)

/-- Twelve is the least uniform exponent that satisfies the integer test used
for the 137-claim ring-switch and random-power batch upper bound. -/
theorem stackedOpening_batchBudget_minimal :
    IsLeast {g | ∀ μ R, Whir.Admissible μ R →
      2 + (137 - 1) * listMax₀ μ R ≤ 2 ^ (g + 3)} (12 : Nat) :=
  uniformOptimal

end
end LeanVM.Protocol.Whir.Params
