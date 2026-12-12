module

public import LeanSphincs.Proof.Scheme.Code
public import LeanSphincs.Proof.Scheme.Search

@[expose] public section

/-! One encoding trial: at least `2 ^ (256 - 15)` of the `2 ^ 256` answers decode. -/

open Finset ENNReal OracleComp OracleSpec

namespace leanSphincs.Completeness

variable [Params]

open TargetSum

theorem probEvent_accept :
    Pr{let u ←
        ($ᵗ HashOutput : ProbComp HashOutput)}[(decodeOutput u).isSome]
      = ((univ.filter fun u : HashOutput => (decodeOutput u).isSome).card : ℝ≥0∞)
          / (Fintype.card HashOutput : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample]

/-- One trial rejects at most `1 - 2 ^ -15` of the answers. -/
theorem failMass_encoding_add_le :
    failMass (fun out => decodeOutput out) + ((2 : ℝ≥0∞) ^ 15)⁻¹ ≤ 1 := by
  obtain ⟨accepted, haccepted⟩ :
      ∃ n, (univ.filter fun u : HashOutput => (decodeOutput u).isSome).card = n := ⟨_, rfl⟩
  have hnat : (2 : Nat) ^ 241 ≤ accepted := haccepted ▸ two_pow_le_card_accepting
  have hcard : (Fintype.card HashOutput : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by
    rw [show Fintype.card HashOutput = 2 ^ 256 by simp [hashOutputBits], Nat.cast_pow, Nat.cast_ofNat]
  have hcompl : Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[(decodeOutput u).isSome]
      + Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[¬ (decodeOutput u).isSome = true]
      = 1 := by
    rw [OracleComp.prEvent_not_eq_one_sub]
    exact add_tsub_cancel_of_le (prEvent_le_one _)
  have hreject : Pr{let u ←
      ($ᵗ HashOutput : ProbComp HashOutput)}[¬ (decodeOutput u).isSome = true]
      = failMass (fun out => decodeOutput out) := by
    rw [failMass_eq_probEvent]
    exact prEvent_congr _ _ _ fun u => by cases decodeOutput u <;> simp
  rw [hreject, probEvent_accept, hcard, haccepted] at hcompl
  have hshare : ((2 : ℝ≥0∞) ^ 15)⁻¹ ≤ (accepted : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)),
      show (2 : ℝ≥0∞) ^ 256 = 2 ^ 15 * 2 ^ 241 by rw [← pow_add],
      ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    exact_mod_cast hnat
  exact (add_le_add le_rfl hshare).trans_eq ((add_comm _ _).trans hcompl)

end leanSphincs.Completeness
