module

public import LeanSphincs.Proof.Transfer.Transfer
public import LeanSphincs.Proof.Transfer.Defs

section

@[expose] public section

/-!
# Keccak-256 and SHAKE256 in the random-permutation model

The indifferentiability bound at the sponge of the two functions, `q² / 2^509` for `q` calls of
Keccak-f[1600] in all, moves games from the random-oracle to the random-permutation model.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

theorem card_uInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

theorem card_vector_uInt8 (n : ℕ) : Fintype.card (Vector UInt8 n) = 256 ^ n := by
  rw [instFintypeVector, Fintype.ofEquiv_card, Fintype.card_fun, card_uInt8, Fintype.card_fin]

theorem card_kCap : Fintype.card KCap = 2 ^ 512 := by
  rw [card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

theorem card_kState : Fintype.card KState = 2 ^ 1600 := by
  simp only [KState, SpState, Fintype.card_prod, RateBytes, KRest, KCap, card_vector_uInt8]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add]

/-- For Keccak: `q² / 2^1600 + (q (2q + 1) + q (q + 1)) / 2^512 ≤ q² / 2^509`. -/
theorem keccak_indiffBound_le (q : ℕ) :
    indiffBound (Fintype.card KState) (Fintype.card KCap) q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  rw [indiffBound, card_kState, card_kCap]
  have hq : q ≤ q ^ 2 := by nlinarith
  have hN : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 509 * 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, ← pow_add]
  have hNS : ((2 ^ 512 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 1600 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hN0 : ((2 ^ 512 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  calc (q : ℝ≥0∞) * (q / ((2 ^ 1600 : ℕ) : ℝ≥0∞)) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞)
      ≤ ((q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        rw [mul_div_assoc', ← Nat.cast_mul, ← pow_two]
        exact ENNReal.div_le_div_left hNS _
    _ = ((q ^ 2 + (q * (2 * q + 1) + q * (q + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add (q ^ 2), ENNReal.add_div]
    _ ≤ ((8 * q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        nlinarith
    _ = (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
        rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ 509 : ℝ≥0∞),
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- For a game whose honest parts hash through `H` and whose adversary has `H`, `π` and `π⁻¹`, of
cost `q` permutation calls in all, every event has probabilities over the random permutation and
over the random oracle with the simulator within `q² / 2^509`. -/
theorem xof_transfer {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec XofInput (List RateBytes)) β)
    (A : β → OracleComp (dSpec XofInput RateBytes KState) γ)
    (post : β → γ → OracleComp (unifSpec + roSpec XofInput (List RateBytes)) δ) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame pre A post) (queryCost (Dg := RateBytes) xofPadding) q)
    (p : δ → Prop) :
    Pr{let a ← realGame xofPadding KState.zero (rpmGame pre A post)}[p a] ≤
        Pr{let a ← romRun (romH xofPadding pre >>= fun x ↦
          advS xofPadding KState.zero (A x) >>= fun a ↦ romH xofPadding (post x a))}[p a] +
            (q ^ 2 : ℝ≥0∞) / 2 ^ 509 ∧
      Pr{let a ← romRun (romH xofPadding pre >>= fun x ↦
          advS xofPadding KState.zero (A x) >>= fun a ↦ romH xofPadding (post x a))}[p a] ≤
        Pr{let a ← realGame xofPadding KState.zero (rpmGame pre A post)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  obtain ⟨h1, h2⟩ := transfer xofPadding KState.zero pre A post q hq p
  exact ⟨h1.trans (by gcongr; exact keccak_indiffBound_le q),
    h2.trans (by gcongr; exact keccak_indiffBound_le q)⟩

end leanSphincs.Transfer
end

end
