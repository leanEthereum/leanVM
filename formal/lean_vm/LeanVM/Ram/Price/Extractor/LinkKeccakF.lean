module

public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Extractor.CompiledEntry

/-!
# Compiled prices: Keccak-f

EthLib's Keccak-f[1600] (`keccakF`), compiled (`keccakFC`), costs at most `654452`
(**`keccakFC_price_le`**). A rotation (`rotl`) and each step of a round (θ, ρ, π, χ, ι) cost at
most a constant for every state, and the rounds, eight to a recursion step
(`keccakF.roundsFrom`), at most a constant per block of eight.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak

@[expose] public section

/-- A rotation by any amount. -/
theorem rotl_price_le (v n : UInt64) : rotl.c0.price v n ≤ 217 := by
  have hn := n.toNat_lt
  have h64 : UInt64.toNat 64 = 64 := rfl
  have := op_le_lin (o := .truncatedSubtract) (a := 18446744073709551616) (b := n.toNat) (k := 2)
    (by omega) (by norm_num) (by norm_num; omega) (by simp)
  have := op_le_lin (o := .add) (a := 64) (b := 18446744073709551616 - n.toNat) (k := 2)
    (by omega) (by norm_num) (by norm_num; omega) (by left; simp; omega)
  have := op_le_lin (o := .bitwiseAnd) (a := 64 + (18446744073709551616 - n.toNat))
    (b := 18446744073709551615) (k := 2) (by omega) (by norm_num; omega) (by norm_num) (by simp)
  rw [rotl.c0.price_eq, h64]
  link_norm
  omega

/-- θ. -/
theorem theta_price_le (A : EthLib.Cryptography.Hash.Keccak.State) :
    theta.c0.price A ≤ 6189 := by
  rw [theta.c0.price_eq]
  link_norm
  bound_by [rotl_price_le]
  link_omega

/-- ρ. -/
theorem rho_price_le (A : EthLib.Cryptography.Hash.Keccak.State) : rho.c0.price A ≤ 9184 := by
  rw [rho.c0.price_eq]
  link_norm
  bound_by [rotl_price_le]
  link_omega

/-- π. -/
theorem pi_price_le (A : EthLib.Cryptography.Hash.Keccak.State) : pi.c0.price A ≤ 2634 := by
  rw [pi.c0.price_eq]
  link_norm
  omega

/-- χ. -/
theorem chi_price_le (A : EthLib.Cryptography.Hash.Keccak.State) : chi.c0.price A ≤ 6334 := by
  rw [chi.c0.price_eq]
  link_norm
  omega

/-- ι. -/
theorem iota_price_le (ir : Fin EthLib.Cryptography.Hash.Keccak.ROUNDS)
    (A : EthLib.Cryptography.Hash.Keccak.State) : iota.c0.price ir A ≤ 2697 := by
  rw [iota.c0.price_eq]
  link_norm
  omega

/-- The rounds from `i`, `k` blocks of eight before the end. -/
theorem rounds_price_le (k : ℕ) : ∀ (i : ℕ) (A : EthLib.Cryptography.Hash.Keccak.State),
    i + 8 * k = 24 → keccakF.roundsFrom.c0.price i A ≤ k * 218068 + 178 := by
  have hR : EthLib.Cryptography.Hash.Keccak.ROUNDS = 24 := rfl
  induction k with
  | zero =>
    intro i A h
    rw [keccakF.roundsFrom.c0.price_eq]
    simp only [show ¬(i + 8 ≤ EthLib.Cryptography.Hash.Keccak.ROUNDS) by omega,
      show ¬(i < EthLib.Cryptography.Hash.Keccak.ROUNDS) by omega, ↓reduceDIte]
    bound_ops
    link_norm
    omega
  | succ k ih =>
    intro i A h
    rw [keccakF.roundsFrom.c0.price_eq]
    simp only [show i + 8 ≤ EthLib.Cryptography.Hash.Keccak.ROUNDS by omega, ↓reduceDIte]
    simp only [hR] at *
    simp only [show 24 - (i + 8) < 24 - i by omega, ↓reduceIte]
    bound_ops
    bound_by [theta_price_le, rho_price_le, pi_price_le, chi_price_le, iota_price_le, ih]
    link_norm
    omega

/-- The compiled Keccak-f costs at most `654452`. -/
theorem keccakFC_price_le (A : EthLib.Cryptography.Hash.Keccak.State) :
    LeanVM.Ram.Extractor.keccakFC.price A ≤ 654452 := by
  have := rounds_price_le 3 0 A (by norm_num)
  rw [LeanVM.Ram.Extractor.keccakFC.price_eq]
  link_norm
  omega

end

end LeanVM.Ram.Price.Ext
