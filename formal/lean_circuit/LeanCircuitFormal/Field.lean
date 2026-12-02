module

public import LeanCircuitFormal.Spec.Circuit
public import Statement.Field
public import Mathlib.GroupTheory.OrderOfElement
import LeanCircuitFormal.Field.Words
import Mathlib.Tactic.NormNum.Prime

/-!
# The generator's words as field elements

The generator computes on `UInt64` words (`LeanCircuit.mulKWord`, `LeanCircuit.gpowWord`); the
relation reads a word as an element of `K` (`word`). Addition is XOR and the word product is the
field's, so the generator's constants are the field elements the relation reads; `g = x` has order
`2^64 - 1`, so distinct exponents below it give distinct identifiers.
-/

@[expose] public section

namespace LeanCircuitFormal

open LeanCircuit

/-! ## Words as field elements -/

theorem word_injective : Function.Injective word := fun _ _ h =>
  UInt64.toBitVec_inj.mp (congrArg BF64.toBitVec h)

theorem word_inj {a b : UInt64} : word a = word b ↔ a = b := word_injective.eq_iff

theorem word_zero : word 0 = 0 := rfl

theorem word_one : word 1 = 1 := rfl

theorem word_eq_zero_iff {a : UInt64} : word a = 0 ↔ a = 0 := by
  rw [← word_zero, word_inj]

theorem word_xor (a b : UInt64) : word (a ^^^ b) = word a + word b := rfl

theorem word_mulKWord (a b : UInt64) : word (mulKWord a b) = word a * word b :=
  Words.ofUInt64_mulKWord a b

theorem word_powKWord (a e : UInt64) : word (powKWord a e) = word a ^ e.toNat :=
  Words.ofUInt64_powKWord a e

/-- Multiplying by `x^k` without overflow is the integer shift. -/
theorem word_mul_two_pow {a k : Nat} (h : a * 2 ^ k < 2 ^ 64) :
    word (a * 2 ^ k).toUInt64 = word a.toUInt64 * word 2 ^ k :=
  Words.ofUInt64_mul_two_pow h

/-- The generator word is the statement's generator `g = x`. -/
theorem word_two : word 2 = LeanVM.Parameters.g := rfl

theorem word_gpowWord (e : UInt64) : word (gpowWord e) = word 2 ^ (e.toNat % (2 ^ 64 - 1)) :=
  Words.ofUInt64_gpowWord e

/-! ## The order of `x`

`|K^×| = 2^64 - 1 = 3·5·17·257·641·65537·6700417`; `x^(2^64-1) = 1` is Lagrange, and
`x^((2^64-1)/p) ≠ 1` for the seven primes is one kernel evaluation (the certificate of
`LeanVM.Parameters.orderOf_g`). -/

theorem card_sub_one_factorization :
    (2 : ℕ) ^ 64 - 1 = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417 := by norm_num

theorem word_two_ne_zero : word 2 ≠ 0 := by decide

theorem word_two_pow_card_sub_one : word 2 ^ (2 ^ 64 - 1) = 1 := by
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one (word 2) word_two_ne_zero
  -- `simp only`, not `rw`: a goal mentioning `Fintype.card K` makes the elaborator enumerate `K`.
  simp only [BF64.card_bf64] at h
  exact h

private theorem word_two_pow_div_primes_ne_one :
    word 2 ^ ((2 ^ 64 - 1) / 3) ≠ 1 ∧
    word 2 ^ ((2 ^ 64 - 1) / 5) ≠ 1 ∧
    word 2 ^ ((2 ^ 64 - 1) / 17) ≠ 1 ∧
    word 2 ^ ((2 ^ 64 - 1) / 257) ≠ 1 ∧
    word 2 ^ ((2 ^ 64 - 1) / 641) ≠ 1 ∧
    word 2 ^ ((2 ^ 64 - 1) / 65537) ≠ 1 ∧
    word 2 ^ ((2 ^ 64 - 1) / 6700417) ≠ 1 := by
  decide +kernel

theorem orderOf_word_two : orderOf (word 2) = 2 ^ 64 - 1 := by
  obtain ⟨h3, h5, h17, h257, h641, h65537, h6700417⟩ := word_two_pow_div_primes_ne_one
  refine orderOf_eq_of_pow_and_pow_div_prime word_two_pow_card_sub_one fun p hp hdvd ↦ ?_
  rw [card_sub_one_factorization] at hdvd
  simp only [Nat.Prime.dvd_mul hp, or_assoc] at hdvd
  rcases hdvd with h | h | h | h | h | h | h <;>
    rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]
  exacts [h3, h5, h17, h257, h641, h65537, h6700417]

theorem gpow_inj {a b : Nat} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1)
    (h : word 2 ^ a = word 2 ^ b) : a = b := by
  rw [← orderOf_word_two] at ha hb
  exact pow_injOn_Iio_orderOf ha hb h

theorem word_two_pow_ne_zero (n : Nat) : word 2 ^ n ≠ 0 := pow_ne_zero n word_two_ne_zero

theorem word_two_pow_mod (n : Nat) : word 2 ^ (n % (2 ^ 64 - 1)) = word 2 ^ n := by
  rw [← orderOf_word_two]
  exact pow_mod_orderOf _ n

theorem word_gpowWord_mul (a b : UInt64) :
    word (gpowWord a) * word (gpowWord b) = word 2 ^ (a.toNat + b.toNat) := by
  rw [word_gpowWord, word_gpowWord, word_two_pow_mod, word_two_pow_mod, pow_add]

theorem word_gpowWord_ne_zero (e : UInt64) : word (gpowWord e) ≠ 0 := by
  rw [word_gpowWord]
  exact word_two_pow_ne_zero _

theorem word_gpowWord_inj {a b : UInt64} (ha : a.toNat < 2 ^ 64 - 1) (hb : b.toNat < 2 ^ 64 - 1)
    (h : word (gpowWord a) = word (gpowWord b)) : a = b := by
  rw [word_gpowWord, word_gpowWord, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact UInt64.toNat_inj.mp (gpow_inj ha hb h)

theorem word_invKWord (a : UInt64) : word (invKWord a) = (word a)⁻¹ := by
  rw [invKWord, word_powKWord, show (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 2 ^ 64 - 2 from rfl]
  by_cases h : word a = 0
  · rw [h, inv_zero, zero_pow (by norm_num)]
  · have : Fintype K := Fintype.ofFinite K
    have h1 := FiniteField.pow_card_sub_one_eq_one (word a) h
    simp only [BF64.card_bf64] at h1
    rw [show 2 ^ 64 - 1 = (2 ^ 64 - 2) + 1 by norm_num, pow_succ] at h1
    exact eq_inv_of_mul_eq_one_left h1

end LeanCircuitFormal

end
