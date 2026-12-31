/-
  LeanVM.Guest.B1.Sig.Codeword

  A codeword's groups as its check walks them: the digit values a group's dispatch takes, each
  chain's hinted start, and sums of digits.
-/

module

public import LeanVM.Guest.B1.Sig.XmssVerify
public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Core.Value.Tower
public import LeanVM.Core.Value.Bits
import LeanVM.Parameters.Generator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A codeword's groups

leanXMSS's digest is 20 bytes, and a group is one byte: its four digits, most significant first
(`byteDigit`). A group's dispatch takes the arm of its byte, its selector's exponent (`logG`, the
unique exponent below the arm count). The guest folds the groups' digit sums into a product of
powers of `g` (the product is `g ^ 160` exactly when the digits sum to the
target) and the bytes into one word, byte `g` at group `g` (`digest_word`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Value
open LeanVM.Protocol.Verifier LeanVM.Core.Value.Keccak

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}

/-! ## Exponents -/

open Classical in
/-- The exponent `k < bound` with `x = g^k` (`0` if none). -/
noncomputable def logG (x : E) (bound : Nat) : Nat :=
  ((List.range bound).find? fun k => decide (x = ofK (addressOfIndex k))).getD 0

theorem logG_eq {x : E} {k bound : Nat} (hk : k < bound) (hb : bound ≤ 2 ^ 64 - 1)
    (hx : x = ofK (addressOfIndex k)) : logG x bound = k := by
  classical
  unfold logG
  have hsome : ((List.range bound).find? fun k => decide (x = ofK (addressOfIndex k))).isSome := by
    rw [List.find?_isSome]
    exact ⟨k, List.mem_range.mpr hk, by simp [hx]⟩
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hsome
  rw [hk', Option.getD_some]
  have hmem := List.mem_of_find?_eq_some hk'
  have hp := List.find?_some hk'
  simp only [decide_eq_true_eq] at hp
  rw [hx] at hp
  have hk' := List.mem_range.mp hmem
  exact (gpow_injOn (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (ofK_injective hp)).symm

theorem logG_lt (x : E) {bound : Nat} (hb : 0 < bound) : logG x bound < bound := by
  unfold logG
  generalize hf : List.find? _ (List.range bound) = o
  cases o with
  | none => simpa using hb
  | some k => simpa using List.mem_range.mp (List.mem_of_find?_eq_some hf)

/-! ## Sums of digits -/

theorem eOfNat192_add_shift {S k s : Nat} (hS : S < 2 ^ s) :
    eOfNat192 S + eOfNat192 (2 ^ s * k) = eOfNat192 (S + 2 ^ s * k) := by
  rw [← eOfNat192_xor, Nat.xor_comm, two_pow_mul_xor hS, add_comm]

/-! ## The digest's bytes in a word -/

/-- The integer of bytes `v g < 256`, little endian, is below `256 ^ n`. -/
theorem sumPow_lt (v : Nat → Nat) {n : Nat} (hv : ∀ g < n, v g < 256) :
    ∑ g ∈ Finset.range n, v g * 2 ^ (8 * g) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 8 * (n + 1) = 8 * n + 8 by ring, pow_add]
    have h1 := ih fun g hg => hv g (by omega)
    have h2 := hv n (by omega)
    have h3 : v n ≤ 255 := by omega
    generalize 2 ^ (8 * n) = a at h1 ⊢
    have h4 : v n * a ≤ 255 * a := Nat.mul_le_mul_right a h3
    show _ < a * 256
    omega

/-- Byte `k` of the integer of bytes `v g`, `n` of them: `v k`, or zero past them. -/
theorem sumPow_byte (v : Nat → Nat) {n : Nat} (hv : ∀ g < n, v g < 256) (k : Nat) :
    (∑ g ∈ Finset.range n, v g * 2 ^ (8 * g)) / 256 ^ k % 256 = if k < n then v k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun g hg => hv g (by omega)
    have hlt := sumPow_lt v (n := n) fun g hg => hv g (by omega)
    have h2 : 2 ^ (8 * n) = 256 ^ n := by rw [pow_mul]; norm_num
    rw [h2] at hlt
    rw [Finset.sum_range_succ, h2]
    rcases Nat.lt_trichotomy k n with h | h | h
    · rw [ite_eq_left h] at ih
      rw [ite_eq_left (show k < n + 1 by omega)]
      have e : 256 ^ n = 256 ^ k * 256 ^ (n - k) := by rw [← pow_add]; congr 1; omega
      have hp : 256 ∣ 256 ^ (n - k) := dvd_pow_self _ (by omega)
      obtain ⟨c, hc⟩ := hp
      rw [show v n * 256 ^ n = 256 ^ k * (256 * (v n * c)) by rw [e, hc]; ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih
    · subst h
      rw [ite_eq_right (show ¬ k < k by omega)] at ih
      rw [ite_eq_left (show k < k + 1 by omega), Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (hv k (by omega))
    · rw [ite_eq_right (show ¬ k < n by omega)] at ih
      rw [ite_eq_right (show ¬ k < n + 1 by omega)]
      have h1 := hv n (by omega)
      have h3 : 256 ^ n * 256 ≤ 256 ^ k := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : v n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.div_eq_of_lt (by omega)]

/-- Sums of bytes at their places: `eOfNat192` adds them. -/
theorem sum_eOfNat192 (v : Nat → Nat) {n : Nat} (hv : ∀ g < n, v g < 256) :
    ∑ g ∈ Finset.range n, eOfNat192 (v g * 2 ^ (8 * g)) =
      eOfNat192 (∑ g ∈ Finset.range n, v g * 2 ^ (8 * g)) := by
  induction n with
  | zero => simp [eOfNat192_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih fun g hg => hv g (by omega),
      Nat.mul_comm (v n) (2 ^ (8 * n))]
    exact eOfNat192_add_shift (sumPow_lt v fun g hg => hv g (by omega))

/-- **The digest's word from the bytes the groups assemble** (`encoded`): each group's constant, its byte
`v g` at byte `g`, summed in the field, is the word of the value of the bytes `v g`. -/
theorem digest_word {v : Nat → Nat} (hv : ∀ g < 20, v g < 256) {enc : E}
    (h : enc = ∑ g ∈ Finset.range 20, eOfNat192 (v g * 2 ^ (8 * g))) :
    enc = valueWord ((List.range 20).map fun g => UInt8.ofNat (v g)) := by
  rw [h, sum_eOfNat192 v hv, eq_valueWord_iff (by simp)]
  refine ⟨wordHolds_eOfNat192 (by norm_num) (by
    have := sumPow_lt v hv
    norm_num at this ⊢
    exact this), ?_⟩
  rw [wordValue, firstBytes_eOfNat192 _ (by norm_num)]
  refine List.ext_getElem (by simp) fun k h1 _ => ?_
  rw [length_leBytes] at h1
  rw [getElem_leBytes, List.getElem_map, List.getElem_range, uint8_ofNat_eq_iff, sumPow_byte v hv k,
    ite_eq_left h1, Nat.mod_eq_of_lt (hv k h1)]

end
end LeanVM.Guest.B1.Sig
