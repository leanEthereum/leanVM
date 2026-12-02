module

public import LeanCircuitFormal.Xmss.Links
import LeanCircuitFormal.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Layer `g`'s chains: the codeword digits and the chain walks

Row `k` of layer `g` (row `64g + k` of `xmss chains`) multiplies the product by `g^d` and shifts
its half's accumulator by `x^2`, adding `d`, for its code's digit `d`; chain `63 - k` sits on row
`k ≥ 6`. The product ends at `g^124`, so the digits sum to `124 = 106 + 3·6`; the accumulators end
at the base-4 numbers of the digits.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

namespace ChainsSem

/-! ## Base-4 numbers -/

/-- The base-4 number of the digits `d lo, ..., d (lo + n - 1)`, most significant first. -/
def baseNum (d : Nat → Nat) (lo n : Nat) : Nat :=
  ∑ t ∈ Finset.range n, d (lo + n - 1 - t) * 4 ^ t

theorem baseNum_zero (d : Nat → Nat) (lo : Nat) : baseNum d lo 0 = 0 := rfl

theorem baseNum_succ (d : Nat → Nat) (lo n : Nat) :
    baseNum d lo (n + 1) = 4 * baseNum d lo n + d (lo + n) := by
  unfold baseNum
  rw [Finset.sum_range_succ', Finset.mul_sum, show lo + (n + 1) - 1 - 0 = lo + n by omega,
    pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  rw [show lo + (n + 1) - 1 - (t + 1) = lo + n - 1 - t by omega, pow_succ]
  ring

theorem baseNum_lt {d : Nat → Nat} (hd : ∀ m, d m < 4) (lo n : Nat) : baseNum d lo n < 4 ^ n := by
  induction n with
  | zero => simp [baseNum]
  | succ n ih =>
    rw [baseNum_succ, pow_succ]
    have := hd (lo + n)
    generalize baseNum d lo n = b at *
    generalize 4 ^ n = p at *
    omega

theorem four_mul_add_eq_xor (N : Nat) {d : Nat} (hd : d < 4) : 4 * N + d = 4 * N ^^^ d := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hd' : d < 2 ^ 2 := hd
  rw [show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_two_pow_mul_add _ hd', Nat.testBit_xor,
    Nat.testBit_two_pow_mul]
  by_cases hi : i < 2
  · simp [hi, show ¬ 2 ≤ i by omega]
  · have : d < 2 ^ i := lt_of_lt_of_le hd' (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [hi, show 2 ≤ i by omega, Nat.testBit_lt_two_pow this]

theorem toUInt64_xor (a b : Nat) : a.toUInt64 ^^^ b.toUInt64 = (a ^^^ b).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_xor, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.xor_mod_two_pow.symm

/-! ## Words -/

theorem word_gpow_nat (n : Nat) (h : n < 2 ^ 64 - 1) : word (gpowWord n.toUInt64) = word 2 ^ n := by
  rw [word_gpowWord, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem word_four : word 4 = word 2 ^ 2 := by
  have h : word ((1 * 2 ^ 2 : Nat).toUInt64) = word ((1 : Nat).toUInt64) * word 2 ^ 2 :=
    word_mul_two_pow (by norm_num)
  exact h.trans (by rw [show (1 : Nat).toUInt64 = 1 from rfl, word_one, one_mul])

theorem word_four_xor_one : word (4 ^^^ 1) = word 2 ^ 2 + 1 := by
  rw [word_xor, word_four, word_one]

theorem word_horner {N d : Nat} (hN : N < 4 ^ 31) (hd : d < 4) :
    word N.toUInt64 * word 2 ^ 2 + word d.toUInt64 = word (4 * N + d).toUInt64 := by
  rw [← word_mul_two_pow (by norm_num at hN ⊢; omega), ← word_xor, toUInt64_xor,
    four_mul_add_eq_xor N hd, show N * 2 ^ 2 = 4 * N by ring]

/-! ## A chain row's code -/

section Row

variable {z : Nat} {r : Row}

theorem code_cases (h : ChainsRow z r) :
    (r 3 = 0 ∧ r 4 = 0 ∧ r 5 = 0) ∨ (r 3 = 0 ∧ r 4 = 0 ∧ r 5 = 1) ∨
      (r 3 = 0 ∧ r 4 = 1 ∧ r 5 = 1) ∨ (r 3 = 1 ∧ r 4 = 1 ∧ r 5 = 1) := by
  have c01 := h.code01
  have c12 := h.code12
  rcases h.code_bool 0 (by norm_num) with h3 | h3 <;>
    rcases h.code_bool 1 (by norm_num) with h4 | h4 <;>
    rcases h.code_bool 2 (by norm_num) with h5 | h5 <;>
    simp only [Nat.add_zero, Nat.reduceAdd] at h3 h4 h5 <;> simp_all

/-- A chain row's digit: `g^d`, the digit word, and the steps its code opens. -/
theorem row_digit (h : ChainsRow z r) :
    gDigitK (r 3) (r 4) (r 5) = word 2 ^ (codeDigit r).val ∧
      digitK (r 3) (r 4) (r 5) = word (codeDigit r).val.toUInt64 ∧
      ∀ s < 3, (codeDigit r).val ≤ s → r (3 + s) = 1 := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have hx : (0 : K) ≠ 1 := zero_ne_one
  have g0 : word (gpowWord 0) = 1 := (word_gpow_nat 0 (by norm_num)).trans (pow_zero _)
  have g1 : word (gpowWord 1) = word 2 := (word_gpow_nat 1 (by norm_num)).trans (pow_one _)
  have g2 : word (gpowWord 2) = word 2 ^ 2 := word_gpow_nat 2 (by norm_num)
  have g3 : word (gpowWord 3) = word 2 ^ 3 := word_gpow_nat 3 (by norm_num)
  have w3 : word ((3 : Nat).toUInt64) = word 2 + 1 := by
    rw [show (3 : Nat).toUInt64 = 2 ^^^ 1 from rfl, word_xor, word_one]
  have w2 : word ((2 : Nat).toUInt64) = word 2 := rfl
  have w1 : word ((1 : Nat).toUInt64) = 1 := rfl
  have w0 : word ((0 : Nat).toUInt64) = 0 := rfl
  simp only [gDigitK, digitK, word_xor, g0, g1, g2, g3]
  rcases code_cases h with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
  · have hd : (codeDigit r).val = 3 := by simp [codeDigit, h3, h4, h5, hx]
    rw [hd, w3, h3, h4, h5]
    exact ⟨by ring, by ring, fun s hs hds ↦ by omega⟩
  · have hd : (codeDigit r).val = 2 := by simp [codeDigit, h3, h4, h5, hx]
    rw [hd, w2, h3, h4, h5]
    refine ⟨by linear_combination word 2 ^ 3 * two, by linear_combination two,
      fun s hs hds ↦ ?_⟩
    obtain rfl : s = 2 := by omega
    exact h5
  · have hd : (codeDigit r).val = 1 := by simp [codeDigit, h3, h4, hx]
    rw [hd, w1, h3, h4, h5]
    refine ⟨by linear_combination (word 2 ^ 3 + word 2 ^ 2) * two,
      by linear_combination (1 + word 2) * two, fun s hs hds ↦ ?_⟩
    rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
    exacts [h4, h5]
  · have hd : (codeDigit r).val = 0 := by simp [codeDigit, h3]
    rw [hd, w0, h3, h4, h5]
    refine ⟨by linear_combination (word 2 ^ 3 + word 2 ^ 2 + word 2) * two,
      by linear_combination (2 + word 2) * two, fun s hs _ ↦ ?_⟩
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    exacts [h3, h4, h5]

theorem accLowK_lo (r : Row) (h : z % 64 < 32) : accLowK z r = r 15 := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have e1 : ind (z % 64 < 32) = 1 := ite_eq_left h
  have e2 : ind (¬ z % 64 < 32 ∧ chainActive z) = 0 := ite_eq_right (by unfold chainActive; omega)
  rw [accLowK, e1, e2]
  linear_combination (r 15 * word (4 ^^^ 1)) * two

theorem accLowK_hi (r : Row) (h : 32 ≤ z % 64) :
    accLowK z r = r 15 * word 2 ^ 2 + digitK (r 3) (r 4) (r 5) := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have e1 : ind (z % 64 < 32) = 0 := ite_eq_right (by omega)
  have e2 : ind (¬ z % 64 < 32 ∧ chainActive z) = 1 := ite_eq_left (by unfold chainActive; omega)
  rw [accLowK, e1, e2, word_four_xor_one]
  linear_combination r 15 * two

theorem accHighK_idle (r : Row) (h : z % 64 < 6) : accHighK z r = r 16 * word 2 ^ 2 := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have e1 : ind (z % 64 < 32) = 1 := ite_eq_left (by omega)
  have e2 : ind (z % 64 < 32 ∧ chainActive z) = 0 := ite_eq_right (by unfold chainActive; omega)
  rw [accHighK, e1, e2, word_four_xor_one]
  linear_combination r 16 * two

theorem accHighK_act (r : Row) (h6 : 6 ≤ z % 64) (h : z % 64 < 32) :
    accHighK z r = r 16 * word 2 ^ 2 + digitK (r 3) (r 4) (r 5) := by
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have e1 : ind (z % 64 < 32) = 1 := ite_eq_left h
  have e2 : ind (z % 64 < 32 ∧ chainActive z) = 1 := ite_eq_left (by unfold chainActive; omega)
  rw [accHighK, e1, e2, word_four_xor_one]
  linear_combination r 16 * two

theorem accHighK_hi (r : Row) (h : 32 ≤ z % 64) : accHighK z r = r 16 := by
  have e1 : ind (z % 64 < 32) = 0 := ite_eq_right (by omega)
  have e2 : ind (z % 64 < 32 ∧ chainActive z) = 0 := ite_eq_right (by omega)
  rw [accHighK, e1, e2]
  ring

end Row

/-! ## A layer's rows -/

section Layer

variable {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256}

/-- The digit row `k` of layer `g` opens. -/
def dig (C : Nat → Nat → Nat → K) (g k : Nat) : Nat := (codeDigit (C 0 (64 * g + k))).val

theorem dig_lt {g k : Nat} : dig C g k < 4 := (codeDigit _).isLt

/-- What row `k` of layer `g` holds: the product and accumulators of the rows before it, and the
layer's first row's key. -/
structure LayerInv (C : Nat → Nat → Nat → K) (g k : Nat) : Prop where
  prod : C 0 (64 * g + k) 14 = word 2 ^ ∑ m ∈ Finset.range k, dig C g m
  low : C 0 (64 * g + k) 15 = word (baseNum (dig C g) 32 (k - 32)).toUInt64
  high : C 0 (64 * g + k) 16 = word (baseNum (dig C g) 6 (min k 32 - 6)).toUInt64
  key : ∀ i < 3, C 0 (64 * g + k) i = C 0 (64 * g) i

theorem layer_next {g k : Nat} (hrow : ChainsRow (64 * g + k) (C 0 (64 * g + k))) (hk : k < 64)
    (I : LayerInv C g k) :
    C 0 (64 * g + k) 14 * gDigitK (C 0 (64 * g + k) 3) (C 0 (64 * g + k) 4) (C 0 (64 * g + k) 5) =
        word 2 ^ ∑ m ∈ Finset.range (k + 1), dig C g m ∧
      accLowK (64 * g + k) (C 0 (64 * g + k)) =
        word (baseNum (dig C g) 32 (k + 1 - 32)).toUInt64 ∧
      accHighK (64 * g + k) (C 0 (64 * g + k)) =
        word (baseNum (dig C g) 6 (min (k + 1) 32 - 6)).toUInt64 := by
  obtain ⟨hg, hD, -⟩ := row_digit hrow
  have hdk : (codeDigit (C 0 (64 * g + k))).val = dig C g k := rfl
  rw [hdk] at hg hD
  have hb : ∀ lo n, n ≤ 31 → baseNum (dig C g) lo n < 4 ^ 31 := fun lo n hn ↦
    lt_of_lt_of_le (baseNum_lt (fun _ ↦ dig_lt) lo n) (Nat.pow_le_pow_right (by norm_num) hn)
  refine ⟨?_, ?_, ?_⟩
  · rw [I.prod, hg, Finset.sum_range_succ, pow_add]
  · by_cases hk32 : k < 32
    · rw [accLowK_lo _ (by omega), I.low, show k + 1 - 32 = k - 32 by omega]
    · rw [accLowK_hi _ (by omega), I.low, hD, show k + 1 - 32 = k - 32 + 1 by omega, baseNum_succ,
        show 32 + (k - 32) = k by omega]
      exact word_horner (hb _ _ (by omega)) dig_lt
  · rcases lt_or_ge k 6 with h6 | h6
    · rw [accHighK_idle _ (by omega), I.high, show min k 32 - 6 = 0 by omega,
        show min (k + 1) 32 - 6 = 0 by omega, baseNum_zero]
      exact zero_mul _
    · by_cases hk32 : k < 32
      · rw [accHighK_act _ (by omega) (by omega), I.high, hD,
          show min (k + 1) 32 - 6 = min k 32 - 6 + 1 by omega, baseNum_succ,
          show 6 + (min k 32 - 6) = k by omega]
        exact word_horner (hb _ _ (by omega)) dig_lt
      · rw [accHighK_hi _ (by omega), I.high, show min (k + 1) 32 = min k 32 by omega]

theorem layer_inv (L : Links C pi) {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    ∀ k ≤ 63, LayerInv C (2 * j + θ) k
  | 0, _ => by
    obtain ⟨h14, h15, h16, -, -, -⟩ := L.chainFirst j hj θ hθ
    refine ⟨?_, ?_, ?_, fun _ _ ↦ rfl⟩
    · rw [Nat.add_zero, h14, Finset.sum_range_zero, pow_zero]
    · rw [Nat.add_zero, h15]
      rfl
    · rw [Nat.add_zero, h16]
      rfl
  | k + 1, hk => by
    have I := layer_inv L hj hθ k (by omega)
    have hz : 64 * (2 * j + θ) + k < 2048 := by omega
    obtain ⟨n14, n15, n16, nkey⟩ := L.chainNext _ hz (by omega)
    obtain ⟨p, lo, hi⟩ := layer_next (L.chainsRow _ hz) (by omega) I
    exact ⟨n14.trans p, n15.trans lo, n16.trans hi, fun i hi3 ↦ (nkey i hi3).trans (I.key i hi3)⟩

theorem dig_idle (L : Links C pi) {g m : Nat} (hg : g < 32) (hm : m < 6) : dig C g m = 3 := by
  have hrow := L.chainsRow (64 * g + m) (by omega)
  have e : ind (chainActive (64 * g + m)) = 0 := ite_eq_right (by unfold chainActive; omega)
  have hc : ∀ s < 3, C 0 (64 * g + m) (3 + s) = 0 := fun s hs ↦ by
    have h := hrow.idle s hs
    rwa [e, zero_add, one_mul] at h
  have hx : (0 : K) ≠ 1 := zero_ne_one
  have h3 := hc 0 (by norm_num)
  have h4 := hc 1 (by norm_num)
  have h5 := hc 2 (by norm_num)
  simp only [Nat.add_zero, Nat.reduceAdd] at h3 h4 h5
  simp [dig, codeDigit, h3, h4, h5, hx]

end Layer

end ChainsSem

open ChainsSem in
/-- **The chains of layer `g = 2j + θ`**: the message digest's lanes hold the base-4 digits the
codes open, which sum to 106, and every opened step is a chain hash. -/
theorem chains_layer {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    (unw (C 2 j (14 + 2 * θ))).toNat =
        ∑ i : Fin 32, (layerDigits C (2 * j + θ) ⟨i.val, by omega⟩).val * 4 ^ i.val ∧
      (unw (C 2 j (15 + 2 * θ))).toNat =
        ∑ i : Fin 26, (layerDigits C (2 * j + θ) ⟨32 + i.val, by omega⟩).val * 4 ^ i.val ∧
      ∑ i, (layerDigits C (2 * j + θ) i).val = 106 ∧
      ∀ i (s : Nat), (layerDigits C (2 * j + θ) i).val ≤ s → s < 3 →
        layerValues C (2 * j + θ) i (s + 1) = Hash.h16 [(sigPP C j).1, (sigPP C j).2,
          ((sigKey C j θ).toUInt64 ^^^ address 1 0 (layerHi θ) 0) ^^^ (s.toUInt64 <<< 61), 0,
          (layerValues C (2 * j + θ) i s).1, (layerValues C (2 * j + θ) i s).2, i.val.toUInt64, 0] := by
  have hg : 64 * (2 * j + θ) + 63 < 2048 := by omega
  obtain ⟨p, lo, hi⟩ := layer_next (L.chainsRow _ hg) (by omega) (layer_inv L hj hθ 63 le_rfl)
  obtain ⟨l14, l15, l16, -, -, -⟩ := L.chainLast j hj θ hθ
  have toNat_base : ∀ lo n, n ≤ 32 →
      (unw (word (baseNum (dig C (2 * j + θ)) lo n).toUInt64)).toNat =
        baseNum (dig C (2 * j + θ)) lo n := fun lo n hn ↦ by
    rw [unw_word, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le (baseNum_lt (fun _ ↦ dig_lt) lo n)
      ((Nat.pow_le_pow_right (by norm_num) hn).trans (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← l15, lo, toNat_base _ _ (by norm_num), baseNum,
      ← Fin.sum_univ_eq_sum_range (fun t ↦ dig C (2 * j + θ) (32 + (63 + 1 - 32) - 1 - t) * 4 ^ t)]
    rfl
  · rw [← l16, hi, toNat_base _ _ (by norm_num), baseNum,
      ← Fin.sum_univ_eq_sum_range
        (fun t ↦ dig C (2 * j + θ) (6 + (min (63 + 1) 32 - 6) - 1 - t) * 4 ^ t)]
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    have := i.isLt
    simp only [layerDigits, chainRow, dig]
    rw [show 6 + (min (63 + 1) 32 - 6) - 1 - i.val = 63 - (32 + i.val) by omega]
  · have hsum : ∑ m ∈ Finset.range 64, dig C (2 * j + θ) m = 124 := by
      have h := p.symm.trans l14
      rw [show gpowWord 124 = gpowWord (124 : Nat).toUInt64 from rfl,
        word_gpow_nat 124 (by norm_num)] at h
      have hb : ∑ m ∈ Finset.range 64, dig C (2 * j + θ) m ≤ 192 :=
        calc _ ≤ ∑ _m ∈ Finset.range 64, 3 :=
              Finset.sum_le_sum fun m _ ↦ Nat.le_of_lt_succ dig_lt
          _ = 192 := by simp
      exact gpow_inj (by omega) (by norm_num) h
    have hidle : ∑ m ∈ Finset.range 6, dig C (2 * j + θ) m = 18 := by
      rw [Finset.sum_congr rfl fun m hm ↦ dig_idle L (by omega) (Finset.mem_range.mp hm)]
      simp
    rw [show 64 = 6 + 58 from rfl, Finset.sum_range_add, hidle] at hsum
    show ∑ i : Fin 58, dig C (2 * j + θ) (63 - i.val) = 106
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ dig C (2 * j + θ) (63 - t)) 58,
      ← Finset.sum_range_reflect]
    rw [Finset.sum_congr rfl fun t ht ↦ by
      rw [show 63 - (58 - 1 - t) = 6 + t by have := Finset.mem_range.mp ht; omega]]
    omega
  · intro i s hs hs3
    have hi := i.isLt
    have hz : chainRow (2 * j + θ) i < 2048 := by unfold chainRow; omega
    have I := layer_inv L hj hθ (63 - i.val) (by omega)
    obtain ⟨-, -, hcode⟩ := row_digit (L.chainsRow _ hz)
    have call := L.chainStep _ hz s hs3 (hcode s hs3 hs)
    obtain ⟨-, -, -, f0, f1, f2⟩ := L.chainFirst j hj θ hθ
    have k0 := (I.key 0 (by norm_num)).trans f0
    have k1 := (I.key 1 (by norm_num)).trans f1
    have k2 := (I.key 2 (by norm_num)).trans f2
    have hk6 : chainActive (chainRow (2 * j + θ) i) := by unfold chainActive chainRow; omega
    have hmod : chainRow (2 * j + θ) i % 64 = 63 - i.val := by unfold chainRow; omega
    have ht : (if chainActive (chainRow (2 * j + θ) i) then 63 - chainRow (2 * j + θ) i % 64
        else 0) = i.val := by
      rw [ite_eq_left hk6, hmod]
      omega
    have hmsg : chainMsg (chainRow (2 * j + θ) i) (C 0 (chainRow (2 * j + θ) i)) s =
        [unw (C 2 j 2), unw (C 2 j 3),
          (unw (C 2 j (8 + θ)) ^^^ address 1 0 (layerHi θ) 0) ^^^ (s.toUInt64 <<< 61), 0,
          unw (C 0 (chainRow (2 * j + θ) i) (6 + 2 * s)),
          unw (C 0 (chainRow (2 * j + θ) i) (7 + 2 * s)), i.val.toUInt64, 0].map word := by
      simp only [chainMsg, List.map, ht, k0, k1, k2, sigChainKey, TWEAK_CHAIN, word_xor, word_unw,
        word_zero]
    rw [hmsg] at call
    have hc := kcall_h16 (by simp) call
    have hk : (sigKey C j θ).toUInt64 = unw (C 2 j (8 + θ)) := by
      simp only [sigKey, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    rw [hk]
    show (unw (C 0 (chainRow (2 * j + θ) i) (6 + 2 * (s + 1))),
      unw (C 0 (chainRow (2 * j + θ) i) (7 + 2 * (s + 1)))) = _
    rw [show 6 + 2 * (s + 1) = 8 + 2 * s + 0 by omega,
      show 7 + 2 * (s + 1) = 8 + 2 * s + 1 by omega, hc]
    rfl

end LeanCircuitFormal.Xmss

end
