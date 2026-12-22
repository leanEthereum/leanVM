module

public import Common.FieldBridge
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Set bits, as the Rust scans them

The ring switch reads a word's set bits by the loop
`while bits != 0 { i = bits.trailing_zeros(); …; bits &= bits - 1 }` (`transpose_s_hat`,
`RingWeight::apply`, `fold_1b_rows`): `scanBits` is that loop, and `scanBits_eq` proves it lists the
set bits in ascending order (`setBits`).

A word of `K` is the sum of its set bits as words, `Σ_i [a_i]·2^i` with `+` the exclusive or
(`K.eq_sum_bitWord`), and the sum of its set bits as powers of `x`, `Σ_i [a_i]·x^i`
(`K.eq_sum_bits`); a scalar of `E` is the sum of its coordinate basis elements at its set bits
(`E.eq_sum_basis`).
-/

@[expose] public section

namespace ProverAsm.Model.RingSwitch

open LeanVM.Parameters Finset

/-! ## The scan -/

/-- The loop `while bits != 0 { i = bits.trailing_zeros(); …; bits &= bits - 1 }`, run at most `n`
times: the indices `i` in the order it visits them. -/
def scanBits : Nat → UInt64 → List Nat
  | 0, _ => []
  | n + 1, bits =>
    if bits = 0 then [] else bits.toBitVec.ctz.toNat :: scanBits n (bits &&& (bits - 1))

/-- The set bits of a word, ascending. -/
def setBits (bits : UInt64) : List Nat := (List.range 64).filter (bits.toBitVec.getLsbD ·)

/-- `bits & (bits - 1)` clears the lowest set bit. -/
theorem getLsbD_and_sub_one {b : BitVec 64} (hb : b ≠ 0) (j : Nat) :
    (b &&& (b - 1#64)).getLsbD j = (b.getLsbD j && j != b.ctz.toNat) := by
  set t := b.ctz.toNat
  have hmod : b.toNat % 2 ^ (t + 1) = 2 ^ t := Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow, BitVec.testBit_toNat]
    rcases lt_trichotomy i t with h | rfl | h
    · simp [BitVec.getLsbD_false_of_lt_ctz h, show t ≠ i by omega]
    · simpa using BitVec.getLsbD_true_ctz_of_ne_zero hb
    · simp [show ¬i < t + 1 by omega, show t ≠ i by omega]
  obtain ⟨q, hq⟩ : ∃ q, b.toNat / 2 ^ (t + 1) = q := ⟨_, rfl⟩
  have hn : b.toNat = 2 ^ (t + 1) * q + 2 ^ t := by
    have := Nat.div_add_mod b.toNat (2 ^ (t + 1))
    rw [hq] at this
    omega
  have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hsub : (b - 1#64).toNat = 2 ^ (t + 1) * q + (2 ^ t - 1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.one_mod_two_pow (by omega : 0 < 64)]
    omega
  have hlt : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_succ (by omega)
  rw [BitVec.getLsbD_and, ← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hsub, hn,
    Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_two_pow_mul_add _ (by omega)]
  split
  · rw [Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h : t = j <;> simp [h]
  · simp [show j ≠ t by omega]

/-- The number of set bits. -/
def popcount (bits : UInt64) : Nat := (setBits bits).length

private theorem filter_range'_split (p q : Nat → Bool) (t : Nat) (hpt : p t = true)
    (hlt : ∀ j < t, p j = false) (hle : ∀ j ≤ t, q j = false) (hgt : ∀ j, t < j → p j = q j) :
    ∀ k s, s ≤ t → t < s + k → (List.range' s k).filter p = t :: (List.range' s k).filter q
  | 0, s, _, h => by omega
  | k + 1, s, hs, h => by
    rw [List.range'_succ, List.filter_cons, List.filter_cons]
    rcases Nat.lt_or_eq_of_le hs with hs | rfl
    · rw [hlt s hs, hle s hs.le]
      exact filter_range'_split p q t hpt hlt hle hgt k (s + 1) hs (by omega)
    · rw [hpt, hle s le_rfl]
      simp only [ite_true, Bool.false_eq_true, ite_false, List.cons.injEq, true_and]
      refine List.filter_congr fun j hj ↦ hgt j ?_
      rw [List.mem_range'_1] at hj
      omega

/-- The set bits of a nonzero word: the lowest, then those of the word with it cleared. -/
theorem setBits_of_ne {b : UInt64} (hb : b ≠ 0) :
    setBits b = b.toBitVec.ctz.toNat :: setBits (b &&& (b - 1)) := by
  have hb' : b.toBitVec ≠ 0 := fun h ↦ hb (UInt64.toBitVec_inj.mp h)
  have hlt : b.toBitVec.ctz.toNat < 64 := by
    have := BitVec.ctz_lt_iff_ne_zero.mpr hb'
    exact this
  unfold setBits
  rw [List.range_eq_range']
  refine filter_range'_split _ _ _ (BitVec.getLsbD_true_ctz_of_ne_zero hb')
    (fun j hj ↦ BitVec.getLsbD_false_of_lt_ctz hj) (fun j hj ↦ ?_) (fun j hj ↦ ?_) 64 0
    (Nat.zero_le _) (by omega)
  · rw [UInt64.toBitVec_and, UInt64.toBitVec_sub, UInt64.toBitVec_one, getLsbD_and_sub_one hb']
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · simp [BitVec.getLsbD_false_of_lt_ctz hj]
    · simp
  · rw [UInt64.toBitVec_and, UInt64.toBitVec_sub, UInt64.toBitVec_one, getLsbD_and_sub_one hb']
    simp [show j ≠ b.toBitVec.ctz.toNat by omega]

/-- **The scan lists the set bits, ascending**, given at least as many rounds as set bits. -/
theorem scanBits_eq : ∀ (n : Nat) (b : UInt64), popcount b ≤ n → scanBits n b = setBits b
  | 0, b, h => by
    have : setBits b = [] := List.length_eq_zero_iff.mp (by unfold popcount at h; omega)
    rw [this]; rfl
  | n + 1, b, h => by
    by_cases hb : b = 0
    · subst hb; rfl
    · have hs := setBits_of_ne hb
      rw [scanBits]
      simp only [hb, ↓reduceIte]
      rw [hs, scanBits_eq n _ (by unfold popcount at h ⊢; rw [hs, List.length_cons] at h; omega)]

theorem popcount_le (b : UInt64) : popcount b ≤ 64 := by
  unfold popcount setBits
  exact (List.length_filter_le _ _).trans (by simp)

/-- The scan of a word, run to its end. -/
theorem scanBits_64 (b : UInt64) : scanBits 64 b = setBits b := scanBits_eq 64 b (popcount_le b)

theorem mem_setBits {b : UInt64} {i : Nat} : i ∈ setBits b ↔ i < 64 ∧ b.toBitVec.getLsbD i := by
  simp [setBits]

/-- A sum over `List.range` is the `Finset` sum. -/
theorem sum_map_range {M : Type} [AddCommMonoid M] (n : Nat) (G : Nat → M) :
    ((List.range n).map G).sum = ∑ i ∈ range n, G i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- A sum over the set bits is the sum over all bits of the set ones. -/
theorem sum_setBits {M : Type} [AddCommMonoid M] (b : UInt64) (F : Nat → M) :
    ((setBits b).map F).sum = ∑ i : Fin 64, if b.toBitVec.getLsbD i then F i else 0 := by
  have hl : ∀ l : List Nat, ((l.filter (b.toBitVec.getLsbD ·)).map F).sum =
      (l.map fun i ↦ if b.toBitVec.getLsbD i then F i else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : b.toBitVec.getLsbD a <;> simp [h, ih]
  rw [setBits, hl, sum_map_range, Fin.sum_univ_eq_sum_range (fun i ↦ if b.toBitVec.getLsbD i then F i else 0)]

/-! ## Words as sums of their bits -/

/-- A `BF64` word is its bits packed by the powers of `x`. -/
private theorem bf64_eq_sum_bits (a : BF64) :
    a = ∑ i : Fin 64, if a.toBitVec.getLsbD i then g.toBF ^ (i : ℕ) else 0 := by
  apply BF64.toQuot_injective
  have hg : BF64.toQuot g.toBF = AdjoinRoot.root BF64.basePoly := by
    rw [show g.toBF = BF64.ofBitVec (BitVec.ofNat 64 2) from rfl, BF64.toQuot,
      BF64.toPolyBF64, BF64.toBitVec_ofBitVec,
      show BitVec.ofNat 64 2 = (1 <<< 1 : BitVec 64) by decide,
      BinaryField.toPoly_one_shiftLeft 1 (by norm_num), pow_one, AdjoinRoot.mk_X]
  have hsum : ∀ (s : Finset (Fin 64)) (f : Fin 64 → BF64),
      BF64.toQuot (∑ i ∈ s, f i) = ∑ i ∈ s, BF64.toQuot (f i) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BF64.toQuot_add, ih]
  rw [hsum]
  conv_lhs => rw [BF64.toQuot, BF64.toPolyBF64, BinaryField.toPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [BitVec.getLsb, BitVec.getLsbD]
  split
  · rw [map_pow, AdjoinRoot.mk_X, BF64.toQuot_npow, hg]
  · rw [map_zero, BF64.toQuot_zero]

/-- **A word of `K` is its bits packed by the powers of `x`**: `a = Σ_{i < 64} a_i · x^i`. -/
theorem K.eq_sum_bits (a : K) :
    a = ∑ i : Fin 64, if a.toBitVec.getLsbD i then g ^ (i : ℕ) else 0 := by
  apply K.toBF_injective
  have hmap : ∀ (f : Fin 64 → K), (∑ i, f i).toBF = ∑ i, (f i).toBF :=
    fun f ↦ map_sum K.ringEquivBF f Finset.univ
  rw [hmap]
  conv_lhs => rw [bf64_eq_sum_bits a.toBF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : a.toBitVec.getLsbD i = true
  · rw [ite_eq_left (show a.toBF.toBitVec.getLsbD i = true from h), ite_eq_left h, K.toBF_pow]
  · rw [ite_eq_right (show ¬a.toBF.toBitVec.getLsbD i = true from h), ite_eq_right h, K.toBF_zero]

/-- The word of bit `i` alone. -/
def K.bit (i : Nat) : K := K.ofLane ((1 : UInt64) <<< i.toUInt64)

theorem K.getLsbD_bit {i : Nat} (hi : i < 64) (j : Nat) :
    (K.bit i).toBitVec.getLsbD j = decide (j = i) := by
  simp only [K.bit, K.toBitVec_ofLane, UInt64.toBitVec_shiftLeft]
  simp [BitVec.getLsbD_shiftLeft, Nat.mod_eq_of_lt hi]
  by_cases h : j = i <;> simp [h] <;> omega

/-- **Bit `i` is `x^i`.** -/
theorem K.bit_eq_pow {i : Nat} (hi : i < 64) : K.bit i = g ^ i := by
  rw [K.eq_sum_bits (K.bit i), Finset.sum_eq_single ⟨i, hi⟩]
  · rw [K.getLsbD_bit hi]
    simp
  · intro j _ hj
    rw [K.getLsbD_bit hi, decide_eq_false (fun h ↦ hj (Fin.ext h))]
    rfl
  · simp

/-- **A word of `K` is the exclusive or of its set bits.** -/
theorem K.eq_sum_bit (a : K) :
    a = ∑ i : Fin 64, if a.toBitVec.getLsbD i then K.bit i else 0 := by
  conv_lhs => rw [K.eq_sum_bits a]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [K.bit_eq_pow i.isLt]

end ProverAsm.Model.RingSwitch

end
