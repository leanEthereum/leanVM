/-
  Common.FieldBits

  The words of `K = GF(2^64)` (`Spec.Common.Field`) as bits; the limb view of `E` and its
  arithmetic are `Common.Field`'s.
-/

module

public import Common.Field
import Common.FieldBridgeK

/-!
# The words of `K`

`K.ofBits` is injective below `2^64`, turns `xor` into `+`, and the word with bits `v` is
`Σ_c v_c · x^c`. The word `2^s · v` of degree below `64` is the product of the words `2^s` and `v`
(`ofBits_two_pow_mul`), so `g^a` is the word `2^a` (`g_pow_eq_ofBits`).
-/

namespace Common.Parameters

@[expose] public section

/-- `K.ofBits 0 = 0`. -/
theorem K.ofBits_zero : K.ofBits 0 = 0 := rfl

/-- `K.ofBits 1 = 1`. -/
theorem K.ofBits_one : K.ofBits 1 = 1 := rfl

/-- `K.ofBits` reads only the low `64` bits. -/
theorem K.ofBits_mod (n : ℕ) : K.ofBits (n % 2 ^ 64) = K.ofBits n :=
  K.ext (BitVec.eq_of_toNat_eq (by simp))

/-- A word below `2^64` is read back exactly. -/
theorem K.toNat_ofBits {n : ℕ} (hn : n < 2 ^ 64) : (K.ofBits n).toBitVec.toNat = n := by
  simpa using hn

/-- Every element is the word of its bits. -/
theorem K.ofBits_toNat (a : K) : K.ofBits a.toBitVec.toNat = a := by
  apply K.ext
  simp

/-- Words below `2^64` are distinct field elements. -/
theorem K.ofBits_injOn : Set.InjOn K.ofBits {n | n < 2 ^ 64} := by
  intro a ha b hb h
  rw [← K.toNat_ofBits ha, ← K.toNat_ofBits hb, h]

/-- A word below `2^64` is zero only when it is `0`. -/
theorem K.ofBits_eq_zero_iff {n : ℕ} (hn : n < 2 ^ 64) : K.ofBits n = 0 ↔ n = 0 :=
  ⟨fun h ↦ K.ofBits_injOn (show n < 2 ^ 64 from hn) (show 0 < 2 ^ 64 by norm_num) h,
    fun h ↦ h ▸ K.ofBits_zero⟩

/-- Below `2^i`, adding `2^i` sets a bit that is clear: it is the exclusive or. -/
theorem two_pow_add_eq_xor {i v : ℕ} (hv : v < 2 ^ i) : 2 ^ i + v = 2 ^ i ^^^ v := by
  have h := Nat.two_pow_add_eq_or_of_lt hv 1
  rw [mul_one] at h
  rw [h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : i = j
  · subst hj
    simp [Nat.testBit_lt_two_pow hv]
  · simp [hj]

/-- Sum in `K` is bitwise exclusive or of words. -/
theorem K.ofBits_xor (a b : ℕ) : K.ofBits (a ^^^ b) = K.ofBits a + K.ofBits b := by
  apply K.ext
  simp only [K.toBitVec_ofBits, K.toBitVec_add, BitVec.ofNat_xor]

/-- `x_{2^i + v} = x^i + x_v` for `v < 2^i`. -/
theorem K.ofBits_two_pow_add {i v : ℕ} (hv : v < 2 ^ i) :
    K.ofBits (2 ^ i + v) = K.ofBits (2 ^ i) + K.ofBits v := by
  rw [two_pow_add_eq_xor hv, K.ofBits_xor]

/-- The word with bits `v` is `Σ_c v_c · x^c`. -/
theorem K.ofBits_eq_sum {i v : ℕ} (hv : v < 2 ^ i) :
    K.ofBits v = ∑ c ∈ Finset.range i, if v.testBit c then K.ofBits (2 ^ c) else 0 := by
  induction i generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa using hv
    simp [K.ofBits_zero]
  | succ i ih =>
    rw [Finset.sum_range_succ]
    by_cases hb : v.testBit i
    · have hlt : v - 2 ^ i < 2 ^ i := by
        have := Nat.ge_two_pow_of_testBit hb
        rw [pow_succ] at hv
        omega
      have hv' : v = 2 ^ i + (v - 2 ^ i) := by
        have := Nat.ge_two_pow_of_testBit hb
        omega
      have hbits : ∀ c < i, v.testBit c = (v - 2 ^ i).testBit c := by
        intro c hc
        conv_lhs => rw [hv']
        exact Nat.testBit_two_pow_add_gt hc _
      have hb' : (2 ^ i + (v - 2 ^ i)).testBit i = true := by rw [← hv']; exact hb
      rw [hv', K.ofBits_two_pow_add hlt, ih hlt, hb']
      simp only [ite_true]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← hv', hbits c (Finset.mem_range.mp hc)]
    · have hlt : v < 2 ^ i := by
        by_contra h
        have h1 : 2 ^ i ≤ v := not_lt.mp h
        have : v.testBit i = true := by
          have hv2 : v - 2 ^ i < 2 ^ i := by rw [pow_succ] at hv; omega
          have := Nat.testBit_two_pow_add_eq (v - 2 ^ i) i
          rw [Nat.add_sub_cancel' h1, Nat.testBit_lt_two_pow hv2] at this
          simpa using this
        exact hb this
      simp only [Bool.not_eq_true] at hb
      rw [ih hlt, hb]
      simp

/-- The word `2^s` is `1 <<< s`. -/
private theorem ofNat_two_pow_mul {s v : ℕ} :
    BitVec.ofNat 64 (2 ^ s * v) = BitVec.ofNat 64 v <<< s := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

/-- **No reduction**: `x^s · v` for `v` of degree below `64 - s` is the shifted word, the
product the guest's query positions (`decode_query_bits`) rely on. -/
theorem ofBits_two_pow_mul {s v : ℕ} (h : 2 ^ s * v < 2 ^ 64) :
    K.ofBits (2 ^ s) * K.ofBits v = K.ofBits (2 ^ s * v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [K.ofBits_zero, mul_zero, Nat.mul_zero, K.ofBits_zero]
  have hs : s < 64 := by
    by_contra hs
    have : 2 ^ 64 ≤ 2 ^ s * v :=
      le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hs)) (Nat.le_mul_of_pos_right _ hv)
    omega
  apply K.toBF_injective
  rw [K.toBF_mul, K.toBF_ofBits, K.toBF_ofBits, K.toBF_ofBits]
  apply BF64.toQuot_injective
  rw [BF64.toQuot_mul]
  simp only [BF64.toQuot, BF64.toPolyBF64, BF64.toBitVec_ofBitVec, ofNat_two_pow_mul]
  have hx : BinaryField.toPoly (BitVec.ofNat 64 (2 ^ s)) = Polynomial.X ^ s := by
    have := BinaryField.toPoly_one_shiftLeft (w := 64) s hs
    rw [Nat.one_shiftLeft] at this
    exact this
  rw [hx, ← map_mul,
    BinaryField.toPoly_shiftLeft_no_overflow (d := 64 - s) (BitVec.ofNat 64 v) ?_ (by omega),
    mul_comm]
  rw [BitVec.toNat_ofNat]
  have : v < 2 ^ (64 - s) := by
    have h2 : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h2] at h
    exact Nat.lt_of_mul_lt_mul_left h
  exact lt_of_le_of_lt (Nat.mod_le _ _) this

/-- `g^a` is the word `2^a` below the first reduction. -/
theorem g_pow_eq_ofBits {a : ℕ} (h : a < 64) : g ^ a = K.ofBits (2 ^ a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', ih (by omega), g, show K.ofBits 0x2 = K.ofBits (2 ^ 1) from rfl,
      ofBits_two_pow_mul (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)),
      ← pow_add, add_comm]

end
end Common.Parameters
