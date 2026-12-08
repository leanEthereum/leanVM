/-
  LeanVM.Guest.B1.Sig.SpEncHonest

  The honest arms of `sp_wots`' groups: the encoding hash's digits, which make its two encoding
  cells the sums of the groups' constants.
-/

module

public import LeanVM.Guest.B1.Sig.SpEncDigits

/-!
# The honest encoding

The converse of `enc_digits`. Digit `i` of the 18-byte encoding hash `D` is its two bits at
`encPos i`; group `p`'s honest arm `encArm D p` holds its three digits in base `4`, so its
digits are `D`'s (`spDigitOf_encArm`). With these arms the encoding cells are the sums of the
groups' constants (`enc_cells0`, `enc_cells1`): each cell's number is the `xor` of the digits'
two-bit fields, since the fields tile the bits the cell holds of `D` (`eq_xorFields`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value

@[expose] public section

/-- The bit place `base_2b` reads digit `i` of the encoding hash at: bit `6 - 2 (i mod 4)` of
byte `i / 4`. -/
def encPos (i : ℕ) : ℕ := 8 * (i / 4) + 6 - 2 * (i % 4)

/-- Group `p`'s honest arm: its three digits `3 p + r` of `D`, base `4`. -/
def encArm (D p : ℕ) : ℕ := ∑ r ∈ Finset.range 3, D / 2 ^ encPos (3 * p + r) % 4 * 4 ^ r

private theorem sum_base4 (d : ℕ → ℕ) :
    ∑ r ∈ Finset.range 3, d r * 4 ^ r = d 0 + 4 * d 1 + 16 * d 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Three base-`4` digits read back. -/
private theorem base4_digit (d : ℕ → ℕ) (hd : ∀ r, d r < 4) {s : ℕ} (hs : s < 3) :
    (∑ r ∈ Finset.range 3, d r * 4 ^ r) / 4 ^ s % 4 = d s := by
  rw [sum_base4]
  have := hd 0
  have := hd 1
  have := hd 2
  interval_cases s <;> simp only [pow_zero, pow_one, show (4 : ℕ) ^ 2 = 16 from rfl] <;> omega

theorem encArm_lt (D p : ℕ) : encArm D p < 64 := by
  unfold encArm
  rw [sum_base4]
  have := Nat.mod_lt (D / 2 ^ encPos (3 * p + 0)) (show 0 < 4 by norm_num)
  have := Nat.mod_lt (D / 2 ^ encPos (3 * p + 1)) (show 0 < 4 by norm_num)
  have := Nat.mod_lt (D / 2 ^ encPos (3 * p + 2)) (show 0 < 4 by norm_num)
  omega

/-- The honest arms' digits are the encoding hash's. -/
theorem spDigitOf_encArm (D i : ℕ) : spDigitOf (encArm D) i = D / 2 ^ encPos i % 4 := by
  unfold spDigitOf spDigit encArm
  rw [base4_digit _ (fun _ => Nat.mod_lt _ (by norm_num)) (Nat.mod_lt i (by norm_num)),
    Nat.div_add_mod]

theorem encDigitSum (D : ℕ) :
    ∑ i ∈ Finset.range 72, spDigitOf (encArm D) i = ∑ i ∈ Finset.range 72, D / 2 ^ encPos i % 4 :=
  Finset.sum_congr rfl fun i _ => spDigitOf_encArm D i

/-! ## Fields tiling a number -/

private theorem testBit_foldr_xor {m : ℕ} :
    ∀ L : List ℕ, (∀ x ∈ L, x.testBit m = false) → (L.foldr (· ^^^ ·) 0).testBit m = false
  | [], _ => Nat.zero_testBit m
  | x :: L, h => by
    rw [List.foldr_cons, Nat.testBit_xor, h x List.mem_cons_self,
      testBit_foldr_xor L fun y hy => h y (List.mem_cons_of_mem _ hy), Bool.false_xor]

/-- A bit outside every field of an `xor` of two-bit fields is clear. -/
private theorem testBit_xorFields_out {f q : ℕ → ℕ} {n m : ℕ} (hf : ∀ i, f i < 4)
    (h : ∀ i < n, m < q i ∨ q i + 2 ≤ m) : (xorFields f q n).testBit m = false := by
  refine testBit_foldr_xor _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [mul_comm, Nat.testBit_two_pow_mul]
  rcases h i (List.mem_range.mp hi) with h | h
  · simp [show ¬ q i ≤ m by omega]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hf i)
      (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega))),
      Bool.and_false]

/-- Bit `m` of `x`, in the two-bit field at `p`. -/
private theorem testBit_in_field (x : ℕ) {p m : ℕ} (h1 : p ≤ m) (h2 : m < p + 2) :
    x.testBit m = (x / 2 ^ p % 4).testBit (m - p) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    show m - p + p = m by omega]
  simp [show m - p < 2 by omega]

/-- **A number is the `xor` of its two-bit fields** when the fields, at distinct places none
straddling another's, tile the bits `[lo, hi)` and the number has no bit outside them. -/
theorem eq_xorFields {X n lo hi : ℕ} {f q : ℕ → ℕ} (hf : ∀ i, f i < 4)
    (hq : ∀ j < n, ∀ i < n, i ≠ j → q i ≠ q j ∧ q i ≠ q j + 1 ∧ q i + 1 ≠ q j)
    (hrange : ∀ i < n, lo ≤ q i ∧ q i + 2 ≤ hi)
    (hcover : ∀ m, lo ≤ m → m < hi → ∃ j < n, q j ≤ m ∧ m < q j + 2)
    (hout : ∀ m, m < lo ∨ hi ≤ m → X.testBit m = false)
    (hfield : ∀ j < n, X / 2 ^ q j % 4 = f j) : X = xorFields f q n := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : lo ≤ m ∧ m < hi
  · obtain ⟨j, hj, h1, h2⟩ := hcover m hm.1 hm.2
    rw [testBit_in_field X h1 h2, testBit_in_field (xorFields f q n) h1 h2, hfield j hj,
      xorFold_field f q hj hf (hq j hj)]
  · rw [hout m (by omega), testBit_xorFields_out hf fun i hi => by have := hrange i hi; omega]

/-! ## The two cells -/

/-- The digit whose field holds bits `2 e` and `2 e + 1` of a 12-byte run. -/
private def encIdx (e : ℕ) : ℕ := 4 * (e / 4) + 3 - e % 4

private theorem encPlace_lo {i : ℕ} (hi : i < 48) : encPlace i = 32 + encPos i := by
  unfold encPlace encPos
  simp only [hi, ↓reduceIte]
  omega

private theorem encPlace_hi {i : ℕ} (hi : ¬ i < 48) : encPlace i = encPos i - 96 := by
  unfold encPlace encPos
  simp only [hi, ↓reduceIte]
  omega

/-- Group `p`'s constant at its honest arm is the `xor` of `D`'s digits' fields. -/
private theorem group_eq (D : ℕ) {p : ℕ} (hp : p < 24) :
    spDigitsC p (encArm D p) = xorFields (fun r => D / 2 ^ encPos (3 * p + r) % 4)
      (fun r => encPlace (3 * p + r)) 3 := by
  rw [spDigitsC_xor p hp _ (encArm_lt D p)]
  exact xorFields_congr (fun r hr => base4_digit _ (fun _ => Nat.mod_lt _ (by norm_num)) hr)
    fun _ _ => rfl

/-- **The first encoding cell** of the honest arms: the window at byte `4` of `D`. -/
theorem enc_cells0 (D : ℕ) :
    wcell 2 D 0 = ∑ p ∈ Finset.range 16, lit (spDigitsC p (encArm D p)) := by
  rw [sum_lit_xor, xorUpTo_congr fun p hp => group_eq D (show p < 24 by omega),
    xorUpTo_groups (fun i => D / 2 ^ encPos i % 4) encPlace 16, wcell,
    show 16 * 2 = 32 from rfl, show 128 * 0 = 0 from rfl, pow_zero, Nat.div_one, ← eOfNat128_mod]
  congr 1
  refine eq_xorFields (lo := 32) (hi := 128) (fun _ => Nat.mod_lt _ (by norm_num))
    encPlace_apart0 (fun i hi => ?_) (fun m h1 h2 => ?_) (fun m hm => ?_) fun j hj => ?_
  · rw [encPlace_lo hi]; unfold encPos; omega
  · refine ⟨encIdx ((m - 32) / 2), by unfold encIdx; omega, ?_⟩
    rw [encPlace_lo (by unfold encIdx; omega)]
    unfold encPos encIdx
    omega
  · rw [Nat.testBit_mod_two_pow, mul_comm, Nat.testBit_two_pow_mul]
    rcases hm with hm | hm
    · simp [show ¬ 32 ≤ m by omega]
    · simp [show ¬ m < 128 by omega]
  · have hp : encPos j + 32 + 2 ≤ 128 := by unfold encPos; omega
    rw [encPlace_lo hj, add_comm 32]
    -- the field at `32 + e` of `D · 2^32`, modulo `2^128`, is `D`'s at `e`
    apply Nat.eq_of_testBit_eq
    intro t
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, mul_comm,
      Nat.testBit_two_pow_mul]
    by_cases ht : t < 2
    · simp [ht, show t + (encPos j + 32) < 128 by omega, show 32 ≤ t + (encPos j + 32) by omega,
        show t + (encPos j + 32) - 32 = t + encPos j by omega]
    · simp [ht]

/-- **The second encoding cell** of the honest arms: `D`'s bytes `12` on. -/
theorem enc_cells1 {D : ℕ} (hD : D < 2 ^ 144) :
    wcell 2 D 1 = ∑ q ∈ Finset.range 8, lit (spDigitsC (16 + q) (encArm D (16 + q))) := by
  have hw : D * 2 ^ (16 * 2) / 2 ^ (128 * 1) = D / 2 ^ 96 := by
    rw [show (2 : ℕ) ^ (128 * 1) = 2 ^ 32 * 2 ^ 96 by norm_num, ← Nat.div_div_eq_div_mul,
      show 16 * 2 = 32 from rfl, Nat.mul_div_cancel _ (by positivity)]
  have hG : xorUpTo (fun q => spDigitsC (16 + q) (encArm D (16 + q))) 8 =
      xorFields (fun j => D / 2 ^ encPos (48 + j) % 4) (fun j => encPlace (48 + j)) 24 := by
    rw [xorUpTo_congr fun q hq => group_eq D (show 16 + q < 24 by omega),
      show (24 : ℕ) = 3 * 8 from rfl, ← xorUpTo_groups]
    refine xorUpTo_congr fun q _ => xorFields_congr (fun r _ => ?_) fun r _ => ?_
    · rw [show 3 * (16 + q) + r = 48 + (3 * q + r) by omega]
    · rw [show 3 * (16 + q) + r = 48 + (3 * q + r) by omega]
  rw [sum_lit_xor, hG, wcell, hw]
  congr 1
  refine eq_xorFields (lo := 0) (hi := 48) (fun _ => Nat.mod_lt _ (by norm_num))
    encPlace_apart1 (fun i hi => ?_) (fun m _ h2 => ?_) (fun m hm => ?_) fun j hj => ?_
  · rw [encPlace_hi (by omega)]; unfold encPos; omega
  · refine ⟨encIdx (m / 2), by unfold encIdx; omega, ?_⟩
    rw [encPlace_hi (by omega)]
    unfold encPos encIdx
    omega
  · rw [Nat.testBit_div_two_pow]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hD (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · have hp : 96 ≤ encPos (48 + j) := by unfold encPos; omega
    rw [encPlace_hi (by omega), Nat.div_div_eq_div_mul, ← pow_add, show 96 + (encPos (48 + j) - 96) =
      encPos (48 + j) by omega]

end
end LeanVM.Guest.B1.Sig
