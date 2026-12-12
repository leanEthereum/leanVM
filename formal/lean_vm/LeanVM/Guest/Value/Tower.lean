/-
  LeanVM.Guest.Value.Tower

  The tower `E = K[y]/(y³ + y + 1)` as the aggregation guest reads it: `y`, `y²` and `y⁻¹`,
  packing two limbs into a cell, splitting a word into its limbs and pinning its top limb,
  integers as bit patterns, and products by powers of `x` that do not reduce.
-/

module

public import LeanVM.Parameters.Field
import LeanVM.Guest.Value.FieldBits
public import Statement.Verifier.Multilinear
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The tower, as the guest reads it

A word is one memory cell of three `K` limbs, `c0 + c1·y + c2·y²`. The guest
(`guests/lean_ethereum.py`, G below) never reads a limb directly: it hints
limbs, derives the others by `y⁻¹` and proves the pieces lie in `K` with `assert_in_k` (one
untaken `JUMP` whose operands must be in `K`), or lets a `KECCAK` cell's zero top limb bind them.
The representation `c0 + c1·y + c2·y²` is unique, so those constraints pin the hint:

* `pack64x2` is `E.ofLimbs a b 0` (`pack64x2_eq`);
* `split_limbs` splits a word with a zero top limb as `lo + y·hi` (`split_iff`, `split_hi`);
* `top_limb`, with the cell `x + y²·top` a `KECCAK` reads, pins `x`'s top limb (`top_pin_iff`,
  `top_pin_eq`).

The guest's constants are `Y_TOWER = y`, `Y_SQ = y²` (`y_mul_y`) and `Y_INV = y⁻¹ = 1 + y²`
(`y_inv`; `placeholder_map`, `crates/aggregation/src/placeholders.rs`). A zkDSL integer literal
is a bit pattern: `n < 2^64` is `E::new(n, 0, 0)`, `eOfNat n`, and a wider one is `eOfNat192 n`.
`COORD_BASIS[i]` (`placeholder_map`) is `eOfNat192 (2^i)`. Sums of integers are XORs
(`eOfNat_xor`), so they add when their bits are disjoint (`two_pow_mul_xor`); and the product of
`x^s` with a word of degree below `64 - s` does not reduce (`ofBits_two_pow_mul`).
-/

namespace LeanVM.Guest.Value

open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Characteristic two -/

/-- In `K`, `a + b = 0` exactly when `a = b`. -/
theorem k_add_eq_zero_iff {a b : K} : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

/-- `2 = 0` in `K`. -/
theorem k_two : (2 : K) = 0 := CharTwo.two_eq_zero

/-- In `K`, `a + a = 0`. -/
theorem k_add_self (a : K) : a + a = 0 := CharTwo.add_self_eq_zero a

/-! ## `ofK` and the limb view -/

@[simp] theorem ofLimbs_limb0 (a b c : K) : (E.ofLimbs a b c).limb 0 = a := rfl

@[simp] theorem ofLimbs_limb1 (a b c : K) : (E.ofLimbs a b c).limb 1 = b := rfl

@[simp] theorem ofLimbs_limb2 (a b c : K) : (E.ofLimbs a b c).limb 2 = c := rfl

theorem zero_eq_ofLimbs : (0 : E) = E.ofLimbs 0 0 0 := by rw [← ofK_eq_ofLimbs, ofK_zero]

theorem one_eq_ofLimbs : (1 : E) = E.ofLimbs 1 0 0 := by rw [← ofK_eq_ofLimbs, ofK_one]

/-- A word in limb form. -/
theorem eq_ofLimbs (x : E) : x = E.ofLimbs (x.limb 0) (x.limb 1) (x.limb 2) := (ofLimbs_limb x).symm

theorem ofLimbs_inj {a b c a' b' c' : K} :
    E.ofLimbs a b c = E.ofLimbs a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨congrArg (·.limb 0) h, congrArg (·.limb 1) h, congrArg (·.limb 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem isInK_ofLimbs_iff (a b c : K) : IsInK (E.ofLimbs a b c) ↔ b = 0 ∧ c = 0 := Iff.rfl

/-- A word with a zero top limb is its two low limbs. -/
theorem eq_ofLimbs_of_limb2 {x : E} (h : x.limb 2 = 0) : x = E.ofLimbs (x.limb 0) (x.limb 1) 0 := by
  conv_lhs => rw [eq_ofLimbs x]
  rw [h]

theorem ofK_isInK (a : K) : IsInK (ofK a) := (isInK_iff _).mpr ⟨a, rfl⟩

/-! ## `y`, `y²` and `y⁻¹` -/

/-- `y` is the limb vector `(0, 1, 0)`. -/
theorem y_eq : y = E.ofLimbs 0 1 0 := rfl

/-- Multiplying by `y` shifts the limbs and folds `y³ = y + 1`. -/
theorem ofLimbs_mul_y (a0 a1 a2 : K) : E.ofLimbs a0 a1 a2 * y = E.ofLimbs a2 (a0 + a2) a1 := by
  rw [y_eq, mul_limbs, ofLimbs_inj]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `y² = (0, 0, 1)` (the guest's `Y_SQ`). -/
theorem y_mul_y : y * y = E.ofLimbs 0 0 1 := by
  rw [y_eq, mul_limbs, ofLimbs_inj]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `y³ = y + 1`. -/
theorem y_cube : y * y * y = y + 1 := by
  rw [← y_pow_three, pow_three, mul_assoc]

/-- `y⁻¹ = 1 + y²`, the limb vector `(1, 0, 1)` (the guest's `Y_INV`). -/
theorem y_inv : y⁻¹ = E.ofLimbs 1 0 1 := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [y_eq, mul_limbs, one_eq_ofLimbs, ofLimbs_inj]
  exact ⟨by ring, by linear_combination k_two, by ring⟩

/-- Multiplying by `y⁻¹`. -/
theorem ofLimbs_mul_y_inv (a0 a1 a2 : K) :
    E.ofLimbs a0 a1 a2 * y⁻¹ = E.ofLimbs (a0 + a1) a2 a0 := by
  rw [y_inv, mul_limbs, ofLimbs_inj]
  exact ⟨by ring, by linear_combination a1 * k_two, by linear_combination a2 * k_two⟩

/-! ## Packing two limbs (`pack64x2`) -/

/-- **`pack64x2(a, b)`**: after `assert_in_k(a, b)`, `a + y·b` is the cell with limbs `a`, `b`
and a zero top limb. -/
theorem pack64x2_eq {a b : E} (ha : IsInK a) (hb : IsInK b) :
    a + y * b = E.ofLimbs (a.limb 0) (b.limb 0) 0 := by
  obtain ⟨a0, rfl⟩ := (isInK_iff a).mp ha
  obtain ⟨b0, rfl⟩ := (isInK_iff b).mp hb
  rw [ofK_eq_ofLimbs, ofK_eq_ofLimbs, mul_comm, ofLimbs_mul_y, add_limbs, ofLimbs_inj]
  simp

/-- `a + y·b` for `a`, `b` in `K`. -/
theorem ofK_add_y_mul_ofK (a b : K) : ofK a + y * ofK b = E.ofLimbs a b 0 := by
  rw [pack64x2_eq (ofK_isInK a) (ofK_isInK b)]
  simp

/-! ## Splitting a word (`split_limbs`) -/

/-- The derived limb `(x + c)·y⁻¹`, in limbs. -/
theorem add_ofK_mul_y_inv (x : E) (c : K) :
    (x + ofK c) * y⁻¹ = E.ofLimbs (x.limb 0 + c + x.limb 1) (x.limb 2) (x.limb 0 + c) := by
  rw [eq_ofLimbs x, ofK_eq_ofLimbs, add_limbs, ofLimbs_mul_y_inv]
  simp

/-- **The split of a word** (`split_limbs`; the same constraints in `challenge_lanes`): the hinted
`lo` and the derived `(x + lo)·y⁻¹` both lie in `K` exactly when `x`'s top limb is zero and `lo`
is its low limb: the representation `c0 + c1·y + c2·y²` is unique. -/
theorem split_iff (x lo : E) :
    IsInK lo ∧ IsInK ((x + lo) * y⁻¹) ↔ x.limb 2 = 0 ∧ lo = ofK (x.limb 0) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    obtain ⟨c, rfl⟩ := (isInK_iff lo).mp hlo
    rw [add_ofK_mul_y_inv, isInK_ofLimbs_iff] at hhi
    exact ⟨hhi.1, by rw [k_add_eq_zero_iff.mp hhi.2]⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨ofK_isInK _, ?_⟩
    rw [add_ofK_mul_y_inv, isInK_ofLimbs_iff]
    exact ⟨hx, k_add_self _⟩

/-- The derived high limb of a word with a zero top limb is its `y` limb. -/
theorem split_hi {x : E} (hx : x.limb 2 = 0) : (x + ofK (x.limb 0)) * y⁻¹ = ofK (x.limb 1) := by
  rw [add_ofK_mul_y_inv, k_add_self, zero_add, hx, ofK_eq_ofLimbs]

/-! ## The top limb, pinned by a cell (`top_limb`, `fs_pack`, `pack_pair`, `pack_last`) -/

/-- `x + y²·c`, in limbs. -/
theorem add_y_mul_y_mul_ofK (x : E) (c : K) :
    x + y * y * ofK c = E.ofLimbs (x.limb 0) (x.limb 1) (x.limb 2 + c) := by
  rw [y_mul_y, ofK_eq_ofLimbs, mul_limbs, eq_ofLimbs x, add_limbs]
  simp

/-- **The top limb is pinned**: a hinted `l` in `K` makes `x + y²·l` a word with a zero top limb
(a `KECCAK` cell) exactly when it is `x`'s top limb. -/
theorem top_pin_iff (x l : E) : IsInK l ∧ (x + y * y * l).limb 2 = 0 ↔ l = ofK (x.limb 2) := by
  constructor
  · rintro ⟨hl, hc⟩
    obtain ⟨c, rfl⟩ := (isInK_iff l).mp hl
    rw [add_y_mul_y_mul_ofK, ofLimbs_limb2] at hc
    rw [k_add_eq_zero_iff.mp hc]
  · rintro rfl
    refine ⟨ofK_isInK _, ?_⟩
    rw [add_y_mul_y_mul_ofK, ofLimbs_limb2]
    exact k_add_self _

/-- With its top limb pinned, `x + y²·x₂` is the cell of `x`'s two low limbs. -/
theorem top_pin_eq (x : E) : x + y * y * ofK (x.limb 2) = E.ofLimbs (x.limb 0) (x.limb 1) 0 := by
  rw [add_y_mul_y_mul_ofK, k_add_self]

/-! ## Integers as bit patterns -/

/-- A `u192` bit pattern: limb `i` holds bits `64·i .. 64·i + 63` of `n` (a zkDSL integer
literal, and `COORD_BASIS[i] = eOfNat192 (2^i)`). -/
def eOfNat192 (n : ℕ) : E :=
  E.ofLimbs (K.ofBits n) (K.ofBits (n / 2 ^ 64)) (K.ofBits (n / 2 ^ 128))

/-- `COORD_BASIS[i]` (`placeholder_map`): the `i`-th coordinate basis vector. -/
def coordBasis (i : ℕ) : E := eOfNat192 (2 ^ i)

theorem kToNat_ofBits (n : ℕ) : kToNat (K.ofBits n) = n % 2 ^ 64 := by
  simp [kToNat, K.ofBits]

theorem ofBits_kToNat (a : K) : K.ofBits (kToNat a) = a := K.ofBits_toNat a

theorem kToNat_lt (a : K) : kToNat a < 2 ^ 64 := a.lane.toBitVec.isLt

theorem eOfNat_eq_ofLimbs (n : ℕ) : eOfNat n = E.ofLimbs (K.ofBits n) 0 0 := ofK_eq_ofLimbs _

theorem eOfNat_limb_one (n : ℕ) : (eOfNat n).limb 1 = 0 := by simp [eOfNat]

theorem eOfNat_limb_two (n : ℕ) : (eOfNat n).limb 2 = 0 := by simp [eOfNat]

theorem kToNat_eOfNat {n : ℕ} (h : n < 2 ^ 64) : kToNat ((eOfNat n).limb 0) = n := by
  simp only [eOfNat, limb_ofK, Fin.isValue, Fin.val_zero, ↓reduceIte, kToNat_ofBits, Nat.mod_eq_of_lt h]

theorem eOfNat_zero : eOfNat 0 = 0 := by rw [eOfNat, K.ofBits_zero, ofK_zero]

theorem eOfNat_one : eOfNat 1 = 1 := by rw [eOfNat, K.ofBits_one, ofK_one]

/-- Integer XOR is field addition. -/
theorem eOfNat_xor (a b : ℕ) : eOfNat (a ^^^ b) = eOfNat a + eOfNat b := by
  rw [eOfNat, K.ofBits_xor, ofK_add]
  rfl

theorem eOfNat_isInK (n : ℕ) : IsInK (eOfNat n) := ofK_isInK _

theorem eOfNat_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : eOfNat a = eOfNat b) :
    a = b :=
  K.ofBits_injOn ha hb (ofK_injective h)

/-- Two integers below `2^64` add to zero exactly when they are equal. -/
theorem eOfNat_add_eq_zero_iff {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    eOfNat a + eOfNat b = 0 ↔ a = b := by
  rw [e_add_eq_zero_iff]
  exact ⟨eOfNat_inj ha hb, fun h ↦ h ▸ rfl⟩

theorem eOfNat192_xor (a b : ℕ) : eOfNat192 (a ^^^ b) = eOfNat192 a + eOfNat192 b := by
  simp only [eOfNat192, Nat.xor_div_two_pow, K.ofBits_xor, add_limbs]

theorem eOfNat192_of_lt {n : ℕ} (h : n < 2 ^ 64) : eOfNat192 n = eOfNat n := by
  rw [eOfNat192, eOfNat_eq_ofLimbs, Nat.div_eq_of_lt h,
    Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide)))]
  rfl

theorem eOfNat192_zero : eOfNat192 0 = 0 := by rw [eOfNat192_of_lt (by decide), eOfNat_zero]

/-- `eToNat` reads the bit pattern back, modulo `2^192`. -/
theorem eToNat_eOfNat192 (n : ℕ) : eToNat (eOfNat192 n) = n % 2 ^ 192 := by
  simp only [eToNat, eOfNat192, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, kToNat_ofBits]
  have h1 : n % 2 ^ 128 = n % 2 ^ 64 + 2 ^ 64 * (n / 2 ^ 64 % 2 ^ 64) := by
    rw [show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul]
  have h2 : n % 2 ^ 192 = n % 2 ^ 128 + 2 ^ 128 * (n / 2 ^ 128 % 2 ^ 64) := by
    rw [show (2 : ℕ) ^ 192 = 2 ^ 128 * 2 ^ 64 by norm_num, Nat.mod_mul]
  omega

/-- `eOfNat192` of the integer of a word is the word. -/
theorem eOfNat192_eToNat (x : E) : eOfNat192 (eToNat x) = x := by
  have h0 := kToNat_lt (x.limb 0)
  have h1 := kToNat_lt (x.limb 1)
  have h2 := kToNat_lt (x.limb 2)
  have e0 : eToNat x % 2 ^ 64 = kToNat (x.limb 0) := by unfold eToNat; omega
  have e1 : eToNat x / 2 ^ 64 % 2 ^ 64 = kToNat (x.limb 1) := by unfold eToNat; omega
  have e2 : eToNat x / 2 ^ 128 % 2 ^ 64 = kToNat (x.limb 2) := by unfold eToNat; omega
  rw [eOfNat192, ← K.ofBits_mod (eToNat x), e0, ← K.ofBits_mod (eToNat x / 2 ^ 64), e1,
    ← K.ofBits_mod (eToNat x / 2 ^ 128), e2, ofBits_kToNat, ofBits_kToNat, ofBits_kToNat,
    ← eq_ofLimbs]

/-- Below the first limb, a coordinate basis vector is `E(2^i)`. -/
theorem coordBasis_of_lt {i : ℕ} (h : i < 64) : coordBasis i = eOfNat (2 ^ i) :=
  eOfNat192_of_lt (Nat.pow_lt_pow_right (by decide) h)

/-- Disjoint bits: a multiple of `2^s` and a value below `2^s` XOR to their sum. -/
theorem two_pow_mul_xor {s q r : ℕ} (hr : r < 2 ^ s) : 2 ^ s * q ^^^ r = 2 ^ s * q + r := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add q hr, Nat.testBit_two_pow_mul]
  by_cases hj : j < s
  · have : ¬ s ≤ j := by omega
    simp [hj, this]
  · simp [hj, Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt hj)))]
    omega

/-- Disjoint bits: a multiple of `2^s` and a value below `2^s` OR to their sum. -/
theorem two_pow_mul_or {s q r : ℕ} (hr : r < 2 ^ s) : 2 ^ s * q ||| r = 2 ^ s * q + r := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add q hr, Nat.testBit_two_pow_mul]
  by_cases hj : j < s
  · have : ¬ s ≤ j := by omega
    simp [hj, this]
  · simp [hj, Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt hj)))]
    omega

/-- The disjoint-bit split (`doc/leanvm` §sec:prog-byte-counter): a multiple of `2^s` plus a
value below `2^s` is their sum. -/
theorem eOfNat_add_of_lt {s q r : ℕ} (hr : r < 2 ^ s) :
    eOfNat (2 ^ s * q) + eOfNat r = eOfNat (2 ^ s * q + r) := by
  rw [← eOfNat_xor, two_pow_mul_xor hr]

/-! ## Products by powers of `x` -/

/-- `E(2^s) · E(v) = E(2^s · v)` without reduction. -/
theorem eOfNat_two_pow_mul {s v : ℕ} (h : 2 ^ s * v < 2 ^ 64) :
    eOfNat (2 ^ s) * eOfNat v = eOfNat (2 ^ s * v) := by
  rw [eOfNat, eOfNat, ← ofK_mul, ofBits_two_pow_mul h]
  rfl

/-- A product by a `K` word, limb by limb. -/
theorem ofLimbs_mul_ofK (a b c v : K) :
    E.ofLimbs a b c * ofK v = E.ofLimbs (a * v) (b * v) (c * v) := by
  rw [ofK_eq_ofLimbs, mul_limbs, ofLimbs_inj]
  exact ⟨by ring, by ring, by ring⟩

/-- A word in the `y` limb. -/
theorem eOfNat192_two_pow_64_mul {X : ℕ} (hX : X < 2 ^ 64) :
    eOfNat192 (2 ^ 64 * X) = E.ofLimbs 0 (K.ofBits X) 0 := by
  rw [eOfNat192, ofLimbs_inj, ← K.ofBits_mod (2 ^ 64 * X), Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos 64), show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hX]
  exact ⟨rfl, rfl, rfl⟩

/-- A word in the `y²` limb. -/
theorem eOfNat192_two_pow_128_mul (X : ℕ) :
    eOfNat192 (2 ^ 128 * X) = E.ofLimbs 0 0 (K.ofBits X) := by
  have h1 : 2 ^ 128 * X / 2 ^ 64 = 2 ^ 64 * X := by
    rw [show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos 64)]
  have h2 : 2 ^ 128 * X / 2 ^ 128 = X := Nat.mul_div_cancel_left _ (Nat.two_pow_pos 128)
  have h3 : 2 ^ 128 * X % 2 ^ 64 = 0 := by
    rw [show (2 : ℕ) ^ 128 * X = 2 ^ 64 * (2 ^ 64 * X) by ring]
    exact Nat.mul_mod_right _ _
  have h4 : 2 ^ 64 * X % 2 ^ 64 = 0 := Nat.mul_mod_right _ _
  rw [eOfNat192, ofLimbs_inj, h1, h2, ← K.ofBits_mod (2 ^ 128 * X), h3, ← K.ofBits_mod (2 ^ 64 * X),
    h4]
  exact ⟨rfl, rfl, rfl⟩

/-- **A coordinate basis vector times a word** (`decode_query_windows`): `e_i · E(v)` with `v` of
degree below `64 - i mod 64` is the bit pattern `2^i · v`, in limb `i / 64`. -/
theorem coordBasis_mul_eOfNat {i v : ℕ} (hi : i < 192) (h : 2 ^ (i % 64) * v < 2 ^ 64) :
    coordBasis i * eOfNat v = eOfNat192 (2 ^ i * v) := by
  rcases (show i < 64 ∨ (64 ≤ i ∧ i < 128) ∨ 128 ≤ i by omega) with h0 | ⟨h1, h1'⟩ | h2
  · rw [Nat.mod_eq_of_lt h0] at h
    rw [coordBasis_of_lt h0, eOfNat_two_pow_mul h, eOfNat192_of_lt h]
  · obtain ⟨a, rfl⟩ : ∃ a, i = 64 + a := ⟨i - 64, by omega⟩
    rw [show (64 + a) % 64 = a by omega] at h
    have ha : 2 ^ a < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [coordBasis, pow_add, eOfNat192_two_pow_64_mul ha, eOfNat, ofLimbs_mul_ofK, Nat.mul_assoc,
      eOfNat192_two_pow_64_mul h, ofBits_two_pow_mul h]
    simp
  · obtain ⟨a, rfl⟩ : ∃ a, i = 128 + a := ⟨i - 128, by omega⟩
    rw [show (128 + a) % 64 = a by omega] at h
    rw [coordBasis, pow_add, eOfNat192_two_pow_128_mul, eOfNat, ofLimbs_mul_ofK, Nat.mul_assoc,
      eOfNat192_two_pow_128_mul, ofBits_two_pow_mul h]
    simp

/-- `gen^a = E(2^a)` below the first reduction (a compile-time `GEN ** a`). -/
theorem gen_pow_eq_eOfNat {a : ℕ} (h : a < 64) : gen ^ a = eOfNat (2 ^ a) := by
  rw [gen, eOfNat, ← ofK_pow, show K.ofBits 2 = g from rfl, g_pow_eq_ofBits h]
  rfl

/-- `GEN · v = E(2v)` without reduction: one Horner step of a little-endian reconstruction. -/
theorem gen_mul_eOfNat {v : ℕ} (h : 2 * v < 2 ^ 64) : gen * eOfNat v = eOfNat (2 * v) := by
  rw [gen]
  exact eOfNat_two_pow_mul (s := 1) h

end
end LeanVM.Guest.Value
