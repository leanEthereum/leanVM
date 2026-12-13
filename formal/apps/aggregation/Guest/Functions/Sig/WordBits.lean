/-
  Guest.Functions.Sig.WordBits

  Words of numbers added and multiplied by powers of `x`, and the guest's big-endian address words
  bit by bit: shared by both schemes' address words.
-/

module

public import Guest.Functions.Sig.SpValues
import Guest.Value.Tower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Address words, bit by bit

The guest builds an address word's `w3`, `BE32(v)` at lane bits `32` to `64` (`be32`, the guest's
`be_word(v, 0, 0)`), from parts: an arm's constant and other windows' parts, added in the field,
that is `XOR`ed. `BE32` is a permutation of `v`'s low 32 bits, so it is linear over `XOR`
(`be32_xor`); dropping whole low zero bytes moves the others up (`be32_div_bytes`), the field's
product by `x^(8 w)` without reduction (`SpValues.word_mul_two_pow`). A window's bits shifted past a node
(`be32_high`, `div_low`, `div_own`) and the index as its windows' `XOR` (`idx_xor`).
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Value

@[expose] public section

/-! ## `BE32`, bit by bit -/

/-- `BE32(v)` at lane bits `32` to `64`: `be_word(v, 0, 0)`. -/
abbrev be32 (v : ℕ) : ℕ := beWordN v 0 0

/-- Byte `k` of `v`. -/
abbrev byteAt (v k : ℕ) : ℕ := v / 2 ^ (8 * k) % 256

theorem beWordN_eq (v lo z : ℕ) : beWordN v lo z = be32 (v * 2 ^ lo / 2 ^ z) := by
  simp only [be32, beWordN, pow_zero, mul_one, Nat.div_one, zero_add, Nat.div_div_eq_div_mul,
    ← pow_add]

theorem be32_horner (v : ℕ) :
    be32 v = 2 ^ 32 * (2 ^ 8 * (2 ^ 8 * (2 ^ 8 * byteAt v 0 + byteAt v 1) + byteAt v 2) + byteAt v 3) := by
  simp only [be32, beWordN, byteAt, pow_zero, mul_one, Nat.div_one, zero_add, Nat.mul_zero]
  ring

theorem byteAt_lt (v k : ℕ) : byteAt v k < 2 ^ 8 := Nat.mod_lt _ (by norm_num)

theorem byteAt_xor (a b k : ℕ) : byteAt (a ^^^ b) k = byteAt a k ^^^ byteAt b k := by
  simp only [byteAt, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
    show (256 : ℕ) = 2 ^ 8 from rfl, Nat.xor_mod_two_pow]

/-- Two numbers split at bit `s`, XORed: their high parts' XOR above their low parts'. -/
theorem xor_two_pow_mul_add {s a b r r' : ℕ} (hr : r < 2 ^ s) (hr' : r' < 2 ^ s) :
    (2 ^ s * a + r) ^^^ (2 ^ s * b + r') = 2 ^ s * (a ^^^ b) + (r ^^^ r') := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr',
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hr hr')]
  split <;> simp [Nat.testBit_xor]

theorem xor_two_pow_mul (s a b : ℕ) : 2 ^ s * a ^^^ 2 ^ s * b = 2 ^ s * (a ^^^ b) := by
  simpa using xor_two_pow_mul_add (s := s) (a := a) (b := b) (Nat.two_pow_pos s) (Nat.two_pow_pos s)

/-- **`BE32` is linear over `XOR`.** -/
theorem be32_xor (a b : ℕ) : be32 (a ^^^ b) = be32 a ^^^ be32 b := by
  rw [be32_horner, be32_horner a, be32_horner b, xor_two_pow_mul,
    xor_two_pow_mul_add (byteAt_lt _ _) (byteAt_lt _ _),
    xor_two_pow_mul_add (byteAt_lt _ _) (byteAt_lt _ _),
    xor_two_pow_mul_add (byteAt_lt _ _) (byteAt_lt _ _)]
  simp only [byteAt_xor]

theorem be32_zero : be32 0 = 0 := rfl

theorem be32_lt (v : ℕ) : be32 v < 2 ^ 64 := by
  rw [be32_horner]
  have := byteAt_lt v 0; have := byteAt_lt v 1; have := byteAt_lt v 2; have := byteAt_lt v 3
  simp only [byteAt] at *
  omega

/-- Byte `k + w` of `2^(8 w) t` is byte `k` of `t`. -/
theorem byteAt_shift (t w k : ℕ) : byteAt (2 ^ (8 * w) * t) (k + w) = byteAt t k := by
  simp only [byteAt]
  rw [show 8 * (k + w) = 8 * w + 8 * k by ring, pow_add, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- The bytes of `2^(8 w) t` below `w` are zero. -/
theorem byteAt_low (t : ℕ) {w k : ℕ} (h : k < w) : byteAt (2 ^ (8 * w) * t) k = 0 := by
  simp only [byteAt]
  rw [show 8 * w = 8 * k + (8 + 8 * (w - k - 1)) by omega, pow_add, mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), pow_add, mul_assoc]
  exact Nat.mul_mod_right _ _

/-- The bytes of `t < 2^(8 n)` from `n` on are zero. -/
theorem byteAt_high {t n k : ℕ} (ht : t < 2 ^ (8 * n)) (h : n ≤ k) : byteAt t k = 0 := by
  simp only [byteAt]
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- **`BE32` of a shift by whole bytes**: when the low `w` bytes of `u < 2^32` are zero, dropping
them moves the others `8 w` bits up. -/
theorem be32_div_bytes {u w : ℕ} (hw : w ≤ 3) (hu : u < 2 ^ 32) (h0 : u % 2 ^ (8 * w) = 0) :
    be32 (u / 2 ^ (8 * w)) = 2 ^ (8 * w) * be32 u := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
  have ht : t < 2 ^ (8 * (4 - w)) := by
    have : 2 ^ (8 * w) * t < 2 ^ (8 * w) * 2 ^ (8 * (4 - w)) := by
      rw [← pow_add, show 8 * w + 8 * (4 - w) = 32 by omega]; exact hu
    exact Nat.lt_of_mul_lt_mul_left this
  rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), be32_horner, be32_horner]
  have s0 := byteAt_shift t w 0; have s1 := byteAt_shift t w 1; have s2 := byteAt_shift t w 2
  have s3 := byteAt_shift t w 3
  simp only [Nat.zero_add] at s0
  interval_cases w
  · simp only [Nat.add_zero] at s1 s2 s3
    rw [s0, s1, s2, s3]; ring
  · simp only [Nat.reduceAdd] at s1 s2
    rw [byteAt_low t (show 0 < 1 by omega), s0, s1, s2, byteAt_high ht (show 4 - 1 ≤ 3 by omega)]; ring
  · simp only [Nat.reduceAdd] at s1
    rw [byteAt_low t (show 0 < 2 by omega), byteAt_low t (show 1 < 2 by omega), s0, s1,
      byteAt_high ht (show 4 - 2 ≤ 2 by omega), byteAt_high ht (show 4 - 2 ≤ 3 by omega)]; ring
  · rw [byteAt_low t (show 0 < 3 by omega), byteAt_low t (show 1 < 3 by omega),
      byteAt_low t (show 2 < 3 by omega), s0, byteAt_high ht (show 4 - 3 ≤ 1 by omega),
      byteAt_high ht (show 4 - 3 ≤ 2 by omega), byteAt_high ht (show 4 - 3 ≤ 3 by omega)]; ring

/-! ## A window's bits past a node -/

/-- Window `m`'s bits, shifted right by `8 w + s` from their place, for a window `m` above `w`: its
part of node `s`'s word (`be_word(b, 8 m, s)`) moved up `8 w` bits. -/
theorem be32_high {k m w s : ℕ} (hk : k < 256) (hm : m ≤ 3) (hwm : w < m) (hs : s ≤ 8) :
    be32 (2 ^ (8 * m) * k / 2 ^ (8 * w + s)) = 2 ^ (8 * w) * beWordN k (8 * m) s := by
  have hu : k * 2 ^ (8 * m) / 2 ^ s = k * 2 ^ (8 * m - s) := by
    rw [show 8 * m = (8 * m - s) + s by omega, pow_add, ← mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos s), Nat.add_sub_cancel]
  rw [beWordN_eq, ← be32_div_bytes (by omega) ?_ ?_, pow_add, mul_comm (2 ^ (8 * w)),
    ← Nat.div_div_eq_div_mul, mul_comm (2 ^ (8 * m))]
  · rw [hu]
    calc k * 2 ^ (8 * m - s) < 256 * 2 ^ (8 * m - s) := by
          exact Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos _)
      _ = 2 ^ (8 + (8 * m - s)) := by rw [pow_add]; rfl
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [hu, show 8 * m - s = (8 * m - s - 8 * w) + 8 * w by omega, pow_add, ← mul_assoc]
    exact Nat.mul_mod_left _ _

/-- A window below `w`'s bits, shifted right past node `8 w + s`: nothing. -/
theorem div_low {k m w s : ℕ} (hk : k < 256) (hwm : m < w) :
    2 ^ (8 * m) * k / 2 ^ (8 * w + s) = 0 := by
  apply Nat.div_eq_of_lt
  calc 2 ^ (8 * m) * k < 2 ^ (8 * m) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left hk (Nat.two_pow_pos _)
    _ = 2 ^ (8 * m + 8) := (pow_add ..).symm
    _ ≤ 2 ^ (8 * w + s) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Window `w`'s own bits, shifted right past node `8 w + s`. -/
theorem div_own (k w s : ℕ) : 2 ^ (8 * w) * k / 2 ^ (8 * w + s) = k / 2 ^ s := by
  rw [pow_add, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- The leaf index from its windows, as the `XOR` of their disjoint bits. -/
theorem idx_xor {k0 k1 k2 k3 : ℕ} (h0 : k0 < 256) (h1 : k1 < 256) (h2 : k2 < 256) :
    k0 + 2 ^ 8 * k1 + 2 ^ 16 * k2 + 2 ^ 24 * k3 =
      2 ^ (8 * 3) * k3 ^^^ (2 ^ (8 * 2) * k2 ^^^ (2 ^ (8 * 1) * k1 ^^^ 2 ^ (8 * 0) * k0)) := by
  have a := two_pow_mul_xor (s := 8) (q := k1) (show k0 < 2 ^ 8 by omega)
  have b := two_pow_mul_xor (s := 16) (q := k2) (show 2 ^ 8 * k1 + k0 < 2 ^ 16 by omega)
  have c := two_pow_mul_xor (s := 24) (q := k3) (show 2 ^ 16 * k2 + (2 ^ 8 * k1 + k0) < 2 ^ 24 by omega)
  show _ = 2 ^ 24 * k3 ^^^ (2 ^ 16 * k2 ^^^ (2 ^ 8 * k1 ^^^ 1 * k0))
  rw [one_mul, a, b, c]
  ring

/-- The constant of an arm's node beside its `BE32` part: their `XOR` is their sum. -/
theorem node_const_xor (z : ℕ) (hz : z < 256) (v : ℕ) : z * 2 ^ 24 + be32 v = be32 v ^^^ z * 2 ^ 24 := by
  rw [be32_horner, two_pow_mul_xor (by omega)]
  ring

/-- **A node's address word, as a number**: the arm's constant `XOR` the parts of the windows above,
each `x^(8 w)` times its `be_word`, is `z x^24 + BE32(idx >> z)` for node `z = 8 w + s`. -/
theorem nodeAddr_nat {k0 k1 k2 k3 w s : ℕ} (h0 : k0 < 256) (h1 : k1 < 256) (h2 : k2 < 256)
    (h3 : k3 < 256) (hw : w < 4) (h8 : s ≤ 8) :
    (8 * w + s) * 2 ^ 24 + be32 ((k0 + 2 ^ 8 * k1 + 2 ^ 16 * k2 + 2 ^ 24 * k3) / 2 ^ (8 * w + s)) =
      ((8 * w + s) * 2 ^ 24 + beWordN ([k0, k1, k2, k3].getD w 0) 0 s) ^^^
        2 ^ (8 * w) * ((if 1 ≤ w then 0 else beWordN k1 8 s) ^^^
          ((if 3 ≤ w then 0 else beWordN k3 24 s) ^^^ (if 2 ≤ w then 0 else beWordN k2 16 s))) := by
  have hz : 8 * w + s < 256 := by omega
  have hd : (k0 + 2 ^ 8 * k1 + 2 ^ 16 * k2 + 2 ^ 24 * k3) / 2 ^ (8 * w + s) =
      2 ^ (8 * 3) * k3 / 2 ^ (8 * w + s) ^^^ (2 ^ (8 * 2) * k2 / 2 ^ (8 * w + s) ^^^
        (2 ^ (8 * 1) * k1 / 2 ^ (8 * w + s) ^^^ 2 ^ (8 * 0) * k0 / 2 ^ (8 * w + s))) := by
    rw [idx_xor h0 h1 h2]
    simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  rw [beWordN_eq _ 0 s, pow_zero, Nat.mul_one, node_const_xor _ hz, node_const_xor _ hz, hd,
    be32_xor, be32_xor, be32_xor]
  interval_cases w
  · rw [div_own, be32_high h1 (by omega) (by omega) h8, be32_high h2 (by omega) (by omega) h8,
      be32_high h3 (by omega) (by omega) h8]
    simp only [List.getD_cons_zero, show ¬ (1 : ℕ) ≤ 0 by omega, show ¬ (2 : ℕ) ≤ 0 by omega,
      show ¬ (3 : ℕ) ≤ 0 by omega, ↓reduceIte, Nat.mul_zero, pow_zero, one_mul]
    ac_rfl
  · rw [div_low h0 (by omega), div_own, be32_high h2 (by omega) (by omega) h8,
      be32_high h3 (by omega) (by omega) h8]
    simp only [List.getD_cons_succ, List.getD_cons_zero, be32_zero, show (1 : ℕ) ≤ 1 by omega,
      show ¬ (2 : ℕ) ≤ 1 by omega, show ¬ (3 : ℕ) ≤ 1 by omega, ↓reduceIte, Nat.zero_xor,
      Nat.xor_zero, ← xor_two_pow_mul]
    ac_rfl
  · rw [div_low h0 (by omega), div_low h1 (by omega), div_own, be32_high h3 (by omega) (by omega) h8]
    simp only [List.getD_cons_succ, List.getD_cons_zero, be32_zero, show (1 : ℕ) ≤ 2 by omega,
      show (2 : ℕ) ≤ 2 by omega, show ¬ (3 : ℕ) ≤ 2 by omega, ↓reduceIte, Nat.zero_xor,
      Nat.xor_zero]
    ac_rfl
  · rw [div_low h0 (by omega), div_low h1 (by omega), div_low h2 (by omega), div_own]
    simp only [List.getD_cons_succ, List.getD_cons_zero, be32_zero, show (1 : ℕ) ≤ 3 by omega,
      show (2 : ℕ) ≤ 3 by omega, show (3 : ℕ) ≤ 3 by omega, ↓reduceIte, Nat.xor_zero, Nat.mul_zero]

end
end LeanVM.Guest.Functions.Sig
