module

public import X86.Sym.Basic
public import X86.Sym.Lanes

/-!
# 64-bit lanes of symbolic vectors

A lane of a vector instruction's value is the scalar operation on lanes of its operands: lanes survive the
zero-extension of a VEX write (`lane_vext`) and the low bits an operation reads (`lane_vlow`), the lanes of
`VSym.lanes4` are its scalars (`lane_lanes4_*`), a lane of `clmulLanes` is half of one carry-less product
(`extractLsb'_clmulLanes_at`), a lane of an `ofLanes` its lane (`extractLsb'_ofLanes64_at`).
-/

namespace BitVec

public section

theorem extractLsb'_extractLsb' {n : Nat} (x : BitVec n) (a b c d : Nat) (h : b + d ≤ c) :
    (x.extractLsb' a c).extractLsb' b d = x.extractLsb' (a + b) d := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_extractLsb', hi, decide_true, Bool.true_and, show b + i < c by omega]
  rw [Nat.add_assoc]

/-- A lane of a vector widened with zeros. -/
theorem extractLsb'_setWidth_wide {n : Nat} (x : BitVec n) (m s d : Nat) (h : n ≤ m) :
    (x.setWidth m).extractLsb' s d = x.extractLsb' s d := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_extractLsb', getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hs : s + i < m
  · simp [hs]
  · simp only [hs, decide_false, Bool.false_and]
    rw [getLsbD_of_ge _ _ (by omega)]

/-- A lane of the low bits. -/
theorem extractLsb'_take {n : Nat} (x : BitVec n) (k s d : Nat) (h : s + d ≤ k) :
    (x.take k).extractLsb' s d = x.extractLsb' s d := by
  unfold BitVec.take
  rw [extractLsb'_extractLsb' _ _ _ _ _ h, Nat.zero_add]

/-- A 64-bit lane of 128-bit lanes `ofLanes` builds: half of one of them. -/
theorem extractLsb'_ofLanes128 {n : Nat} (f : Nat → BitVec 128) (l q : Nat) (hl : l < n / 128) (hq : q < 2) :
    (BitVec.ofLanes n 128 f).extractLsb' (128 * l + 64 * q) 64 = (f l).extractLsb' (64 * q) 64 := by
  have := lane_ofLanes (w := n) f (i := l) (by decide) hl
  unfold BitVec.lane at this
  rw [← extractLsb'_extractLsb' (BitVec.ofLanes n 128 f) (128 * l) (64 * q) 128 64 (by omega), this]

/-- A 64-bit lane of 64-bit lanes `ofLanes` builds. -/
theorem extractLsb'_ofLanes64 {n : Nat} (f : Nat → BitVec 64) (i : Nat) (hi : i < n / 64) :
    (BitVec.ofLanes n 64 f).extractLsb' (64 * i) 64 = f i := by
  have := lane_ofLanes (w := n) f (i := i) (by decide) hi
  unfold BitVec.lane at this
  exact this

/-- **A lane of `clmulLanes`**: half of the carry-less product of the lanes the immediate picks. -/
theorem extractLsb'_clmulLanes {n : Nat} (a b : BitVec n) (imm : BitVec 8) (l q : Nat) (hl : l < n / 128)
    (hq : q < 2) :
    (BitVec.clmulLanes a b imm).extractLsb' (128 * l + 64 * q) 64 =
      (BitVec.clmul (a.lane 64 (2 * l + (imm.getLsbD 0).toNat))
        (b.lane 64 (2 * l + (imm.getLsbD 4).toNat))).extractLsb' (64 * q) 64 := by
  unfold BitVec.clmulLanes
  exact extractLsb'_ofLanes128 _ l q hl hq

/-- `extractLsb'_clmulLanes` at a lane's bit offset `s`, as simp meets it. -/
theorem extractLsb'_clmulLanes_at {n : Nat} (a b : BitVec n) (imm : BitVec 8) (s : Nat) (hs : s % 64 = 0)
    (hn : s + 64 ≤ n) (hn' : n % 128 = 0) :
    (BitVec.clmulLanes a b imm).extractLsb' s 64 =
      (BitVec.clmul (a.lane 64 (2 * (s / 128) + (imm.getLsbD 0).toNat))
        (b.lane 64 (2 * (s / 128) + (imm.getLsbD 4).toNat))).extractLsb' (s % 128) 64 := by
  have hs' : s % 128 % 64 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 128)]; exact hs
  have h1 : 128 * (s / 128) + 64 * (s % 128 / 64) = s := by
    have := Nat.div_add_mod s 128; have := Nat.div_add_mod (s % 128) 64; omega
  have h2 : 64 * (s % 128 / 64) = s % 128 := by have := Nat.div_add_mod (s % 128) 64; omega
  have h := extractLsb'_clmulLanes a b imm (s / 128) (s % 128 / 64) (by omega) (by omega)
  rw [h1, h2] at h
  exact h

/-- `extractLsb'_ofLanes64` at a lane's bit offset `s`. -/
theorem extractLsb'_ofLanes64_at {n : Nat} (f : Nat → BitVec 64) (s : Nat) (hs : s % 64 = 0) (hn : s + 64 ≤ n) :
    (BitVec.ofLanes n 64 f).extractLsb' s 64 = f (s / 64) := by
  have h := extractLsb'_ofLanes64 (n := n) f (s / 64) (by omega)
  rw [show 64 * (s / 64) = s by omega] at h
  exact h

/-- The bits of an 8-bit immediate. -/
theorem getLsbD_ofNat8_toNat (imm i : Nat) (hi : i < 8) :
    ((BitVec.ofNat 8 imm).getLsbD i).toNat = imm / 2 ^ i % 2 := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : imm / 2 ^ i % 2 = 1 <;> simp [h] <;> omega

theorem toNat_lanes4 (a b c d : BitVec 64) :
    ((d ++ c ++ (b ++ a)).setWidth 512).toNat = a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat + 2 ^ 192 * d.toNat := by
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_append_eq_mul_add]
  omega

/-- The lanes of four lanes, as `VSym.lanes4` evaluates. -/
theorem extractLsb'_lanes4_0 (a b c d : BitVec 64) : ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 0 64 = a := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem extractLsb'_lanes4_64 (a b c d : BitVec 64) : ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 64 64 = b := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem extractLsb'_lanes4_128 (a b c d : BitVec 64) :
    ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 128 64 = c := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem extractLsb'_lanes4_192 (a b c d : BitVec 64) :
    ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 192 64 = d := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem lane_eq_extractLsb' {n : Nat} (x : BitVec n) (i : Nat) : x.lane 64 i = x.extractLsb' (64 * i) 64 := rfl

end

end BitVec

namespace X86

public section

theorem lane_vext (w : AvxWidth) (x : w.type) (s : Nat) : (vext w x).extractLsb' s 64 = x.extractLsb' s 64 :=
  BitVec.extractLsb'_setWidth_wide _ _ _ _ (by cases w <;> decide)

theorem lane_vlow (w : AvxWidth) (x : BitVec 512) (s : Nat) (h : s + 64 ≤ w.bits) :
    (vlow w x).extractLsb' s 64 = x.extractLsb' s 64 :=
  BitVec.extractLsb'_take _ _ _ _ h

end

end X86
