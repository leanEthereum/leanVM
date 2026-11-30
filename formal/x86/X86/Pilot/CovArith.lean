module

public import X86.Sym

/-!
# `coverage::sorted_firsts`: the binary's arithmetic on numbers

The walks' values as numbers when nothing wraps: sums, products, the shift by six (a claim's offset), the decrement,
and the block count's `tzcnt` and shift on a power of two.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym

@[expose] public section

theorem add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (BinOp.apply .add .W64 x y).toNat = x.toNat + y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem mul_toNat {x y : BitVec 64} (h : x.toNat * y.toNat < 2 ^ 64) :
    (BinOp.apply .mul .W64 x y).toNat = x.toNat * y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

theorem lit_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem shl6_toNat {x : BitVec 64} (h : x.toNat * 64 < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 6)).toNat = x.toNat * 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount, shiftMask]
  rw [show ((low .W8 (BitVec.ofNat 64 6)).toNat &&& 0x3f) = 6 from rfl, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa using h)]

theorem ctz_pow {j : Nat} (hj : j < 64) : (BitVec.ofNat 64 (2 ^ j)).ctz.toNat = j := by
  have hp : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have hx : BitVec.ofNat 64 (2 ^ j) ≠ 0#64 := by
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [lit_toNat hp] at h1
    exact absurd h1 (Nat.ne_of_gt (Nat.two_pow_pos j))
  have h1 := BitVec.getLsbD_true_ctz_of_ne_zero hx
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.2.symm

/-- `tzcnt (w + w)` at `w = 2 ^ kk`. -/
theorem tz_toNat {x : BitVec 64} {kk : Nat} (hx : x.toNat = 2 ^ kk) (hk : kk + 1 < 64) :
    (UnOp.apply .tzcnt .W64 (BinOp.apply .add .W64 x x)).toNat = kk + 1 := by
  have hp : 2 ^ (kk + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have e : BinOp.apply .add .W64 x x = BitVec.ofNat 64 (2 ^ (kk + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [add_toNat (by rw [hx, ← Nat.two_mul, ← Nat.pow_succ']; exact hp), lit_toNat hp, hx, Nat.pow_succ]
    omega
  simp only [UnOp.apply, low_W64, ext_W64]
  rw [e]
  exact ctz_pow hk

/-- A right shift by less than 64. -/
theorem shr_toNat {x y : BitVec 64} (hy : y.toNat < 64) :
    (BinOp.apply .shr .W64 x y).toNat = x.toNat / 2 ^ y.toNat := by
  have hs : shiftCount .W64 y = y.toNat := by
    unfold shiftCount shiftMask
    have h8 : (low .W8 y).toNat = y.toNat := by
      simp only [low, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by show y.toNat < 2 ^ 8; omega)
    rw [h8, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  show (x >>> y.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ite_eval [Labels] (env : Env) (c : SBool) (a b : Sym) :
    (Sym.ite c a b).eval env = if c.eval env then a.eval env else b.eval env := rfl

/-- `min` as the binary's conditional move. -/
theorem ite_ult {x y : BitVec 64} :
    (if CmpOp.apply .ult .W64 x y then x else y).toNat = min x.toNat y.toNat := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : x.toNat < y.toNat
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- `min` as the binary's other conditional move. -/
theorem ite_nult {x y : BitVec 64} :
    (if !CmpOp.apply .ult .W64 x y then y else x).toNat = min x.toNat y.toNat := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : x.toNat < y.toNat
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

end

end X86.Pilot.CovPass
