module

public import NativeRustcVmX64.Sumcheck.ClimbLevel.Exec
public import Mathlib.Tactic.Ring

/-!
# `climb_level`'s address and test arithmetic (x86-64)

The node addresses `RSI + 8 (R + 4 R)` (`addr40`), the counters (`ofNat_succ`), and the blocks'
tests as numbers: an index against `n` (`ult_ofNat`), the sibling test (`xor_beq_one`), a key's
low bit (`and1_beq_zero`), the parents' count against `230` (`beq_230`).
-/

namespace NativeRustcVmX64.Sumcheck.ClimbLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVm.Transcript

public section

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low_W64, ext_W64]

theorem ofNat_cast (n : Nat) : BitVec.ofNat 64 n = (n : BitVec 64) :=
  (BitVec.natCast_eq_ofNat 64 n).symm

/-- `x + 8 (i + 4 i)`: the node at `40 i`. -/
theorem addr40 (x : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) =
      off x (40 * i) := by
  simp only [add64, mul64, off, ofNat_cast, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem ofNat_add (i j : Nat) : BitVec.ofNat 64 i + BitVec.ofNat 64 j = BitVec.ofNat 64 (i + j) := by
  simp only [ofNat_cast, Nat.cast_add]

/-- `i < y`, as `ult`. -/
theorem ult_ofNat {i : Nat} (hi : i < 2 ^ 64) (y : BitVec 64) :
    (BitVec.ofNat 64 i).ult y = decide (i < y.toNat) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]

/-- The sibling test. -/
theorem xor_beq_one (x y : UInt64) :
    (BinOp.apply .xor .W64 y.toBitVec x.toBitVec == BitVec.ofNat 64 1) = decide (y ^^^ x = 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toBitVec_xor]
  constructor
  · intro h; exact UInt64.toBitVec_inj.mp h
  · intro h; rw [h]; rfl

/-- A key's low bit. -/
theorem and1_beq_zero (x : UInt64) :
    (low .W8 (BinOp.apply .and .W8 x.toBitVec (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0)) =
      decide (x % 2 = 0) := by
  simp only [BinOp.apply, low_ext]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [low, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (Width.W8).bits = 8 from rfl, Nat.and_one_is_mod, ← UInt64.toNat_inj]
  simp only [UInt64.toNat_mod, UInt64.toNat_toBitVec, UInt64.reduceToNat]
  omega

/-- The parents' count is not `230`. -/
theorem beq_230 {p : Nat} (hp : p < 230) :
    (low .W64 (BitVec.ofNat 64 p) == low .W64 (BitVec.ofNat 64 230)) = false := by
  rw [low_W64, low_W64]
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

end

end NativeRustcVmX64.Sumcheck.ClimbLevel
