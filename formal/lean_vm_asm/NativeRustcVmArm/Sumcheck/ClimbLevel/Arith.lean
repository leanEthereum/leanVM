module

public import NativeRustcVmArm.Sumcheck.ClimbLevel.Exec
public import NativeRustcVmArm.Sumcheck.Common
public import Mathlib.Tactic.Ring

/-!
# `climb_level`'s address and test arithmetic (AArch64)

The node addresses `X22 + X20 · 40` (`addr40`), the counters (`ofNat_add`), and the blocks'
tests as numbers: an index against `n` (`ult_ofNat`), the sibling test (`eor_beq_one`), a key's
low bit (`getLsbD_low_zero`, `Sumcheck/Common`), the parents' count against `230` (`beq_230`), a
key halved (`ubfm_half`).
-/

namespace NativeRustcVmArm.Sumcheck.ClimbLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript

public section

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply]

theorem ofNat_cast (n : Nat) : BitVec.ofNat 64 n = (n : BitVec 64) :=
  (BitVec.natCast_eq_ofNat 64 n).symm

/-- `i · 40 + x`: the node at `40 i`. -/
theorem addr40 (x : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 40)) x =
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
theorem eor_beq_one (x y : UInt64) :
    (BinOp.apply .eor .W64 x.toBitVec y.toBitVec == BitVec.ofNat 64 1) = decide (y ^^^ x = 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toBitVec_xor, UInt64.xor_comm]
  constructor
  · intro h; exact UInt64.toBitVec_inj.mp h
  · intro h; rw [h]; rfl

/-- The parents' count is not `230`. -/
theorem beq_230 {p : Nat} (hp : p < 230) :
    (BitVec.ofNat 64 p == BitVec.ofNat 64 230) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

end

end NativeRustcVmArm.Sumcheck.ClimbLevel
