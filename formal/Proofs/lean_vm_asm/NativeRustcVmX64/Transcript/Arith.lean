module

public import Elf.X64.Sym

/-!
# Byte arithmetic of the transcript's x86-64 blocks

A `bool` set in a low byte (`merge_one_mod`) and kept by a 32-bit move (`trunc32_mod`).
-/

namespace NativeRustcVmX64.Transcript

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

/-- `mov $1, %bl`: the low byte `1`. -/
theorem merge_one_mod (x : BitVec 64) :
    (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)).toNat % 256 = 1 := by
  have h := congrArg BitVec.toNat (low8_replaceLow x (low .W8 (BitVec.ofNat 64 1)))
  rw [toNat_low, toNat_low] at h
  exact h

/-- `mov %ebx, %eax`: the low byte kept. -/
theorem trunc32_mod (x : BitVec 64) :
    (UnOp.apply .trunc .W32 x).toNat % 256 = x.toNat % 256 := by
  rw [UnOp.apply, toNat_ext, toNat_low]
  exact Nat.mod_mod_of_dvd _ (by native_decide)

end

end NativeRustcVmX64.Transcript
