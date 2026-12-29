module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import Elf.X64.Sym.ReplaceLow

/-!
# Bytes and 32-bit counters of `from_iter`

The code counts a node's height also in 32 bits, and uses its low three bits only. A byte of a register is set to 1.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem low3_eq (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3

theorem merge_low (x : BitVec 64) : BitVec.setWidth 8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) = 1#8 :=
  setWidth_replaceLow x _

/-- `movb $1`. -/
theorem merge_mod (x : BitVec 64) : (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)).toNat % 8 = 1 := by
  have h := congrArg BitVec.toNat (merge_low x)
  rw [BitVec.toNat_setWidth] at h
  have h1 : (1#8).toNat = 1 := rfl
  omega

theorem flag_one (x : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false := by
  have h : BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 1) = 1 := by
    show ext .W8 (BitVec.setWidth 8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 1)) &&& low .W8 (BitVec.ofNat 64 1)) = 1
    rw [merge_low x]
    decide
  rw [h]
  decide

/-- `leal 1(%r8d)`. -/
theorem inc32 (x : BitVec 64) : (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 x)
    (BitVec.ofNat 64 1))).toNat % 8 = (x.toNat + 1) % 8 := by
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem trunc32 (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 8 = x.toNat % 8 := by
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

/-- `movzbl` and `andl $7`. -/
theorem byte7 (x : BitVec 64) : (BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32 x) (BitVec.ofNat 64 7)).toNat =
    x.toNat % 8 := by
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 7 % 2 ^ 64 % 2 ^ 32 = 7 from rfl, low3_eq]
  omega

variable [Kraken.Labels] {env : Env} {x : Sym}

/-- `testb $7`. -/
theorem c_and7b : (SBool.cmp .eq .W8 (.bin .and .W8 x (.lit 7)) (.lit 0)).eval env =
    decide ((x.eval env).toNat % 8 = 0) := by
  have h : (low .W8 (BinOp.apply .and .W8 (x.eval env) (BitVec.ofNat 64 7))).toNat = (x.eval env).toNat % 8 := by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show 7 % 2 ^ 64 % 2 ^ 8 = 7 from rfl, low3_eq]
    omega
  simp only [SBool.eval, Sym.eval, CmpOp.apply]
  rw [← h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact ⟨fun e ↦ congrArg BitVec.toNat e, fun e ↦ BitVec.eq_of_toNat_eq e⟩

theorem c_lt7 : (SBool.cmp .ult .W64 x (.lit 7)).eval env = decide ((x.eval env).toNat < 7) := by
  simp [SBool.eval, Sym.eval, DyingNext.cmp_ult]

end

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
