module

public import Elf.Arm.Sym

namespace NativeRustcVmArm.Transcript.BulkCount

open NativeRustcArm NativeRustcArm.Sym

@[expose] public section

/-- The remaining bytes after `i` of the `n` cubic elements. -/
def remaining (n i : Nat) : BitVec 64 := BitVec.ofNat 64 (24 * (n - i))

/-- Both bulk loops initialize X21 with `8 * (n + 2 * n)`. -/
def initial : Sym := .un (.ubfm 61 60) .W64
  (.bin .add .W64 (.reg .X2) (.un (.shift .LSL 1) .W64 (.reg .X2)))

/-- Both loops continue when subtracting one element did not set the zero flag. -/
def more : SBool := (SBool.cmp .eq .W64 (.reg .X21) (.lit 24)).not

end

public section

/-- The prologue's shifted add and bitfield move give the initial byte count. -/
theorem initial_eval [Kraken.Labels] (e : Env) : initial.eval e = remaining (e.regs .X2).toNat 0 := by
  simp only [initial, remaining, Nat.sub_zero, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, shiftW]
  apply BitVec.eq_of_toNat_eq
  simp only [evalUBFM, show ¬ (60 % 64 ≥ 61 % 64) by decide, ite_false,
    BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.take, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    MemWidth.bits, RegWidth.bits]
  let n := (e.regs .X2).toNat
  change ((n + n * 2 % 2 ^ 64) % 2 ^ 64 % 2 ^ 61 % 2 ^ 64 * 8) % 2 ^ 64 =
    24 * n % 2 ^ 64
  omega

/-- One successful round consumes exactly one 24-byte element. -/
theorem advance {n i : Nat} (hi : i < n) : remaining n i - 24#64 = remaining n (i + 1) := by
  unfold remaining
  rw [show 24 * (n - i) = 24 * (n - (i + 1)) + 24 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- A nonzero remainder means there is another element, without a modular alias. -/
theorem more_eval [Kraken.Labels] {e : Env} {n i : Nat} (hx : e.regs .X21 = remaining n i)
    (hi : i < n) (hn : 24 * n ≤ 2 ^ 64) : more.eval e = decide (i + 1 ≠ n) := by
  have hrem : 24 * (n - i) < 2 ^ 64 := by omega
  have heq : (remaining n i == 24#64) = decide (i + 1 = n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    rw [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem]
    change 24 * (n - i) = 24 ↔ i + 1 = n
    omega
  simp only [more, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hx, heq]
  by_cases h : i + 1 = n <;> simp [h]

end

end NativeRustcVmArm.Transcript.BulkCount
