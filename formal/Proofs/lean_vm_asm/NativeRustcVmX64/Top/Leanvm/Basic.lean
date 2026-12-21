module

public import NativeRustcVmX64.Top.Leanvm.Exec
public import NativeRustcVmX64.Top.Verify
public import NativeRustcVm.WordView

/-!
# Helpers of the x86-64 proof of `leanvm_verify`

The entry's tests as the symbolic executor leaves them (`cond_b0` the counts below `2^32`,
`cond_b1` the working area's count, `cond_area` an area nonzero and aligned, `cond_b10` the
header), the context's words (`ctxWord`), `movzbl %al, %eax` (`zext_okAl`).
-/

namespace NativeRustcVmX64.Top.Leanvm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm
open NativeVm.Transcript (wd)

public section

theorem leanvmVerifyStack_eq : leanvmVerifyStack = 18768 := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 48 := by decide
theorem slots_ge : ∀ p ∈ slots, 40 ≤ p.1 := by decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

theorem low8_toNat (x : BitVec 64) : (low .W8 x).toNat = x.toNat % 256 := by
  simp [low, BitVec.toNat_setWidth]

/-- A word of the context. -/
theorem ctxWord {d : DataMem} {ctx v : UInt64} {k : Nat}
    (h : NativeRustcVm.wordView d (wd ctx k) = some v) :
    NativeRustcVm.WordAt d (ctx.toBitVec + BitVec.ofNat 64 (8 * k)) v := by
  have := NativeRustcVm.wordAt_of_wordView h
  rwa [NativeRustcVm.toBitVec_wd] at this

/-- `b0`: the proof's length and the program's word count, both below `2^32`. -/
theorem cond_b0 [Kraken.Labels] (env : Env) {x y : BitVec 64} (hx : env.load 1 24 8 = x) (hy : env.load 1 8 8 = y) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 24 8) (.load 1 8 8)) (.lit 32))
      (.lit 0)).not.eval env = !decide (x.toNat < 2 ^ 32 ∧ y.toNat < 2 ^ 32) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hx, hy, shiftCount,
    shiftMask]
  congr 1
  have e : (low .W8 (BitVec.ofNat 64 32)).toNat &&& 63 = 32 := by decide
  rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  constructor
  · intro h
    have h' : (x.toNat ||| y.toNat) < 2 ^ 32 := by
      have := Nat.div_eq_zero_iff_lt (by positivity : 0 < 2 ^ 32) |>.mp (by simpa using h)
      exact this
    exact ⟨lt_of_le_of_lt Nat.left_le_or h', lt_of_le_of_lt Nat.right_le_or h'⟩
  · rintro ⟨h1, h2⟩
    simp only [Nat.zero_mod]
    exact Nat.div_eq_of_lt (Nat.or_lt_two_pow h1 h2)

/-- `b1`: the working area's count below `WORK_WORDS`. -/
theorem cond_b1 [Kraken.Labels] (env : Env) {x : BitVec 64} (hx : env.load 1 72 8 = x) :
    (SBool.cmp .ult .W64 (.load 1 72 8) (.lit 100196)).eval env = decide (x.toNat < 100196) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hx, BitVec.ult, BitVec.toNat_ofNat]
  rfl

theorem and7_eq (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 7)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 8 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_ext]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_and,
    low8_toNat, low8_toNat]
  have e : (BitVec.ofNat 64 7).toNat % 256 = 2 ^ 3 - 1 := by decide
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  simp only [low8_toNat, BitVec.toNat_ofNat]
  omega

theorem nz_eq (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rfl

/-- `b2`, `b3`: an area zero or misaligned. -/
theorem cond_area [Kraken.Labels] (env : Env) (r₁ r₂ : Reg64) {o : Nat} {x : BitVec 64} (h : env.load 1 o 8 = x) :
    (areaBad r₁ r₂ o).eval env = !decide (x ≠ 0 ∧ x.toNat % 8 = 0) := by
  simp only [areaBad, SBool.eval, Sym.eval, h, and7_eq, nz_eq]
  simp only [CmpOp.apply, BinOp.apply, low_ext, low8_replaceLow]
  by_cases h0 : x = 0#64 <;> by_cases h8 : x.toNat % 8 = 0 <;> simp [h0, h8]

/-- A zero test of a word in a register. -/
theorem cond_zero [Kraken.Labels] (env : Env) {r : Reg64} {x : BitVec 64} (h : env.regs r = x) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)).eval env = decide (x = 0) := by
  simp only [SBool.eval, Sym.eval, h, nz_eq]

/-- A zero test of a context word. -/
theorem cond_zero_load [Kraken.Labels] (env : Env) {o : Nat} {x : BitVec 64} (h : env.load 1 o 8 = x) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 o 8) (.load 1 o 8)) (.lit 0)).eval env =
      decide (x = 0) := by
  simp only [SBool.eval, Sym.eval, h, nz_eq]

/-- `b10`: the program holds its header. -/
theorem cond_b10 [Kraken.Labels] (env : Env) {x : BitVec 64} (h : env.regs .rsi = x) :
    (SBool.cmp .ult .W64 (.reg .rsi) (.lit 5)).not.eval env = !decide (x.toNat < 5) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h, BitVec.ult, BitVec.toNat_ofNat]
  rfl

/-- `movzbl %al, %eax`: RAX the `bool` in AL. -/
theorem zext_okAl {x : BitVec 64} {b : Bool} (h : x.toNat % 256 = (okWord b).toNat) :
    UnOp.apply (.zext .W8) .W32 x = (okWord b).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth]
  rw [show Width.W8.bits = 8 from rfl, show Width.W32.bits = 32 from rfl]
  simp only [UInt64.toNat_toBitVec]
  omega

end

end NativeRustcVmX64.Top.Leanvm
