module

public import Elf.X64.Sym.Cfg.Div
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `MerkleBuilder::absorb`: the divisions' and the shape checks' arithmetic

The results of `absorb`'s divisions (`step_div`, `Elf.X64.Sym.Div`), which the walks take as the cut's ghosts
`40` and `41` (`At2.update`, `Elf.X64.Sym.Cfg.Div`), and the values of the shape checks' operations.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The divisions' arithmetic -/

/-- `x << 3`, below `2^64`. -/
theorem shl3_apply {x : Nat} (hx : 8 * x < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x * 2 ^ 3 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hx]
  omega

/-- The test of the 32-bit path: both operands below `2^32`. -/
theorem shr_or_eq_zero {n w : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 w)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) =
      decide (n < 2 ^ 32 ∧ w < 2 ^ 32) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rw [show (BitVec.toNat (low .W8 (BitVec.ofNat 64 32)) &&& shiftMask .W64) = 32 from rfl]
  show ((BitVec.ofNat 64 n ||| BitVec.ofNat 64 w) >>> (32 : Nat)).toNat =
    (0 : BitVec 64).toNat ↔ _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hw]
  rw [Nat.shiftRight_eq_div_pow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · simp at h
    · exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro h
    exact Or.inr (Nat.or_lt_two_pow h.1 h.2)

/-- The 64-bit division's results. -/
theorem div64_apply (n w : Nat) (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    udivW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, low, Width.bits, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show w < 18446744073709551616 by omega)]

/-- The 32-bit division's results. -/
theorem div32_apply (n w : Nat) (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
      BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
        BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, UnOp.apply, low, ext, Width.bits,
    Nat.mod_eq_of_lt (show n < 4294967296 by omega), Nat.mod_eq_of_lt (show w < 4294967296 by omega)]

/-- The low 32 bits of a value below `2^32`. -/
theorem trunc32_apply {n : Nat} (hn : n < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, Width.bits, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

/-- The low 32 bits of a nonzero value below `2^32` are not zero. -/
theorem low32_ne {n : Nat} (hn : n < 2 ^ 32) (h0 : 0 < n) : low .W32 (BitVec.ofNat 64 n) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
  change n % 2 ^ 64 % 2 ^ 32 = 0 at this
  omega

/-- A nonzero value below `2^64` is not zero. -/
theorem ofNat_ne {n : Nat} (hn : n < 2 ^ 64) (h0 : 0 < n) : low .W64 (BitVec.ofNat 64 n) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low_W64, BitVec.toNat_ofNat] at this
  change n % 2 ^ 64 = 0 at this
  omega

/-! ## The shape checks' arithmetic -/

/-- A 64-bit `==`. -/
theorem eq_apply (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- `test x, x`'s operand. -/
theorem and_self_apply (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply]

/-- A 64-bit product that does not wrap. -/
theorem mul_apply_toNat {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (BinOp.apply .mul .W64 a b).toNat = a.toNat * b.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

/-- A 64-bit logical right shift by a count below 64. -/
theorem shr_apply_toNat (x : BitVec 64) {c : Nat} (hc : c < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 c)).toNat = x.toNat >>> c := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
    unfold shiftCount shiftMask
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  exact BitVec.toNat_ushiftRight x c

/-- `min(x, 256)` by a compare and a `cmov`. -/
theorem min256_toNat (x : BitVec 64) :
    (if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 256) = true then x else BitVec.ofNat 64 256).toNat =
      min x.toNat 256 := by
  by_cases hx : x.toNat < 256
  · rw [ite_eq_left (by simpa [CmpOp.apply, BitVec.ult] using hx)]
    omega
  · rw [ite_eq_right (by simpa [CmpOp.apply, BitVec.ult] using hx)]
    simp only [BitVec.toNat_ofNat]
    omega

/-- A value is the literal of its number. -/
theorem eq_ofNat_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverAsm.Commit.X64.Absorb
