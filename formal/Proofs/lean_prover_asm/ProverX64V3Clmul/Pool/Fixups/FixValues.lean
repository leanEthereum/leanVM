module

public import ProverX64V3Clmul.Pool.Fixups.ExecFix
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues
public import ProverX64V3Clmul.Pool.Fixups.Common

/-!
# A fixup's symbolic values (x86-64)

The values of the symbolic terms of a fixup's walks (`ExecFix`) on numbers: the key's hash
(`eval_hashS`, `Fold`'s `foldHash`) and its `h2` broadcast in XMM1 (`h2At_of_lanes`), the fixup's
bytes (`eval_zext8`, `eval_shr14`), the jump table's target (`eval_jtTarget`) and the counts'
addresses (`eval_base24`, `eval_setAddr`, `eval_kAddr`).
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverAsm.Model.Segments (foldHash h2)

@[expose] public section

/-- `Fold`'s multiplier, `0x9e3779b97f4a7c15`. -/
def foldC : BitVec 64 := 11400714819323198485#64

end

public section

/-! ## The hash -/

theorem foldHash_lo_hi {x : Nat} (hx : x < 2 ^ 32) :
    foldHash x = (foldC.toNat * x % 2 ^ 64) ^^^ (foldC.toNat * x / 2 ^ 64) := by
  simp only [foldHash, Nat.mod_eq_of_lt hx, foldC, BitVec.toNat_ofNat]
  rw [Nat.mul_comm x]

theorem hi_lt {x : Nat} (hx : x < 2 ^ 32) : foldC.toNat * x / 2 ^ 64 < 2 ^ 32 := by
  have : foldC.toNat < 2 ^ 64 := foldC.isLt
  apply Nat.div_lt_of_lt_mul
  calc foldC.toNat * x < 2 ^ 64 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt this hx
    _ = 2 ^ 64 * 2 ^ 32 := rfl

variable [Kraken.Labels] {env : Env}

theorem eval_hashS {x : Nat} (hrbx : env.regs .rbx = foldC)
    (hk : env.load 1 4 4 = BitVec.ofNat 64 x)
    (hx : x < 2 ^ 32) : hashS.eval env = BitVec.ofNat 64 (foldHash x) := by
  have hxl : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (by omega)
  have hh := hi_lt hx
  have hmh : BitVec.ofInt 64 ((foldC.unsigned * (BitVec.ofNat 64 x).unsigned) >>> (64 : Nat)) =
      BitVec.ofNat 64 (foldC.toNat * x / 2 ^ 64) := by
    simp only [BitVec.unsigned, BitVec.toNat_ofNat, hxl]
    rw [← Int.natCast_mul, ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.ofInt_natCast]
  simp only [hashS, Sym.eval, hrbx, hk]
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits]
  rw [hmh, foldHash_lo_hi hx]
  apply BitVec.eq_of_toNat_eq
  have hlt : foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64 < 2 ^ 64 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega)
  simp only [BitVec.toNat_xor, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, hxl]
  rw [Nat.mod_eq_of_lt (show foldC.toNat * x / 2 ^ 64 < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt,
    Nat.xor_comm]

omit [Kraken.Labels] in
/-- The low half's top 7 bits are `h2`: the high half is below `2 ^ 32`. -/
theorem h2_eq {x : Nat} (hx : x < 2 ^ 32) :
    (h2 (foldHash x)).toNat = foldC.toNat * x % 2 ^ 64 / 2 ^ 57 := by
  rw [ProverAsm.Model.Segments.h2, UInt8.toNat_ofNat', foldHash_lo_hi hx]
  have hh := hi_lt hx
  have hlo : foldC.toNat * x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have key : (foldC.toNat * x % 2 ^ 64 ^^^ foldC.toNat * x / 2 ^ 64) / 2 ^ 57 =
      foldC.toNat * x % 2 ^ 64 / 2 ^ 57 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide)
        (by omega : 32 ≤ i + 57))), Bool.xor_false]
  rw [key]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))

omit [Kraken.Labels] in
theorem toNat_ushiftRight' {n : Nat} (x : BitVec n) (s : Nat) :
    (x.ushiftRight s).toNat = x.toNat >>> s :=
  BitVec.toNat_ushiftRight x s

omit [Kraken.Labels] in
theorem rep8bv_byte (y : BitVec 8) {t : Nat} (ht : t < 8) :
    (rep8bv y).toNat / 2 ^ (8 * t) % 256 = y.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    ← BitVec.getLsbD, ← BitVec.getLsbD]
  by_cases hi : i < 8
  · rw [getLsbD_rep8bv _ _ (by omega), show (i + 8 * t) % 8 = i by omega]
    simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge y i (by omega)).symm

/-- **XMM1's bytes are the key's `h2`.** -/
theorem h2At_of_lanes {x : Nat} (hrbx : env.regs .rbx = foldC)
    (hk : env.load 1 4 4 = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) {z : BitVec 512}
    (hv : VecOk env h2Lanes z) : H2At z (h2 (foldHash x)).toNat := by
  intro q hq
  have hj : q / 8 < 2 := by omega
  rw [vbyte, hv (q / 8) (by omega)]
  have hl : vlaneAt h2Lanes (q / 8) = rep8 (mkUn .trunc .W8 (.un .trunc .W32 r11h2)) := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, h2Lanes, mkLanes, h]
  rw [hl, eval_rep8, rep8bv_byte _ (Nat.mod_lt _ (by decide)), h2_eq hx, toNat_low]
  simp only [r11h2, Sym.eval, UnOp.apply, BinOp.apply, low_W64, ext_W64, hrbx, hk, toNat_ext,
    toNat_low, Width.bits]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl, toNat_ushiftRight',
    BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow]
  have : foldC.toNat * x % 2 ^ 64 / 2 ^ 57 < 2 ^ 7 :=
    Nat.div_lt_of_lt_mul (by
      have := Nat.mod_lt (foldC.toNat * x) (show 0 < 2 ^ 64 by decide); omega)
  omega

/-! ## The fixup's bytes -/

theorem eval_zext8 {r o v : Nat} (h : env.load r o 1 = BitVec.ofNat 64 v) (hv : v < 256) :
    (Sym.un (.zext .W8) .W32 (.load r o 1)).eval env = BitVec.ofNat 64 v := by
  simp only [Sym.eval, h, UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_setWidth, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_shr14 {r o v : Nat} (h : env.load r o 4 = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) :
    (Sym.bin .shr .W32 (.load r o 4) (.lit 14)).eval env = BitVec.ofNat 64 (v / 2 ^ 14) := by
  simp only [Sym.eval, h, BinOp.apply]
  rw [show shiftCount .W32 (BitVec.ofNat 64 14) = 14 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, toNat_ushiftRight', toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]

theorem eval_rowS {row : Nat} (h : env.regs .r15 = BitVec.ofNat 64 row) (hr : row < 2 ^ 32) :
    rowS.eval env = BitVec.ofNat 64 (row % 2 ^ 14) := by
  simp only [rowS, Sym.eval, h, BinOp.apply]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_and, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt (show row < 2 ^ 64 by omega), Nat.mod_eq_of_lt hr,
    show 16383 % 2 ^ 64 % 2 ^ 32 = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]

/-! ## The counts' addresses -/

theorem eval_base24 {row dp : Nat} (h : env.regs .r15 = BitVec.ofNat 64 row) (hr : row < 2 ^ 32)
    (hd : env.load 1 0 8 = BitVec.ofNat 64 dp) :
    base24.eval env = BitVec.ofNat 64 (dp + 24 * (row % 2 ^ 14)) := by
  have hrs := eval_rowS h hr
  simp only [base24, Sym.eval] at hrs ⊢
  rw [hd]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hrs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

theorem eval_setAddr {row dp : Nat} (h : env.regs .r15 = BitVec.ofNat 64 row) (hr : row < 2 ^ 32)
    (hd : env.load 1 0 8 = BitVec.ofNat 64 dp) :
    setAddr.eval env = BitVec.ofNat 64 (dp + 16 * (row % 2 ^ 14) + 8) := by
  have hrs := eval_rowS h hr
  simp only [setAddr, Sym.eval] at hrs ⊢
  rw [hd]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hrs, show shiftCount .W32 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  have h14 : row % 2 ^ 14 < 2 ^ 14 := Nat.mod_lt _ (by decide)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, toNat_ext, BitVec.toNat_shiftLeft, toNat_low,
    Width.bits, Nat.shiftLeft_eq]
  omega

theorem eval_kAddr {row dp i : Nat} (h : env.regs .r15 = BitVec.ofNat 64 row) (hr : row < 2 ^ 32)
    (hd : env.load 1 0 8 = BitVec.ofNat 64 dp) (hi : env.regs .rdi = BitVec.ofNat 64 i) :
    kAddr.eval env = BitVec.ofNat 64 (dp + 176 * (row % 2 ^ 14) + (32 + 4 * i)) := by
  have hrs := eval_rowS h hr
  simp only [kAddr, Sym.eval] at hrs ⊢
  rw [hd, hi]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hrs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

end

end ProverX64V3Clmul.Pool.Fixups
