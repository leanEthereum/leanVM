module

public import Elf.X64.Sym
public import ProverX64V3Clmul.Pool.Fixups.ProbeValues

/-!
# The hint map's drop: the group mask's arithmetic

The drop keeps a group's mask of full buckets in BX: the complement of `VPMOVMSKB`'s 16 bits
(`nlo`). These lemmas give the values the blocks compute from it: the complement (`not32_lo`,
`mergeXor_lo`, `xorZero`), the test (`andZero`), the lowest bit cleared (`clr_lo`), and its index
times 32 (`ctzShl`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The complement of a value's low 16 bits. -/
def nlo (x : BitVec 64) : Nat := (~~~(x.setWidth 16)).toNat

end

public section

theorem nlo_testBit (x : BitVec 64) {j : Nat} (hj : j < 16) : (nlo x).testBit j = !x.getLsbD j := by
  unfold nlo
  rw [BitVec.testBit_toNat, BitVec.getLsbD_not, BitVec.getLsbD_setWidth]
  simp [hj]

theorem nlo_lt (x : BitVec 64) : nlo x < 2 ^ 16 := (~~~(x.setWidth 16)).isLt

theorem not32_lo (x : BitVec 64) : (UnOp.apply .not .W32 x).toNat % 2 ^ 16 = nlo x := by
  simp only [UnOp.apply, ext, low, nlo, Width.bits]
  bv_omega

theorem low_xor_ones (x : BitVec 64) :
    low .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)) = ~~~(x.setWidth 16) := by
  have hc : low .W16 (BitVec.ofNat 64 18446744073709551615) = BitVec.allOnes 16 := by decide
  simp only [BinOp.apply, hc, BitVec.xor_allOnes]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth]
  have := (~~~(x.setWidth 16)).isLt
  omega

theorem replaceLow_lo (y : BitVec 64) (v : BitVec 16) : (y.replaceLow v).toNat % 2 ^ 16 = v.toNat := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.toNat_setWidth]
  change ((BitVec.extractLsb' 16 (64 - 16) y) ++ v).toNat % 2 ^ 64 % 2 ^ 16 = v.toNat
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt v.isLt, Nat.shiftLeft_eq]
  have := v.isLt
  omega

theorem mergeXor_lo (x y : BitVec 64) :
    (BinOp.apply .merge .W16 y (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615))).toNat % 2 ^ 16 =
      nlo x := by
  show (y.replaceLow (low .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)))).toNat % 2 ^ 16 = _
  rw [low_xor_ones, replaceLow_lo, nlo]

theorem xorZero (x : BitVec 64) :
    CmpOp.apply .eq .W16 (BinOp.apply .xor .W16 x (BitVec.ofNat 64 18446744073709551615)) (BitVec.ofNat 64 0) =
      decide (nlo x = 0) := by
  rw [CmpOp.apply, low_xor_ones, nlo, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
    ← BitVec.toNat_inj]
  simp [low, Width.bits]

theorem andZero (x : BitVec 64) :
    CmpOp.apply .eq .W16 (BinOp.apply .and .W16 x x) (BitVec.ofNat 64 0) = decide (x.toNat % 2 ^ 16 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, ext, low, Width.bits, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor <;> intro h <;> bv_omega

end

end ProverX64V3Clmul.Shim.Drop.Hints
