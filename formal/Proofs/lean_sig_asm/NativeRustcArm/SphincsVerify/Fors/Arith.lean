module

public import NativeRustcArm.SphincsVerify.Rev
public import NativeRustcArm.SphincsVerify.Ubfm
public meta import Elf.Arm.Sym.Basic
public meta import NativeRustc.Sphincs.Model

/-!
# The arithmetic of the trees' words

The bytes of the words the trees' loop builds: the key pair's word (`bytes_kp`), the leaf's index
word (`bytes_leafIdx`), a node's height and index words (`bytes_height`, `bytes_index`), and the
branch's test of bit `z` of a leaf index (`bit_test`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustcArm.Sym NativeRustc.Sphincs

@[expose] public section

/-- The value of a 32-bit `ORR`. -/
theorem orr32_toNat (x y : BitVec 64) :
    (BinOp.apply .orr .W32 x y).toNat = x.toNat % 2 ^ 32 ||| y.toNat % 2 ^ 32 := by
  simp only [BinOp.apply, Sym.low_W32, Sym.ext_W32, BitVec.toNat_setWidth, BitVec.toNat_or]
  have h := Nat.or_lt_two_pow (Nat.mod_lt x.toNat (by positivity : 0 < 2 ^ 32))
    (Nat.mod_lt y.toNat (by positivity : 0 < 2 ^ 32))
  apply Nat.mod_eq_of_lt
  have : 2 ^ 32 < 2 ^ 64 := by native_decide
  omega

theorem bytes_kp (x : UInt64) (hx : x.toNat < 256) :
    (List.range 4).map (byteOf (x <<< 24).toBitVec) = be32 x.toUInt32 := by
  have h : ∀ n : Nat, n < 256 →
      (List.range 4).map (byteOf (n.toUInt64 <<< 24).toBitVec) = be32 n.toUInt32 := by
    native_decide
  have := h x.toNat hx
  have e : x.toNat.toUInt64 = x := by simp
  have e' : x.toNat.toUInt32 = x.toUInt32 := by simp
  rwa [e, e'] at this

theorem bytes_leafIdx {c leaf : Nat} (hc : c < 17) (hl : leaf < 1024) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .orr .W32
      (leaf.toUInt64).toBitVec (UnOp.apply (.shift .LSL 10) .W32 (BitVec.ofNat 64 c))))) =
      be32 ((c <<< 10) + leaf).toUInt32 := by
  rw [bytes_rev32]
  congr 1
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat', Nat.toUInt32]
  rw [orr32_toNat]
  simp only [UnOp.apply, Sym.low_W32, Sym.ext_W32, BitVec.toNat_setWidth,
    shiftW, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have e1 : leaf.toUInt64.toBitVec.toNat = leaf := by simp; omega
  have hlt : leaf < 2 ^ 10 := by omega
  have e2 : (c % 2 ^ 64 % 2 ^ 32) <<< 10 % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = c <<< 10 := by
    rw [Nat.shiftLeft_eq]; omega
  have e3 : c <<< 10 < 2 ^ 32 := by rw [Nat.shiftLeft_eq]; omega
  rw [e1, e2, Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.or_comm,
    Nat.mod_eq_of_lt (by omega : leaf < 2 ^ 32)]

/-- A row of the frame: the base plus `o + s c`, as `c * s + (base + o)`. -/
theorem bv_row (b : BitVec 64) (c o s : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s))
      (b + BitVec.ofInt 64 o) = b + BitVec.ofNat 64 (o + s * c) := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
  rw [BitVec.ofInt_natCast, BitVec.ofNat_add, BitVec.ofNat_mul]
  ac_rfl

/-- A row of the frame, the base as the register's: `c * s + (b + o)`. -/
theorem bv_row' (b : BitVec 64) (c o s : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 s))
      (b + BitVec.ofNat 64 o) = b + BitVec.ofNat 64 (o + s * c) := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
  rw [BitVec.ofNat_add, BitVec.ofNat_mul]
  ac_rfl

/-- The branch's test of bit `z` of a leaf index. -/
theorem bit_test {z leaf : Nat} (hz : z < 10) (hl : leaf < 1024) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .lslv .W64 (BitVec.ofNat 64 1)
      (BitVec.ofNat 64 z)) (BitVec.ofNat 64 leaf)) (BitVec.ofNat 64 0) =
      decide (leaf >>> z &&& 1 = 0) := by
  have h : ∀ z : Nat, z < 10 → ∀ leaf : Nat, leaf < 1024 →
      CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .lslv .W64 (BitVec.ofNat 64 1)
        (BitVec.ofNat 64 z)) (BitVec.ofNat 64 leaf)) (BitVec.ofNat 64 0) =
        decide (leaf >>> z &&& 1 = 0) := by
    native_decide
  exact h z hz leaf hl

/-- A node's height word. -/
theorem bytes_height (z : Nat) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 z)
      (BitVec.ofNat 64 1)))) = be32 (z + 1).toUInt32 := by
  rw [bytes_rev32]
  congr 1
  apply UInt32.toNat.inj
  simp only [BinOp.apply, Sym.low_W32, Sym.ext_W32, UInt32.toNat_ofNat', Nat.toUInt32,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A node's index word. -/
theorem bytes_index {c z leaf : Nat} (hc : c < 17) (hz : z < 10) (hl : leaf < 1024) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .orr .W32
      (BinOp.apply .lslv .W32 (BitVec.ofNat 64 c) (BinOp.apply .sub .W32 (BitVec.ofNat 64 9)
        (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))))
      (UnOp.apply .trunc .W32 (UnOp.apply (.ubfm 1 63) .W64 (BinOp.apply .lsrv .W64
        (BitVec.ofNat 64 leaf) (BitVec.ofNat 64 z))))))) =
      be32 ((c <<< (10 - (z + 1))) + (leaf >>> (z + 1))).toUInt32 := by
  rw [bytes_rev32]
  congr 1
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat', Nat.toUInt32]
  have hA : (BinOp.apply .lslv .W32 (BitVec.ofNat 64 c) (BinOp.apply .sub .W32 (BitVec.ofNat 64 9)
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z)))).toNat = c * 2 ^ (9 - z) := by
    have hs : (BitVec.setWidth 32 9#64 - BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.setWidth 32 (BitVec.ofNat 64 z)))).toNat = 9 - z := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [BinOp.apply, UnOp.apply, Sym.low_W32, Sym.ext_W32, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, hs, RegWidth.bits, MemWidth.bits, BitVec.toNat_ofNat]
    have h9 : 2 ^ (9 - z) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [show (9 - z) % 2 ^ 64 % 2 ^ 32 % 32 = 9 - z by omega,
      show c % 2 ^ 64 % 2 ^ 32 = c by omega, Nat.shiftLeft_eq]
    have := Nat.mul_le_mul (show c ≤ 16 by omega) h9
    have : c * 2 ^ (9 - z) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  have hB : (UnOp.apply .trunc .W32 (UnOp.apply (.ubfm 1 63) .W64 (BinOp.apply .lsrv .W64
      (BitVec.ofNat 64 leaf) (BitVec.ofNat 64 z)))).toNat = leaf / 2 ^ (z + 1) := by
    simp only [UnOp.apply, BinOp.apply, Sym.low_W32, Sym.ext_W32, Sym.low_W64, Sym.ext_W64,
      BitVec.toNat_setWidth]
    have hd : leaf / 2 ^ (z + 1) ≤ leaf := Nat.div_le_self _ _
    rw [ubfm64 _ 1 63 (by omega) (by omega)]
    have hu : ∀ (x : BitVec 64) (n : Nat), (x.ushiftRight n).toNat = x.toNat / 2 ^ n :=
      fun x n => (BitVec.toNat_ushiftRight x n).trans (Nat.shiftRight_eq_div_pow _ _)
    simp only [hu, BitVec.toNat_ofNat, Nat.div_div_eq_div_mul, RegWidth.bits, MemWidth.bits]
    rw [show leaf % 2 ^ 64 = leaf by omega, show z % 2 ^ 64 % 64 = z by omega,
      show 2 ^ z * 2 ^ 1 = 2 ^ (z + 1) by rw [← Nat.pow_add]]
    rw [Nat.mod_eq_of_lt (by omega : leaf / 2 ^ (z + 1) < 2 ^ 63),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [orr32_toNat, hA, hB]
  have h9 : 2 ^ (9 - z) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul (show c ≤ 16 by omega) h9
  have hd : leaf / 2 ^ (z + 1) ≤ leaf := Nat.div_le_self _ _
  have hlt : leaf / 2 ^ (z + 1) < 2 ^ (9 - z) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    exact lt_of_lt_of_le (show leaf < 2 ^ 10 by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.mod_eq_of_lt (by omega : c * 2 ^ (9 - z) < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : leaf / 2 ^ (z + 1) < 2 ^ 32),
    show 10 - (z + 1) = 9 - z by omega, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]

/-- The key pair's word keeps its value through a 32-bit move. -/
theorem trunc_kp (x : UInt64) (hx : x.toNat < 256) :
    UnOp.apply .trunc .W32 (x <<< 24).toBitVec = (x <<< 24).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have e : (x <<< 24).toBitVec.toNat = x.toNat * 2 ^ 24 := by
    rw [UInt64.toBitVec_shiftLeft, show UInt64.toBitVec 24 % 64 = 24#64 by native_decide,
      BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat]
    show x.toNat * 2 ^ (24 % 2 ^ 64) % 2 ^ 64 = _
    rw [show 24 % 2 ^ 64 = 24 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [UnOp.apply, Sym.low_W32, Sym.ext_W32, BitVec.toNat_setWidth, e]
  omega

/-- The memory extension of the index `8 c`. -/
theorem memExt3_toNat {c : Nat} (hc : c < 2 ^ 60) :
    (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64 (BitVec.ofNat 64 c)).toNat = 8 * c := by
  simp only [UnOp.apply, BitVec.apply_mem_extend, BitVec.unsigned]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    show (↑c : Int) <<< 3 = ((8 * c : Nat) : Int) by push_cast; rw [Int.shiftLeft_eq]; omega,
    BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

end

end NativeRustcArm.SphincsVerifyProof
