module

public import NativeRustcX64.XmssVerify.Blocks

/-!
# The digits as the loop `b8` computes them

Turn `j` of the loop loads the digest's byte `j / 2` (`movzbl`), shifts a copy right by
`6 - 4 (j % 2)` and another by `4 - 4 (j % 2)` (`shrb %cl`, the count `(4 j & 4) ^ 6` and
`(4 j & 4) ^ 2`), and stores each `andb $3` as a byte (`digS`): digits `2 j` and `2 j + 1` of
`digits` (`byteOf_digS`). The first `n` digits of a digest: `digitsPre`.
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustc NativeRustcX64.Sym

@[expose] public section

/-- The frame's byte `k`, zero-extended (`movzbl`). -/
def zbS (k : Nat) : Sym := .un (.zext .W8) .W32 (.load 0 k 1)

/-- The digit the loop stores from the frame's byte `k` shifted right by `s`: `shrb` of a byte
register, then `andb $3`. -/
def digS (k s : Nat) : Sym :=
  .un .trunc .W8 (.bin .merge .W8 (.bin .merge .W8 (zbS k) (.bin .shr .W8 (zbS k) (.lit s)))
    (.bin .and .W8 (.bin .merge .W8 (zbS k) (.bin .shr .W8 (zbS k) (.lit s))) (.lit 3)))

/-- The first `n` digits of the digest `D`, as `digits` computes them. -/
def digitsPre (D : List UInt8) (n : Nat) : List UInt8 :=
  (List.range n).map fun i ↦ (D.getD (i / 4) 0 >>> (6 - 2 * (i % 4)).toUInt8) &&& 3

end

public section

theorem length_digitsPre (D : List UInt8) (n : Nat) : (digitsPre D n).length = n := by
  simp [digitsPre]

theorem digitsPre_succ2 (D : List UInt8) (n : Nat) :
    digitsPre D (n + 2) = digitsPre D n ++
      [(D.getD (n / 4) 0 >>> (6 - 2 * (n % 4)).toUInt8) &&& 3,
        (D.getD ((n + 1) / 4) 0 >>> (6 - 2 * ((n + 1) % 4)).toUInt8) &&& 3] := by
  simp [digitsPre, List.range_succ]

/-- `digits` are the first 80. -/
theorem digits_eq (D : List UInt8) : Xmss.digits D = digitsPre D 80 := rfl

/-- A byte register write keeps the written byte. -/
theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  simp only [BinOp.apply, BitVec.replaceLow, BitVec.drop, low, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.append_eq, BitVec.getLsbD_append]
  simp [hi, show i < 64 by omega]

/-- **A stored digit**: the byte `b` loaded, shifted right by `s < 8`, its low two bits. -/
theorem byteOf_digS [Labels] (env : Env) (k : Nat) {s : Nat} (hs : s < 8) {b : UInt8}
    (hb : env.load 0 k 1 = BitVec.ofNat 64 b.toNat) :
    byteOf ((digS k s).eval env) 0 = (b >>> s.toUInt8) &&& 3 := by
  have hc : shiftCount .W8 (BitVec.ofNat 64 s) = s := shiftCount_lit .W8 s (by simp [Width.bits]; omega)
  have hand : ∀ x y : BitVec 64, BinOp.apply .and .W8 x y = ext .W8 (low .W8 x &&& low .W8 y) :=
    fun _ _ ↦ rfl
  have hshr : ∀ x y : BitVec 64,
      BinOp.apply .shr .W8 x y = ext .W8 ((low .W8 x).ushiftRight (shiftCount .W8 y)) := fun _ _ ↦ rfl
  apply UInt8.toNat_inj.mp
  simp only [digS, zbS, Sym.eval, UnOp.apply, byteOf, Nat.pow_zero, Nat.mul_zero, Nat.div_one,
    UInt8.toNat_ofNat', toNat_ext, low_ext, low8_merge, hand, hshr, hc, hb]
  have := b.toNat_lt
  simp only [BitVec.ushiftRight_eq, toNat_low, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    toNat_ext, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat,
    Width.bits, UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  rw [show b.toNat % 2 ^ 64 % 2 ^ 8 % 2 ^ 32 % 2 ^ 8 = b.toNat by omega,
    show s % 2 ^ 8 % 8 = s by omega, show (3 : Nat) % 2 ^ 64 % 2 ^ 8 = (3 : UInt8).toNat from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by native_decide))]

end

end NativeRustcX64.XmssVerifyProof.Codeword
