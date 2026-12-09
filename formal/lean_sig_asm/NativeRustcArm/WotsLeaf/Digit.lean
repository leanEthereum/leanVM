module

public import NativeRustcArm.WotsLeaf.LoopExec
public import NativeRustcArm.WotsLeaf.Bytes
public import NativeRustcArm.WotsLeaf.KeyMath

/-!
# A digit of the codeword as the loop computes it

Turn `j`'s four writes are the two-bit pieces of the byte it reads, as `Sphincs.digits` takes them.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym

public section

theorem digit_pure : ∀ n < 256,
    byteOf (UnOp.apply (.ubfm 6 31) .W32 (BitVec.ofNat 64 n)) 0 =
      (UInt8.ofNat n >>> (6 : Nat).toUInt8) &&& 3 ∧
    byteOf (UnOp.apply (.ubfm 4 5) .W32 (BitVec.ofNat 64 n)) 0 =
      (UInt8.ofNat n >>> (4 : Nat).toUInt8) &&& 3 ∧
    byteOf (UnOp.apply (.ubfm 2 3) .W32 (BitVec.ofNat 64 n)) 0 =
      (UInt8.ofNat n >>> (2 : Nat).toUInt8) &&& 3 ∧
    byteOf (BinOp.apply .and .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 3)) 0 =
      (UInt8.ofNat n >>> (0 : Nat).toUInt8) &&& 3 := by
  decide +kernel

/-- **A digit**: byte `0` of the value `digitV t j` computes from the byte `b` its load reads. -/
theorem digitV_byte [Labels] (env : Env) {t : Nat} (ht : t < 4) (j : Nat) {b : UInt8}
    (hb : Sym.eval env (lByte j) = BitVec.ofNat 64 b.toNat) :
    byteOf (Sym.eval env (digitV t j)) 0 = (b >>> (6 - 2 * t).toUInt8) &&& 3 := by
  have h := digit_pure b.toNat b.toNat_lt
  rw [UInt8.ofNat_toNat] at h
  interval_cases t
  · show byteOf (UnOp.apply (.ubfm 6 31) .W32 (Sym.eval env (lByte j))) 0 = _
    rw [hb]; exact h.1
  · show byteOf (UnOp.apply (.ubfm 4 5) .W32 (Sym.eval env (lByte j))) 0 = _
    rw [hb]; exact h.2.1
  · show byteOf (UnOp.apply (.ubfm 2 3) .W32 (Sym.eval env (lByte j))) 0 = _
    rw [hb]; exact h.2.2.1
  · show byteOf (BinOp.apply .and .W32 (Sym.eval env (lByte j)) (BitVec.ofNat 64 3)) 0 = _
    rw [hb]; exact h.2.2.2

end

end NativeRustcArm.WotsLeaf
