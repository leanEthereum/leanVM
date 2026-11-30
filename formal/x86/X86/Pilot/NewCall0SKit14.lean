module

public import X86.Pilot.NewCall0SBytes

/-!
# `__aggregate_with`'s witness task (`New_call`): bytes of shifted and byte-swapped stores

`be64_bswap_shl`: a 64-bit `bswap` shifted left by a byte is `be64` of the register over 256 (the bottom key's tree
from the index). `be32_shl24`: a byte shifted to the top of 32 bits is `be32` of it (the bottom key's leaf).
-/

namespace X86.Pilot.NewCall0SKit14

open X86 X86.Sym X86.Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SBytes

@[expose] public section

theorem sc8 : shiftCount .W64 (BitVec.ofNat 64 8) = 8 := by decide

/-- Byte `t` of a 64-bit `bswap` shifted left by a byte is byte `8 - t` of the register. -/
theorem bswap_shl_byte (x : BitVec 64) {t : Nat} (ht : t < 8) :
    byteOf (BinOp.apply .shl .W64 (UnOp.apply .bswap .W64 x) (BitVec.ofNat 64 8)) t = byteOf x (8 - t) := by
  rw [byteOf_eq, byteOf_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BinOp.apply, sc8]
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [UnOp.apply, bswapW, bswap64, ext, low, Width.bits, BitVec.take, BitVec.drop,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft] <;> simp

theorem u8 {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.mp
  simp
  omega

/-- **A `bswap` shifted left by a byte**: `be64` of the register over 256. -/
theorem be64_bswap_shl (x : BitVec 64) :
    lo8 (BinOp.apply .shl .W64 (UnOp.apply .bswap .W64 x) (BitVec.ofNat 64 8)) = be64 (x.toNat / 256) := by
  unfold lo8
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map]
  simp only [bswap_shl_byte x (show 0 < 8 by decide),
    bswap_shl_byte x (show 1 < 8 by decide), bswap_shl_byte x (show 2 < 8 by decide),
    bswap_shl_byte x (show 3 < 8 by decide), bswap_shl_byte x (show 4 < 8 by decide),
    bswap_shl_byte x (show 5 < 8 by decide), bswap_shl_byte x (show 6 < 8 by decide),
    bswap_shl_byte x (show 7 < 8 by decide)]
  have hx := x.isLt
  simp only [be64, be32, byteOf, List.cons_append, List.nil_append]
  rw [u8 (a := x.toNat / 2 ^ (8 * (8 - 0))) (b := x.toNat / 256 / 2 ^ 32 / 2 ^ 24)
      (by simp only [Nat.div_div_eq_div_mul] <;> omega),
    u8 (a := x.toNat / 2 ^ (8 * (8 - 1))) (b := x.toNat / 256 / 2 ^ 32 / 2 ^ 16)
      (by simp only [Nat.div_div_eq_div_mul] <;> omega),
    u8 (a := x.toNat / 2 ^ (8 * (8 - 2))) (b := x.toNat / 256 / 2 ^ 32 / 2 ^ 8)
      (by simp only [Nat.div_div_eq_div_mul] <;> omega),
    u8 (a := x.toNat / 2 ^ (8 * (8 - 3))) (b := x.toNat / 256 / 2 ^ 32)
      (by simp only [Nat.div_div_eq_div_mul] <;> omega),
    u8 (a := x.toNat / 2 ^ (8 * (8 - 4))) (b := x.toNat / 256 / 2 ^ 24)
      (by simp only [Nat.div_div_eq_div_mul] <;> omega),
    u8 (a := x.toNat / 2 ^ (8 * (8 - 5))) (b := x.toNat / 256 / 2 ^ 16)
      (by simp only [Nat.div_div_eq_div_mul] <;> omega),
    u8 (a := x.toNat / 2 ^ (8 * (8 - 6))) (b := x.toNat / 256 / 2 ^ 8)
      (by simp only [Nat.div_div_eq_div_mul] <;> omega),
    u8 (a := x.toNat / 2 ^ (8 * (8 - 7))) (b := x.toNat / 256) (by omega)]

/-- **A byte shifted to the top of 32 bits**: `be32` of it. -/
theorem be32_shl24 {e : Nat} (he : e < 256) :
    (List.range 4).map (byteOf (BinOp.apply .shl .W32 (BitVec.ofNat 64 e) (BitVec.ofNat 64 24))) = be32 e := by
  have hv : BinOp.apply .shl .W32 (BitVec.ofNat 64 e) (BitVec.ofNat 64 24) = BitVec.ofNat 64 (e * 2 ^ 24) := by
    apply BitVec.eq_of_toNat_eq
    have h24 : shiftCount .W32 (BitVec.ofNat 64 24) = 24 := by decide
    simp only [BinOp.apply, h24, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [hv, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, be32, byteOf, BitVec.toNat_ofNat]
  rw [u8 (a := e * 2 ^ 24 % 2 ^ 64 / 2 ^ (8 * 0)) (b := e / 2 ^ 24) (by omega),
    u8 (a := e * 2 ^ 24 % 2 ^ 64 / 2 ^ (8 * 1)) (b := e / 2 ^ 16) (by omega),
    u8 (a := e * 2 ^ 24 % 2 ^ 64 / 2 ^ (8 * 2)) (b := e / 2 ^ 8) (by omega),
    u8 (a := e * 2 ^ 24 % 2 ^ 64 / 2 ^ (8 * 3)) (b := e) (by omega)]

end

end X86.Pilot.NewCall0SKit14
