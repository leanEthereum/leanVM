module

public import X86.Pilot.EqSumsKeep
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the sums' block

`s102Ok`: walk `w102` (the size check passes: its trap refuted) to `malloc(16 cols)`, then `A122`, or with no
column to 134 (`Z134`). `s122Ok`: walk `w122`, the null trap refuted, the sums' capacity stored, to 134.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

theorem shl4N (a : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

theorem shr60N {a : Nat} (h : a < 2 ^ 60) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 60) = BitVec.ofNat 64 0 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 a >>> 60).toNat = (BitVec.ofNat 64 0).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  exact Nat.div_eq_of_lt h

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
