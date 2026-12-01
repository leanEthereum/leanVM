module

public import X86.Pilot.NewCall0Steps2
import all X86.Pilot.NewCall0Walks
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the store

From a turn's store (1628), its words moved to output slot `i` (`wJ`), then the next head or the return (`jstep`), the
invariant by `NewCall0Steps2.inv_store`.
-/

namespace X86.Pilot.NewCall0Steps3

open X86.Sym X86.Cfg X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Walks X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1
open X86.Pilot.NewCall0Steps2 X86.Alloc X86.AllocModel

@[expose] public section

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `out[i]`'s address, as the binary computes it. -/
theorem oA_val (x y : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .shl .W64 (BinOp.apply .add .W64 y (BinOp.apply .mul .W64 y
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = x + BitVec.ofNat 64 (48 * y.toNat) := by
  have hs : shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits,
    Nat.shiftLeft_eq, hs, Nat.reducePow]
  omega

theorem inc_val (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

variable [AllocModel] [XHostV]

end

end X86.Pilot.NewCall0Steps3
