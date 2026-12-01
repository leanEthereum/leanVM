module

public import X86.Pilot.NC35Steps3
import all X86.Pilot.NC35Walks
public meta import X86.Code.F.New_call_77bcc9ac
public meta import X86.Sym

/-!
# `Terms::project`'s pool task (`New_call_35`): the store

From a task's end (852), its vector moved to output slot `task` (`wS`), then the next task's head or the exit
(`sstep`), the invariant by `NC35Steps3.inv_store`.
-/

namespace X86.Pilot.NC35Steps4

open X86.Sym X86.Cfg X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Walks X86.Pilot.NC35Model X86.Pilot.NC35Steps1
open X86.Pilot.NC35Steps2 X86.Pilot.NC35Steps3 X86.Alloc X86.AllocModel

@[expose] public section

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `out[task]`'s address, as the binary computes it. -/
theorem oA_val (x i : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .add .W64 i (BinOp.apply .mul .W64 i
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = x + BitVec.ofNat 64 (24 * i.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

theorem inc_val (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC35Steps4
