module

public import X86.Pilot.WitPModel
public import X86.Sym

/-!
# `Witness::prove`'s assertions: `committed.len() == 1 << stack_log` as the binary computes it

The binary checks `committed`'s length against `1 << (n_log - lzcnt(25 segments - 1))` (a 32-bit subtraction, a
64-bit shift by its low six bits): for every segment count `Shape::new` allows and every `n_log` with the stack's log
below 64, that is `2 ^ (n_log + slot_log)` (`shl_slot`, decided).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Pilot.WitPModel

@[expose] public section

/-- `25 s` as the binary computes it (`lea (x,x,4)` twice). -/
def A25 (s : Nat) : BitVec 64 :=
  BinOp.add.apply Width.W64
    (BinOp.add.apply Width.W64 (BitVec.ofNat 64 s) (BinOp.mul.apply Width.W64 (BitVec.ofNat 64 s) 4#64))
    (BinOp.mul.apply Width.W64
      (BinOp.add.apply Width.W64 (BitVec.ofNat 64 s) (BinOp.mul.apply Width.W64 (BitVec.ofNat 64 s) 4#64)) 4#64)

/-- **The length check's shift.** -/
theorem shl_slot : ∀ s ∈ [1, 2, 3, 4, 6, 8, 12, 24], ∀ n < 64, n + clog2 (25 * s) < 64 →
    BinOp.shl.apply Width.W64 1#64 (BinOp.sub.apply Width.W32 (UnOp.trunc.apply Width.W32 (BitVec.ofNat 64 n))
      (UnOp.lzcnt.apply Width.W64 (if (!CmpOp.ult.apply Width.W64 (A25 s) 1#64) = true then
        BinOp.sub.apply Width.W64 (A25 s) 1#64 else 0#64))) = BitVec.ofNat 64 (2 ^ (n + clog2 (25 * s))) := by
  decide +kernel

end

end X86.Pilot.WitPChal
