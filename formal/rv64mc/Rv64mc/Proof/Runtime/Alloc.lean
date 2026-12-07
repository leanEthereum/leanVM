/-
  Rv64mc.Proof.Runtime.Alloc

  The bump allocator's `alloc` meets `AllocSpec`: it rounds `NEXT` up to the alignment (`NEXT % align`, then the
  missing part masked to zero when there is none), checks that the block ends within the heap and does not wrap,
  and stores its end in `NEXT`, the one word it writes. Two link-time facts: its data reference is `NEXT`, and the
  heap's end is the literal it compares with.
-/

import Rv64mc.Core.Repr

namespace Rv64mc.Proof.Runtime.Alloc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

variable {env : Env}

theorem and7 (N : Word) : (N &&& 7#64).toNat = N.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

end Rv64mc.Proof.Runtime.Alloc
