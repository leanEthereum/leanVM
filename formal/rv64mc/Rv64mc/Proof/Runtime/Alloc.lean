/-
  Rv64mc.Proof.Runtime.Alloc

  The bump allocator's alignment test: `NEXT & 7` is `NEXT % 8` (`and7`).
-/

import Rv64mc.Core.Repr

namespace Rv64mc.Proof.Runtime.Alloc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

theorem and7 (N : Word) : (N &&& 7#64).toNat = N.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

end Rv64mc.Proof.Runtime.Alloc
