/-
  Rv64mc.Proof.Whir.Arith

  The arithmetic of the WHIR family's loops over `E` slices: a length below `2^64` is zero as a word exactly when it
  is zero (`len_zero`).
-/

import Rv64mc.Core.Repr

namespace Rv64mc.Proof.Whir

open RiscvZkvm.Rv64

theorem len_zero {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a = 0#64 ↔ a = 0 := by
  rw [← BitVec.toNat_inj]; simp; omega

end Rv64mc.Proof.Whir
