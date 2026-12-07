/-
  Rv64mc.Proof.Whir.Arith

  The arithmetic of the WHIR family's loops over `E` slices, as `rv_sym` states their pointers: element `j` at
  `q + 16 j`, its second limb at `q + 16 j + 8`, the end at `q + len <<< 4`. Each fact is stated with only what it
  needs, so that no program state is carried into `omega`.
-/

import Rv64mc.Core.Repr

namespace Rv64mc.Proof.Whir

open RiscvZkvm.Rv64

theorem len_zero {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a = 0#64 ↔ a = 0 := by
  rw [← BitVec.toNat_inj]; simp; omega

end Rv64mc.Proof.Whir
