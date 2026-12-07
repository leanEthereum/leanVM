/-
  Rv64mc.Proof.Runtime.CloneT

  For the proofs of `<Vec<T> as Clone>::clone` for `T` of 8 bytes (`usize`) and 16 bytes (`E`): an offset below a
  word as a number (`toNat_add_neg`).

  ## Main results

  * `toNat_add_neg`
-/

import Rv64mc.Proof.Runtime.FinishGrow
import Rv64mc.Tactic.SymT
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.CopyT

namespace Rv64mc.Proof.Runtime.CloneT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- `t + c` as a number, for `c` the word of `-k` and `k ≤ t`. -/
theorem toNat_add_neg {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; omega

end Rv64mc.Proof.Runtime.CloneT
