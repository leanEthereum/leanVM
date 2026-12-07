/-
  Rv64mc.Proof.Layout.ColumnKappasVals

  A doubleword whose eight bytes are zero is zero, at an aligned address (`getMem_zero`), for `column_kappas`'s
  proof.

  ## Main results

  * `getMem_zero`
-/

import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.ColumnKappasVals

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-! ## Words -/

/-- **A doubleword whose eight bytes are zero is zero**, at an aligned address. -/
theorem getMem_zero {m : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (h : ∀ k, k < 8 → m.getByte (a + BitVec.ofNat 64 k) = 0#8) : m.getMem a = 0#64 :=
  eq_of_forall_extractByte fun k hk => by
    rw [← getByte_aligned ha hk, h k hk]
    interval_cases k <;> rfl

end Rv64mc.Proof.Layout.ColumnKappasVals
