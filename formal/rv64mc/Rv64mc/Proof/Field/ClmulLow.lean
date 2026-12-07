/-
  Rv64mc.Proof.Field.ClmulLow

  The four class masks of the carry-less product (`Model.classMask`), `0x1111…` to `0x8888…`, as literals
  (`classMask_0` to `classMask_3`).
-/

import Rv64mc.Proof.Field.U128
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Field.ClmulLow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field

theorem classMask_0 : Model.classMask 0 = 0x1111111111111111#64 := by decide +kernel
theorem classMask_1 : Model.classMask 1 = 0x2222222222222222#64 := by decide +kernel
theorem classMask_2 : Model.classMask 2 = 0x4444444444444444#64 := by decide +kernel
theorem classMask_3 : Model.classMask 3 = 0x8888888888888888#64 := by decide +kernel

end Rv64mc.Proof.Field.ClmulLow
