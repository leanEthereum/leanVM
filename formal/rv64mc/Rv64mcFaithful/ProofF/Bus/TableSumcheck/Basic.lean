/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic

  **`table_sumcheck`: the frame between its parts** (wave B2, `campaign/faithful/maps/table_sumcheck.md`). The frame
  is `0x240` bytes (`sp = top - 0x240`), the thirteen saves in its last 104, as `Bytecode::evaluate`'s, whose `At`,
  `Fr` and `Rd` this module reuses. The weights' loop keeps the masks of its inlined products in the frame.

  ## Main definitions

  * `Masks`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Basic
import Rv64mc.GenF.Tmpl.Verifier.Bus.TableSumcheck

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared

/-- **The masks of the weights' inlined products**, in the frame (`sp = top - 0x240`): the class masks at `0x190`,
`0x178`, `0x180`, `0x158`, the reversal masks at `0x188`, `0x0c0`, `0x170`, `0x150`, `0x168`. -/
def Masks (top : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551440#64) = 0x1111111111111111#64 ∧
  M.getMem (top + 18446744073709551416#64) = 0x2222222222222222#64 ∧
  M.getMem (top + 18446744073709551424#64) = 0x4444444444444444#64 ∧
  M.getMem (top + 18446744073709551384#64) = 0x8888888888888888#64 ∧
  M.getMem (top + 18446744073709551432#64) = 0xff000000#64 ∧
  M.getMem (top + 18446744073709551232#64) = 0xff00#64 ∧
  M.getMem (top + 18446744073709551408#64) = 0x0f0f0f0f0f0f0f0f#64 ∧
  M.getMem (top + 18446744073709551376#64) = 0x3333333333333333#64 ∧
  M.getMem (top + 18446744073709551400#64) = 0x5555555555555555#64

end Rv64mc.ProofF.Bus.TableSumcheck
