/-
  Rv64mc.Table.WhirP8P3q3

  `verify_stacked_opening`'s closure `evaluate_basis` (function 88) two-sided at the image
  (`Proof/Whir/EvaluateBasisC`): where every claim's weight fits the point, the mirror answers and the closure returns
  its answer; over the same callees as `Table/WhirP8P3g.evaluateBasisF` and, with no abort, `Table/BoolB2a4`'s
  `evaluateBasisW`. Left as hypotheses: the `clmul_low` table (`hd`) and the environment facts `hnext`, `hend`.

  ## Main results

  * `evaluateBasisFC`, `evaluateBasisWC`, `evaluateBasisBC`
-/

import Rv64mc.Table.WhirP8P3g
import Rv64mc.Table.BoolB2a4
import Rv64mc.Proof.Whir.EvaluateBasisC

namespace Rv64mc.Table.WhirP8P3q3

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Whir

variable (env : Env) (hd : FieldT.ClmulTable env)
  (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hd hnext hend

/-- **`evaluate_basis` two-sided** (function 88): the mirror answers and the result is its answer. -/
theorem evaluateBasisFC :
    EvaluateBasisC.FnC env (liftProg fns) Idx.Verifier.VerifyStackedOpening.Closure1
      Needs.Verifier.VerifyStackedOpening.Closure1 :=
  EvaluateBasisC.fnC (WhirP8P3g.evaluateBasisF env hd hnext hend)

/-- **Its windowed partial contract.** -/
theorem evaluateBasisWC :
    EvaluateBasisC.specWC env (liftProg fns) Idx.Verifier.VerifyStackedOpening.Closure1
      Needs.Verifier.VerifyStackedOpening.Closure1 :=
  EvaluateBasisC.ofC (evaluateBasisFC env hd hnext hend)

/-- **With no abort**: the closure returns, within its budget, the mirror's answer, which exists. -/
theorem evaluateBasisBC :
    EvaluateBasisC.FnBC env (liftProg fns) Idx.Verifier.VerifyStackedOpening.Closure1
      Needs.Verifier.VerifyStackedOpening.Closure1 :=
  EvaluateBasisC.fnBC (BoolB2a4.evaluateBasisW env hnext hd) (evaluateBasisFC env hd hnext hend)

end Rv64mc.Table.WhirP8P3q3

/-- info: 'Rv64mc.Table.WhirP8P3q3.evaluateBasisFC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3q3.evaluateBasisFC

/-- info: 'Rv64mc.Table.WhirP8P3q3.evaluateBasisWC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3q3.evaluateBasisWC

/-- info: 'Rv64mc.Table.WhirP8P3q3.evaluateBasisBC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WhirP8P3q3.evaluateBasisBC
