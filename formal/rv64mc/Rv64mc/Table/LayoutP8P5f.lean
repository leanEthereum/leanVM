/-
  Rv64mc.Table.LayoutP8P5f

  Functional contracts at the image (wave 8, track P5, batch 6): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `stateDerivedF`, `stateDerivedW`: `Flushes::state_derived` returns `Model.FlushesRust.stateDerived` (given
    `clmul_low`'s constant)
  * `stateStepF`, `stateStepW`: `Flushes::state_step` returns `Model.FlushesRust.stateStep` (given `clmul_low`'s
    constant)
-/

import Rv64mc.Table.FlushesT6e
import Rv64mc.Table.LayoutP8P5b
import Rv64mc.Proof.Layout.StateStepF

namespace Rv64mc.Table.LayoutP8P5f

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `Flushes::state_derived` (function 194) returns `Model.FlushesRust.stateDerived`, total, given `clmul_low`'s
    constant. -/
theorem stateDerivedF (hd : FieldT.ClmulTable env) :
    StateDerivedF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived :=
  StateDerivedF.totalF env _ _ _ Verifier.Layout.Flushes.StateDerived.tmpl_eq Verifier.Layout.Flushes.StateDerived.wf
    (by decide) (by decide) (by decide) (Table.RuntimeT.alloc env hnext hend) (Table.FormT6e.constantAl env hnext hend)
    (Table.FormT6e.colAl env hnext hend hd) (Table.FlushesT6e.pairForm env hnext hend)
    (Table.LayoutP8P5b.pairF env hnext hend) (Table.RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract.** -/
theorem stateDerivedW (hd : FieldT.ClmulTable env) :
    StateDerivedF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived :=
  StateDerivedF.ofF (stateDerivedF env hnext hend hd)

/-- `Flushes::state_step` (function 205) returns `Model.FlushesRust.stateStep`, total, given `clmul_low`'s
    constant. -/
theorem stateStepF (hd : FieldT.ClmulTable env) :
    StateStepF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep :=
  StateStepF.totalF env _ _ _ Verifier.Layout.Flushes.StateStep.tmpl_eq Verifier.Layout.Flushes.StateStep.wf
    (by decide) (by decide) (Table.FormT6e.colAl env hnext hend hd) (stateDerivedF env hnext hend hd)

/-- **Its windowed partial contract.** -/
theorem stateStepW (hd : FieldT.ClmulTable env) :
    StateStepF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep :=
  StateStepF.ofF (stateStepF env hnext hend hd)

end Rv64mc.Table.LayoutP8P5f

/-- info: 'Rv64mc.Table.LayoutP8P5f.stateDerivedF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5f.stateDerivedF

/-- info: 'Rv64mc.Table.LayoutP8P5f.stateDerivedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5f.stateDerivedW

/-- info: 'Rv64mc.Table.LayoutP8P5f.stateStepF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5f.stateStepF

/-- info: 'Rv64mc.Table.LayoutP8P5f.stateStepW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5f.stateStepW
