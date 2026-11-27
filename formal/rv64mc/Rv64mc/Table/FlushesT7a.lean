/-
  Rv64mc.Table.FlushesT7a

  The `Flushes` builders' second contracts at the image (`liftProg Gen.fns`), each stating where its result lies
  (`PairFootT.Grows`, what `tables` needs to copy every `Flushes` into its `Vec<Table>`'s buffer): `Flushes::pair`
  (`PairFootT`, from `FlushesT6e.pairForm`), `Flushes::state_derived` (`StateDerivedFootT`),
  `Flushes::state_step` (`StateStepFootT`). Left as hypotheses,
  environment facts: `alloc`'s two (`RuntimeT.alloc`) and, from `state_derived` on, `clmul_low`'s constant
  (`FieldT.ClmulTable`, through `col`).

  ## Main results

  * `pairFoot`, `stateDerivedFoot`, `stateStepFoot`
-/

import Rv64mc.Table.FlushesT6g
import Rv64mc.Proof.Layout.PairFootT
import Rv64mc.Proof.Layout.StateDerivedFootT
import Rv64mc.Proof.Layout.StateStepFootT

namespace Rv64mc.Table.FlushesT7a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Flushes::pair` at the image** (function 200), growing a `Flushes` of `Form`s by its two pushed vectors. -/
theorem pairFoot :
    PairFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairFootT.SpecF.of_pairFormT (FlushesT6e.pairForm env hnext hend)

/-- **`Flushes::state_derived` at the image** (function 194), with where its result lies. -/
theorem stateDerivedFoot (hd : FieldT.ClmulTable env) :
    StateDerivedFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived :=
  StateDerivedFootT.totalF env _ _ _ Verifier.Layout.Flushes.StateDerived.tmpl_eq
    Verifier.Layout.Flushes.StateDerived.wf (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (FormT6e.constantAl env hnext hend) (FormT6e.colAl env hnext hend hd) (pairFoot env hnext hend)
    (RuntimeT.panicNounwindFmt env)

/-- **`Flushes::state_step` at the image** (function 205), with where its result lies. -/
theorem stateStepFoot (hd : FieldT.ClmulTable env) :
    StateStepFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep :=
  StateStepFootT.totalF env _ _ _ Verifier.Layout.Flushes.StateStep.tmpl_eq Verifier.Layout.Flushes.StateStep.wf
    (by decide) (by decide) (FormT6e.colAl env hnext hend hd) (stateDerivedFoot env hnext hend hd)

end Rv64mc.Table.FlushesT7a

/-- info: 'Rv64mc.Table.FlushesT7a.pairFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.pairFoot

/-- info: 'Rv64mc.Table.FlushesT7a.stateDerivedFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.stateDerivedFoot

/-- info: 'Rv64mc.Table.FlushesT7a.stateStepFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.stateStepFoot
