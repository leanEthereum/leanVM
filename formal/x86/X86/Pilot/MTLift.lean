module

public import X86.Pilot.MTBridge
public import X86.Cfg.ConcLiftMain

/-!
# `PoolContractMT`'s hypotheses give `ConcDispatch` through the proved lifting theorem

The lifting theorem `X86.Conc.dispatchLift2` (proved) for a `DispatchKit` family: for a family that does not
allocate, `Pre` and `TasksW` at the dispatch entry, the pool's code on the two-phase machine (`PoolCode2`) and three
facts about the pool's oracle and model give `dispatch`'s contract on the machine that runs the tasks' code
(`ConcDispatch`).

**Vacuous for the ingested program.** The pool's obligation `PoolCode2` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Pilot.MTLift

open X86 X86.Sym X86.Pilot.DispatchKit X86.EndMT

@[expose] public section

variable [XHost]

/-- **`ConcDispatch` from the contract's hypotheses**, the lifting theorem proved. -/
theorem concDispatch_of_tasksW2 {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle} {D D' : Nat} {F : Family}
    {m : MachineData} (hX : X86.Conc.ExtTraps O) (hO : X86.Conc.OracleExtend O) (hKR : X86.Conc.KeepsRunning O)
    (hN : X86.Conc.InvNorm P) (hC : X86.Conc.PoolCode2 P O D' (toConc F m)) (hm : Pre D F m) (hw : TasksW F m) :
    X86.Conc.ConcDispatch P O D' (toConc F m) :=
  X86.Conc.dispatchLift2 P O D' _ hX hO hKR hN (MTBridge.taskSpecs_of_tasksW hw) (tileDisjoint_of_pre hm) hC

end

end X86.Pilot.MTLift
