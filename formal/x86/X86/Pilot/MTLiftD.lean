module

public import X86.Pilot.MTLiftI
public import X86.Cfg.ConcLiftDMain

/-!
# `PoolContractMT`'s family vocabulary on the disciplined machine and x86-TSO

`ConcLiftDMain.dispatchLiftD` for a family of `DispatchKit` (`toConc F m`): its `TileDisjoint` from `Pre`
(`tileDisjoint_of_pre`), the tasks' contracts with their stores named (`TaskSpecsS`) and the pool's code on the
two-phase machine with the ghost (`PoolCode2D`) assumed.

**Vacuous for the ingested program.** The pool's obligation `PoolCode2D` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2D_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Pilot.MTLiftD

open X86 X86.Sym X86.Pilot.DispatchKit X86.EndMT

@[expose] public section

variable [XHost]

/-- **`dispatch` on the disciplined SC machine from `DispatchKit.Pre`**. -/
theorem concDispatchD_of_pre {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle} {D D' : Nat} {F : Family}
    {m : MachineData} {G : X86.Conc.CState → X86.Conc.Thread → X86.Conc.Ghost → Prop}
    (hok : X86.Conc.ProgStoresOk) (hX : X86.Conc.ExtTraps O) (hKR : X86.Conc.KeepsRunning O)
    (hN : X86.Conc.InvNorm P) (hT : X86.Conc.TaskSpecsS (toConc F m))
    (hC : X86.Conc.PoolCode2D P O D' (toConc F m) G) (hm : Pre D F m) :
    X86.Conc.ConcDispatchD P O D' (toConc F m) G :=
  X86.Conc.dispatchLiftD P O D' _ G hok hX hKR hN hT (tileDisjoint_of_pre hm) hC

/-- **`dispatch` on x86-TSO from `DispatchKit.Pre`**. -/
theorem tsoDispatch_of_pre {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle} {D D' : Nat} {F : Family}
    {m : MachineData} {G : X86.Conc.CState → X86.Conc.Thread → X86.Conc.Ghost → Prop}
    (hok : X86.Conc.ProgStoresOk) (hX : X86.Conc.ExtTraps O) (hKR : X86.Conc.KeepsRunning O)
    (hN : X86.Conc.InvNorm P) (hT : X86.Conc.TaskSpecsS (toConc F m))
    (hC : X86.Conc.PoolCode2D P O D' (toConc F m) G) (hm : Pre D F m) {σ : X86.Conc.CState} {i : Nat}
    {t : X86.Conc.Thread} {g : X86.Conc.Ghost} (hpre : X86.Conc.DispatchPre P (toConc F m) D' σ i t)
    (hg : G σ t g) :
    X86.Conc.TEventually O (X86.Conc.TsoGoal3 O (X86.Conc.DispatchPost P (toConc F m) D' σ i t)) σ.toT :=
  X86.Conc.tsoDispatch hok hKR (concDispatchD_of_pre hok hX hKR hN hT hC hm) hpre hg

end

end X86.Pilot.MTLiftD
