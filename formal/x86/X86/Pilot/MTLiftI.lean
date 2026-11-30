module

public import X86.Pilot.MTLift
public import X86.Cfg.ConcLiftBin

/-!
# `PoolContractMT`'s hypotheses give `ConcDispatch` over `OracleExtendI` and `PoolCode2I`

`MTLift.concDispatch_of_tasksW2` with the lifting theorem over the restated oracle hypothesis (`dispatchLift2I`), and
for the binary's oracle (`binOracle`), whose allocator facts are proved.

**Open.** The pool's obligation for the ingested pool code (`dispatch`, its drain, the worker loop) is not proved
yet (`pool-ingest-notes.md`'s plan).
-/

namespace X86.Pilot.MTLiftI

open X86 X86.Sym X86.Pilot.DispatchKit X86.EndMT

@[expose] public section

variable [XHost]

/-- **`ConcDispatch` from the contract's hypotheses**, over `OracleExtendI` and `PoolCode2I`. -/
theorem concDispatch_of_tasksW2I {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle} {idle : Int64 → Prop} {D D' : Nat}
    {F : Family} {m : MachineData} (hX : X86.Conc.ExtTraps O) (hO : X86.Conc.OracleExtendI O idle)
    (hKR : X86.Conc.KeepsRunning O) (hN : X86.Conc.InvNorm P) (hC : X86.Conc.PoolCode2I P O idle D' (toConc F m))
    (hm : Pre D F m) (hw : TasksW F m) : X86.Conc.ConcDispatch P O D' (toConc F m) :=
  X86.Conc.dispatchLift2I P O idle D' _ hX hO hKR hN (MTBridge.taskSpecs_of_tasksW hw) (tileDisjoint_of_pre hm) hC

/-- **The same for the binary's oracle**: the pool's traps and its code on the two-phase machine remain assumed. -/
theorem concDispatch_bin {P : X86.Conc.PoolModel} {D D' : Nat} {F : Family} {m : MachineData}
    (hprog : Host.prog = X86.Code.prog) (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop)
    (pext : Int64 → Option X86.Conc.PoolFn) (stack : Nat)
    (hXp : X86.Conc.ExtTraps (X86.Conc.poolOracleR stk img errno pext))
    (hN : X86.Conc.InvNorm P)
    (hC : X86.Conc.PoolCode2I P (X86.Conc.binOracle stk img errno pext stack X86.Conc.binAllocExt)
      (X86.Conc.binIdle pext) D' (toConc F m))
    (hm : Pre D F m) (hw : TasksW F m) :
    X86.Conc.ConcDispatch P (X86.Conc.binOracle stk img errno pext stack X86.Conc.binAllocExt) D' (toConc F m) :=
  X86.Conc.concDispatch_binOracle hprog stk img errno pext stack hXp hN (MTBridge.taskSpecs_of_tasksW hw)
    (tileDisjoint_of_pre hm) hC

end

end X86.Pilot.MTLiftI
