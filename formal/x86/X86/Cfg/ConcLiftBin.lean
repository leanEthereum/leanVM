module

public import X86.Cfg.ConcLiftMainI
public import X86.Cfg.ConcLiftOxAlloc
public import X86.Cfg.ConcLiftTraps
public import X86.Cfg.TsoRed3Final
public import X86.Cfg.TsoKrakenRed2

/-!
# The lifting theorem for the binary's oracle, and its transfer to x86-TSO

* `concDispatch_binOracle`: for the binary's oracle (`binOracle`: the pool's functions, then the allocator's at the
  labels of the program's traps), `ConcDispatch` follows from `PoolCode2I` (with `pthread_create` and the allocator
  `idle`), the tasks' confined contracts, `TileDisjoint`, `InvNorm` and `ExtTraps` for the pool's functions. The
  allocator's `ExtTraps` (`extTraps_binAlloc`), `OracleExtendI` (`oracleExtendI_binOracle`) and `KeepsRunning`
  (`keepsRunning_binOracle`) are proved.
* `tsoDispatch`: a dispatch contract on the disciplined SC machine (`ConcDispatchD`, `DEventually3` from an entry
  ghost `G`) gives the x86-TSO machine's (`TEventually` of `TsoGoal3`) by `tsoReduction3`, for a program whose stores
  Kraken models (`ProgStoresOk`). `ConcLiftDMain.dispatchLiftD` proves `ConcDispatchD` from `PoolCode2D`.

**Vacuous for the ingested program.** The pool's obligations (`PoolCode2I`, `PoolCode2D`) hold for no `DispatchPre`
state of `X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2I_dead`, `poolCode2D_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking them are conditional on
what the current program cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker
loop) is ingested, which needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Conc

open Std

@[expose] public section

variable [Host]

/-- **`dispatch`'s contract on the machine with the binary's oracle**. It says nothing of `X86.Code.prog`: there
`PoolCode2I` holds only where no state meets `DispatchPre` (`poolCode2I_dead`). -/
theorem concDispatch_binOracle {P : PoolModel} {D : Nat} {F : TaskFamily} (hprog : Host.prog = X86.Code.prog)
    (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (pext : Int64 → Option PoolFn)
    (stack : Nat) (hXp : ExtTraps (poolOracleR stk img errno pext)) (hN : InvNorm P)
    (hT : TaskSpecs Oracle1.none F) (hTD : TileDisjoint F)
    (hC : PoolCode2I P (binOracle stk img errno pext stack binAllocExt) (binIdle pext) D F) :
    ConcDispatch P (binOracle stk img errno pext stack binAllocExt) D F :=
  dispatchLift2I P _ _ D F (hXp.join (extTraps_binAlloc hprog stack))
    (oracleExtendI_binOracle stk img errno pext stack binAllocExt) (keepsRunning_binOracle stk img errno pext stack _)
    hN hT hTD hC

/-- **`dispatch`'s contract on the disciplined SC machine**: from its entry and an entry ghost `G` allows, every
schedule of the machine whose steps keep the ownership discipline (`dstep3`) reaches `dispatch`'s return. -/
def ConcDispatchD (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) (G : CState → Thread → Ghost → Prop) :
    Prop :=
  ∀ σ i t g, DispatchPre P F D σ i t → G σ t g → DEventually3 O (fun x ↦ DispatchPost P F D σ i t x.1) (σ, g)

/-- **The transfer to x86-TSO**: on the TSO machine (store buffers) every schedule from `dispatch`'s entry reaches a
state coupled to an SC replay passing through `dispatch`'s return. -/
theorem tsoDispatch {P : PoolModel} {O : Oracle} {D : Nat} {F : TaskFamily} {G : CState → Thread → Ghost → Prop}
    (hok : ProgStoresOk) (hkr : KeepsRunning O) (h : ConcDispatchD P O D F G) {σ : CState} {i : Nat} {t : Thread}
    {g : Ghost} (hpre : DispatchPre P F D σ i t) (hg : G σ t g) :
    TEventually O (TsoGoal3 O (DispatchPost P F D σ i t)) σ.toT :=
  tsoReduction3 hkr krakenFrame krakenFrameConv krakenKeeps (krakenStores hok) _ σ g (h σ i t g hpre hg)

end

end X86.Conc
