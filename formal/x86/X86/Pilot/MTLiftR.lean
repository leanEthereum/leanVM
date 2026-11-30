module

public import X86.Pilot.MTLiftS
public import X86.Cfg.ConcLiftRNoAlloc

/-!
# `Folded::transpose`'s dispatch through the allocating lift

`ConcLiftRMain.tsoDispatchR` (the lift for families that allocate, the registry carried) applied to
`Folded::transpose`'s family: its task obligation from `MTLiftS.Transpose.taskSpecsS_transpose` by
`TaskSpecsS.toSR`; the goal is `dispatch`'s return or Abort (an allocation request failed). What remains is the pool's
obligation `PoolCode2R` and the entry facts `EntryR`.

**Vacuous for the ingested program.** The pool's obligation `PoolCode2R` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2R_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Pilot.MTLiftR

open X86 X86.Pilot.DispatchKit X86.Pilot.TransposeDispatch

@[expose] public section

variable [XHost]

/-- **`Folded::transpose`'s dispatch on x86-TSO through the allocating lift.** It says nothing of `X86.Code.prog`: there
`PoolCode2R` holds only where no state meets `DispatchPre` with an entry ghost (`poolCode2R_dead`). -/
theorem tsoDispatchR_transpose (h : Host.prog = X86.Code.prog) {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle}
    {D D' stack : Nat} {ext : Int64 → Option X86.Conc.AllocFn} {R0 : MachineData → X86.Conc.Reg} {m : MachineData}
    {G : X86.Conc.CState → X86.Conc.Thread → X86.Conc.Ghost → Prop}
    (hok : X86.Conc.ProgStoresOk) (hX : X86.Conc.ExtTraps O) (hKR : X86.Conc.KeepsRunning O)
    (hN : X86.Conc.InvNorm P) (hAI : X86.Conc.AllocInA O stack ext)
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_32.offset) (hA : At m)
    (hE : X86.Conc.EntryR (toConc famB m) R0 G) (hC : X86.Conc.PoolCode2R P O D' (toConc famB m) G)
    (hm : Pre D famB m) {σ : X86.Conc.CState} {i : Nat} {t : X86.Conc.Thread} {g : X86.Conc.Ghost}
    (hpre : X86.Conc.DispatchPre P (toConc famB m) D' σ i t) (hg : G σ t g) :
    X86.Conc.TEventually O (X86.Conc.TsoGoal3 O (fun σ' ↦ X86.Conc.DispatchPostA P (toConc famB m) D' σ i t σ' ∨
      X86.Conc.Aborted σ')) σ.toT :=
  X86.Conc.tsoDispatchR hok hX hKR hN hAI
    ((MTLiftS.Transpose.taskSpecsS_transpose h hc hA).toSR hX hAI) (tileDisjoint_of_pre hm) hE hC hpre hg

end

end X86.Pilot.MTLiftR
