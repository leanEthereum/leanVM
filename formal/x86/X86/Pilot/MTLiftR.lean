module

public import X86.Pilot.MTLiftS
public import X86.Cfg.ConcLiftRNoAlloc

/-!
# `Folded::transpose`'s dispatch through the allocating lift

`ConcLiftRMain.tsoDispatchR` (the lift for families that allocate, the registry carried) applied to
`Folded::transpose`'s family: its task obligation from `MTLiftS.Transpose.taskSpecsS_transpose` by
`TaskSpecsS.toSR`; the goal is `dispatch`'s return or Abort (an allocation request failed). What remains is the pool's
obligation `PoolCode2R` and the entry facts `EntryR`.

**Open.** The pool's obligation for the ingested pool code (`dispatch`, its drain, the worker loop) is not proved
yet (`pool-ingest-notes.md`'s plan).
-/

namespace X86.Pilot.MTLiftR

open X86 X86.Pilot.DispatchKit X86.Pilot.TransposeDispatch

@[expose] public section

variable [XHostV]

/-- **`Folded::transpose`'s dispatch on x86-TSO through the allocating lift.** -/
theorem tsoDispatchR_transpose (h : Host.prog = X86.Code.prog) {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle}
    {D D' stack : Nat} {ext : Int64 → Option X86.Conc.AllocFn} {errno : BitVec 64 → BitVec 64 → Prop}
    {R0 : MachineData → X86.Conc.Reg} {m : MachineData}
    {G : X86.Conc.CState → X86.Conc.Thread → X86.Conc.Ghost → Prop}
    (hok : X86.Conc.ProgStoresOk) (hX : X86.Conc.ExtTraps O) (hKR : X86.Conc.KeepsRunning O)
    (hN : X86.Conc.InvNorm P) (hAI : X86.Conc.AllocInA O stack ext errno)
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_fc11af1c.offset) (hA : At m)
    (hE : X86.Conc.EntryR (toConc famB m) R0 G) {Q : X86.Conc.CState → X86.Conc.Ghost → Prop}
    (hC : X86.Conc.PoolCode2R P O errno D' (toConc famB m) G Q)
    (hm : Pre D famB m) {σ : X86.Conc.CState} {i : Nat} {t : X86.Conc.Thread} {g : X86.Conc.Ghost}
    (hpre : X86.Conc.DispatchPre P (toConc famB m) D' σ i t) (hg : G σ t g) :
    X86.Conc.TEventually O (X86.Conc.TsoGoal3 O (fun σ' ↦ X86.Conc.DispatchPostA P (toConc famB m) D' σ i t σ' ∨
      X86.Conc.Aborted σ')) σ.toT :=
  X86.Conc.tsoDispatchR hok hX hKR hN hAI
    ((MTLiftS.Transpose.taskSpecsS_transpose h hc hA).toSR hX hAI) (tileDisjoint_of_pre hm) hE hC hpre hg

end

end X86.Pilot.MTLiftR
