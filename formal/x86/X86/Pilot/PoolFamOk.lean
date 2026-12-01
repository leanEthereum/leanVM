module

public import X86.Pilot.DispatchAllocConc
public import X86.Cfg.PoolRelCtx

/-!
# `DispatchKit`'s task families keep the callee-saved registers and DF

`toConc` and `toConcA` take `post` from `TaskOut` and `TaskOutA`, which carry `Saved`: `FamOk`, the pool's refinement's
hypothesis on the family (`PoolRelCtx.CtxOk.fam`).
-/

namespace X86.Pilot.PoolFamOk

open X86 X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc

@[expose] public section

theorem famOk_toConc (F : Family) (m : MachineData) : X86.Conc.Rel.FamOk (toConc F m) :=
  fun _ _ _ _ h ↦ ⟨h.2.2.1, h.2.2.2.2⟩

theorem famOk_toConcA [AllocModel] (F : Family) (m : MachineData) : X86.Conc.Rel.FamOk (toConcA F m) :=
  fun _ _ _ _ h ↦ ⟨h.2.2.2.1, h.2.2.2.2.2⟩

end

end X86.Pilot.PoolFamOk
