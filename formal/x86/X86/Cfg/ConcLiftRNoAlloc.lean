module

public import X86.Cfg.ConcLiftRMain

/-!
# Families that do not allocate meet the allocating lift's task obligation

`TaskSpecsS.toSR`: a task whose run steps only through Kraken (`TaskSpecsS`) never reaches an allocator entry, which
is a trap (`ExtTraps`, `AllocInA`), so its run is one of `stepRA` with the registry standing still, whatever the
registry it starts with. `dispatchLiftR` thus covers the families `dispatchLiftD` covers.
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

variable [Host]

/-- **A task obligation with no allocation is one with its registry carried.** -/
theorem TaskSpecsS.toSR {O : Oracle} {stack : Nat} {ext : Int64 → Option AllocFn}
    {errno : BitVec 64 → BitVec 64 → Prop} {R0 : MachineData → Reg} {F : TaskFamily} (hX : ExtTraps O)
    (hAI : AllocInA O stack ext errno) (h : TaskSpecsS F) :
    TaskSpecsSR stack ext R0 F := by
  intro m0 hd s e hs he m hv
  have key : ∀ (L : Reg) (W Fr : BitVec 64 → Prop) (Q : MachineState → Prop) (st : MachineState),
      Eventually (stepS W) Q st → Eventually (stepRA stack ext W Fr) (fun y ↦ Q y.1) (st, L) := by
    intro L W Fr Q st hst
    induction hst with
    | done st hq => exact .done _ hq
    | step st mid hst' _ ih =>
      refine .step _ (fun y ↦ y.2 = L ∧ mid y.1) ?_ fun y hy ↦ ?_
      · unfold stepRA
        cases hx : ext st.pc with
        | some f =>
          exact absurd (hst'.2.2 fun h ↦ h) (hX st _ (hAI st.pc (by rw [hx]; rfl)).1)
        | none => exact ⟨hst'.1, xstep_imp hst'.2 fun s' h ↦ ⟨h.1, rfl, h.2⟩⟩
      · obtain ⟨y1, y2⟩ := y
        obtain ⟨hL, hy⟩ := hy
        cases hL
        exact ih y1 hy
  exact key _ _ _ _ _ (h m0 hd s e hs he m hv)

end

end X86.Conc
