module

public import X86.Pilot.DispatchKit
public import X86.Cfg.PoolCtxOk

/-!
# The footprint at a dispatch's entry from `DispatchKit.Pre`

`entryCtx_of_pre`: `EntryCtx` for `toConc F m` from `dispatch`'s single-thread precondition `Pre D F m` (the window
apart from the footprint, the outputs within the whole range's and apart from the inputs), given the footprint is
data memory (a family fact: its buffers are live blocks or the caller's frame) and, when there is no range, the
outputs of `0..0` miss the inputs.
-/

namespace X86.Pilot.PoolEntryCtx

open X86 X86.Pilot.DispatchKit

@[expose] public section

variable [XHostV]

/-- **`EntryCtx` from `Pre`.** -/
theorem entryCtx_of_pre {D : Nat} {F : Family} {m : MachineData} (h : Pre D F m)
    (hmap : ∀ p, F.ro m p ∨ F.out m 0 (nOf m) p → (m.dmem.get? p).isSome)
    (hro0 : nOf m = 0 → ∀ p, F.out m 0 0 p → ¬ F.ro m p) :
    X86.Conc.Rel.EntryCtx (toConc F m) (D + F.S) m where
  outMapped := fun p ho ↦ hmap p (.inr ho)
  roMapped := fun p hr ↦ hmap p (.inl hr)
  winApart := h.apart
  outRo := fun p ho ↦ by
    by_cases hn : nOf m = 0
    · have ho' : F.out m 0 0 p := by
        have : (toConc F m).out 0 (toConc F m).n m p = F.out m 0 (nOf m) p := rfl
        rw [this, hn] at ho
        exact ho
      exact hro0 hn p ho'
    · exact (h.sub 0 (nOf m) p (Nat.pos_of_ne_zero hn) (Nat.le_refl _) ho).2

end

end X86.Pilot.PoolEntryCtx
