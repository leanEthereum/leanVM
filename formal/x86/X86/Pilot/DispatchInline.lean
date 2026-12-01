module

public import X86.Pilot.Amb
public import X86.Pilot.PoolInlineA

/-!
# `dispatch`'s contract on one thread: `DispatchSpecI`, `ADispatchSpecI`

`DispatchKit.DispatchSpec D` (for every family, `Spec dispatch (Pre D F) (Post D F)`) is false of the binary on the
single-thread machine: from an entry with `IN_TASK` set `dispatch` runs `ud2`, and with two threads or more and two
tasks or more it calls `pthread_create`, which has no contract there. What its code meets is the inline form:
`DispatchSpecI D`, the same contract from entries that also satisfy `PoolInline.InlineEntry D F` (thread count or task
count at most 1, `IN_TASK` clear, the statics apart from the window and the footprint), proved for `144 ≤ D`
(`dispatchSpecI_of`, by `PoolInline.dispatchInline`); `ADispatchSpecI` likewise for allocating families
(`InlineEntryA`). A caller applies them by `dispatch_stepI`/`adispatch_stepI` and gets the entry condition from its
`Amb` (`Amb.inline`, `Amb.inlineA`: the ambient state at `dispatch`'s entry, its window `D + F.S`, and `IN_TASK` off
the family's footprint).
-/

namespace X86.Pilot

open X86 X86.Sym X86.AllocModel X86.End X86.Pilot.PoolInline

@[expose] public section

/-- **The inline entry from the ambient state** at `dispatch`'s entry, `IN_TASK` off the family's footprint. -/
theorem Amb.inline [Labels] [AllocModel] {D : Nat} {F : DispatchKit.Family} {m : MachineData}
    (h : Amb (D + F.S) m) (hro : ¬ F.ro m (inTaskAddr m)) (hout : ¬ F.out m 0 (DispatchKit.nOf m) (inTaskAddr m)) :
    InlineEntry D F m :=
  ⟨.inl h.single, h.inTask, h.num, h.numNw, h.numWin, h.numInTask, h.inTaskWin, hro, hout⟩

/-- **`InlineEntryA` from the ambient state**: `Amb.inline`, `IN_TASK` off the registry. -/
theorem Amb.inlineA [Labels] [AllocModel] {D : Nat} {F : DispatchKit.Family} {m : MachineData}
    (h : Amb (D + F.S) m) (hro : ¬ F.ro m (inTaskAddr m)) (hout : ¬ F.out m 0 (DispatchKit.nOf m) (inTaskAddr m)) :
    InlineEntryA D F m :=
  ⟨h.inline hro hout, h.inTaskReg⟩

end

namespace DispatchKit

@[expose] public section

variable [XHostV]

/-- **`dispatch`'s contract on one thread**, for every task family: from `Pre D F` and the inline entry. -/
def DispatchSpecI (D : Nat) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (fun m ↦ Pre D F m ∧ InlineEntry D F m) (Post D F)

/-- **`DispatchSpecI` holds of the program** for `144 ≤ D` (`PoolInline.dispatchInline`). -/
theorem dispatchSpecI_of [TrapHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat}
    (hD : 144 ≤ D) : DispatchSpecI D :=
  fun F ↦ dispatchInline h hlibc hD F

/-- **A call of `dispatch` on one thread**: `dispatch_step` from an inline entry. -/
theorem dispatch_stepI {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} (hd : DispatchSpecI D) (F : Family)
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : Pre D F st.data)
    (hI : InlineEntry D F st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Post D F st.data st'.data → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (stepX) R st') : Eventually (stepX) R st :=
  CallFrame.step (X := fun p ↦ F.out st.data 0 (nOf st.data) p ∨ Win D F st.data p) hcf hpc (hd F) ⟨hP, hI⟩
    (fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩) hX cont

end

end DispatchKit

namespace DispatchAlloc

open X86.Pilot.DispatchKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`dispatch`'s contract on one thread for allocating families**: from `APre D F` and the inline entry. -/
def ADispatchSpecI (D : Nat) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (fun m ↦ APre D F m ∧ InlineEntryA D F m) (APost D F)

/-- **`ADispatchSpecI` holds of the program** for `144 ≤ D` (`PoolInline.dispatchInlineA`). -/
theorem adispatchSpecI_of [TrapHost] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {D : Nat} (hD : 144 ≤ D) :
    ADispatchSpecI D :=
  fun F ↦ dispatchInlineA h hlibc hD F

/-- **A call of `dispatch` on one thread, tasks allocating**: `adispatch_step` from an inline entry. -/
theorem adispatch_stepI {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} (hd : ADispatchSpecI D) (F : Family)
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : APre D F st.data)
    (hI : InlineEntryA D F st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange base size (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (hM : ∀ p ∈ ws, ∀ j < 8, (st.data.dmem.get? (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      APost D F st.data st'.data → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st :=
  CallFrame.step (X := AX D F st.data) hcf hpc (hd F) ⟨hP, hI⟩ (fun _ hq ↦ ⟨hq.2.1, hq.2.2.2⟩)
    (fun p hp j hj hx ↦ by
      rcases hx with h | h | h | h
      · exact hX p hp j hj (.inl h)
      · exact hX p hp j hj (.inr (.inl h))
      · exact hX p hp j hj (.inr (.inr h))
      · have hm := hM p hp j hj
        rw [h] at hm
        exact absurd hm (by decide)) cont

end

end DispatchAlloc

end X86.Pilot
