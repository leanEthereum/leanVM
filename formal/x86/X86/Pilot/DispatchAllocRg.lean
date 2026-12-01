module

public import X86.Pilot.DispatchAlloc
public import X86.Pilot.Reg0Inv

/-!
# `dispatch` over allocating tasks that keep the registry's invariant

`ADispatchSpec`'s join leaves the registry free at addresses that are neither data memory at the dispatch entry nor a
task's new bytes, so it cannot carry `Alloc.RegInv`. `ADispatchSpecRg`: when each range's task also keeps `RegInv`
(`TasksRg`), `dispatch` returns with `APost` and keeps `RegInv`. As `DispatchSpec`, it is false of the binary on the
single-thread machine (no `IN_TASK` or thread-count condition); `ADispatchSpecRgI` (`PoolInlineRg`) is the inline form
the code meets. A caller applies it by `adispatchRg_step` and builds `TasksRg` from its task's contract by `tasksRg_of`.
-/

namespace X86.Pilot.DispatchAllocRg

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (dispatchLabel stackWin)

@[expose] public section

variable [AllocModel]

section
variable [XHostV]

/-- **The task's contract on every range, keeping `RegInv`.** -/
def TasksRg (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m →
    Spec (callOf m) (TaskInA F m s e) (fun m1 m1' ↦ TaskOutA F m s e m1 m1' ∧ (RegInv m1.dmem → RegInv m1'.dmem))

/-- **At `dispatch`'s entry**: `APre` and the tasks keeping `RegInv`. -/
structure APreRg (D : Nat) (F : Family) (m : MachineData) : Prop where
  toAPre : APre D F m
  rg : TasksRg F m

/-- **`dispatch`'s contract for allocating families keeping the registry's invariant.** -/
def ADispatchSpecRg (D : Nat) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (APreRg D F)
    (fun m m' ↦ APost D F m m' ∧ (RegInv m.dmem → RegInv m'.dmem))

/-- **`TasksRg` from a task's Program theorem** at `call`. -/
theorem tasksRg_of {F : Family} {m : MachineData} {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
    (h : Spec (callOf m) TP fun m1 m1' ↦ TQ m1 m1' ∧ (RegInv m1.dmem → RegInv m1'.dmem))
    (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskInA F m s e m1 → TP m1)
    (hQ : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskInA F m s e m1 → TQ m1 m1' → TaskOutA F m s e m1 m1') :
    TasksRg F m :=
  fun s e hs he m1 hm1 ↦ Eventually.mono (h m1 (hP s e m1 hs he hm1)) fun _ ⟨h1, h2, h3, h4⟩ ↦
    ⟨h1, h2, hQ s e m1 _ hs he hm1 h3, h4⟩

/-- `TasksRg` gives `TasksA`. -/
theorem TasksRg.toA {F : Family} {m : MachineData} (h : TasksRg F m) : TasksA F m :=
  fun s e hs he m1 hm1 ↦ Eventually.mono (h s e hs he m1 hm1) fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

/-- **A call of `dispatch`** with an allocating family keeping `RegInv`: as `adispatch_step`, the continuation also
gets `RegInv` at the return from `RegInv` at the call. -/
theorem adispatchRg_step {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} (hd : ADispatchSpecRg D) (F : Family)
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : APreRg D F st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange base size (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (hM : ∀ p ∈ ws, ∀ j < 8, (st.data.dmem.get? (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      APost D F st.data st'.data → (RegInv st.data.dmem → RegInv st'.data.dmem) → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st :=
  CallFrame.step (X := AX D F st.data) hcf hpc (hd F) hP (fun _ hq ↦ ⟨hq.1.2.1, hq.1.2.2.2⟩)
    (fun p hp j hj hx ↦ by
      rcases hx with h | h | h | h
      · exact hX p hp j hj (.inl h)
      · exact hX p hp j hj (.inr (.inl h))
      · exact hX p hp j hj (.inr (.inr h))
      · have hm := hM p hp j hj
        rw [h] at hm
        exact absurd hm (by decide))
    fun st' hpc' hsp hq hcf' hcs ↦ cont st' hpc' hsp hq.1 hq.2 hcf' hcs

end

end

end X86.Pilot.DispatchAllocRg
