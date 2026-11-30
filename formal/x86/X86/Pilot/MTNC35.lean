module

public import X86.Pilot.MTBridge
public import X86.Cfg.SpecWProgram12

/-!
# `Terms::project`'s dispatch on any number of threads

`Terms::project` calls `dispatch(n, New_call_35, &closure)` over `DispatchAllocProject.fam V35`. From the
multithreaded pool contract (`X86.EndMT.PoolContractMT`) and `New_call_35`'s confined contract in the program
(`ProgramW.newCall35WX`: every step's writes in its range's slots, its stack, the registry and fresh bytes),
`dispatch_nc35` is `dispatch`'s contract over that family (`APre` to `APost`) at every entry where `Terms::project`
calls it (`At`, the closure's code pointer `New_call_35`, the body's precondition `BP` at each range's entry, which
`NC35SpecR.tasksP` asks too). `dispatch_nc35_end` takes the stack bound from the end statement's assumptions.
-/

namespace X86.Pilot.MTNC35

open X86 X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.DispatchAllocProject X86.EndMT
open X86.End (dispatchLabel)

@[expose] public section

section
variable [AllocModel]

/-- **`New_call_35`'s write set lies in the family's**: its slots, the registry, its stack with the return address,
the bytes not data memory at its entry. -/
theorem wt_sub {V : MachineData → Nat → Nat → BitVec 64} {m m1 : MachineData} {s e : Nat} (hA : At m)
    (hi : TaskInA (fam V) m s e m1) (hs : s < e) (he : e ≤ nOf m) {p : BitVec 64} (hp : NC35Model.Wt m1 p) :
    TaskWA (fam V) m s e m1 p := by
  unfold NC35Model.Wt NC35Model.XT at hp
  rw [sOf_eq hi hs he, eOf_eq hi he, outE_eq hA hi] at hp
  rcases hp with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl (stk h))
  · exact Or.inr (Or.inr (Or.inr h))

variable [XHost]

/-- **`TasksWA` for `Terms::project`'s family** from `New_call_35`'s confined contract at the closure's code pointer. -/
theorem tasksWA {V : MachineData → Nat → Nat → BitVec 64} {m : MachineData}
    (h35 : SpecWX Alloc.Reg (callOf m) (fun m1 ↦ NC35Model.Pre m1 ∧ NC35Body.BP m1) NC35Model.Wt (PostR V))
    (hA : At m) (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskInA (fam V) m s e m1 → NC35Body.BP m1) :
    TasksWA (fam V) m :=
  MTBridge.tasksWA_of h35 (fun s e m1 hs he hi ↦ ⟨pre_of hA hi hs he, hP s e m1 hs he hi⟩)
    (fun _ _ _ _ hs he hi hp ↦ wt_sub hA hi hs he hp) fun _ _ _ _ _ _ _ hq ↦ ⟨hq.1, hq.2, hq.1.2.2⟩

/-- Where `Terms::project` calls `dispatch`: `At`, the code pointer `New_call_35`, `BP` at each range's entry. -/
def ProjAt (m : MachineData) : Prop :=
  At m ∧ callOf m = Host.addrOf X86.Code.F.New_call_35.offset ∧
    ∀ s e m1, s < e → e ≤ nOf m → TaskInA (fam NC35Body.V35) m s e m1 → NC35Body.BP m1

/-- **`dispatch`'s contract over `Terms::project`'s family**, from the multithreaded pool contract and
`New_call_35`'s confined contract in the program, the task's stack within `dispatch`'s. -/
theorem dispatch_nc35 {D : Nat} (hmt : PoolContractMT D) (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hS : stack + 8192 ≤ D) :
    Spec (Labels.label dispatchLabel) (fun m ↦ APre D (fam NC35Body.V35) m ∧ ProjAt m) (APost D (fam NC35Body.V35)) :=
  MTBridge.adispatchOn_of_mt hmt hS fun _ _ ⟨hA, hc, hP⟩ ↦
    tasksWA (hc ▸ ProgramW.newCall35WX h hlibc) hA hP

/-- **The same under the end statement's assumptions**, at its pool stack. -/
theorem dispatch_nc35_end (ha : AssumptionsMT) (h : Host.prog = X86.Code.prog) :
    Spec (Labels.label dispatchLabel) (fun m ↦ APre X86.End.poolStackBytes (fam NC35Body.V35) m ∧ ProjAt m)
      (APost X86.End.poolStackBytes (fam NC35Body.V35)) :=
  dispatch_nc35 ha.pool h ha.libc (by
    have := ha.allocStack
    unfold X86.End.allocStackBytes at this
    unfold X86.End.poolStackBytes
    omega)

end

end

end X86.Pilot.MTNC35
