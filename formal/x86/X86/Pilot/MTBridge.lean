module

public import X86.Cfg.EndStatementMT

/-!
# From the multithreaded pool contract to `dispatch`'s contract per family

`X86.EndMT.PoolContractMT D` gives, for a family whose tasks' confined contracts the caller has, `dispatch`'s
contract over that family: `dispatchOn_of_mt` (`DispatchKit.Pre` to `Post`) and `adispatchOn_of_mt` (`APre` to
`APost`), the family-indexed `DispatchSpec` and `ADispatchSpec`; `dispatch_stepF` and `adispatch_stepF` apply them at a
call as `dispatch_step` and `adispatch_step` do. `tasksW_of` and `tasksWA_of` build `TasksW` and `TasksWA` from a
task's `SpecW` or `SpecWX` theorem, as `tasks_of` and `tasksA_of` build `Tasks` and `TasksA` from its `Spec`.

`concDispatch_of_tasksW` links the contract to the concurrency layer: its hypotheses for a family that does not
allocate are the layer's task obligations for `toConc F m`, so `DispatchLift` gives `ConcDispatch` for it.
-/

namespace X86.Pilot.MTBridge

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.EndMT
open X86.End (dispatchLabel)

@[expose] public section

section
variable [XHost]

/-! ## Families that do not allocate -/

/-- **`TasksW` from the task's confined contract** at `call`: its precondition on every range's entry, its write set
inside the range's, its postcondition giving the range's result and `Saved`. -/
theorem tasksW_of {F : Family} {m : MachineData} {TP : MachineData → Prop} {TW : MachineData → BitVec 64 → Prop}
    {TQ : MachineData → MachineData → Prop} (h : SpecW (callOf m) TP TW TQ)
    (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskIn F m s e m1 → TP m1)
    (hW : ∀ s e m1 p, s < e → e ≤ nOf m → TaskIn F m s e m1 → TW m1 p → TaskW F m s e m1 p)
    (hQ : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskIn F m s e m1 → TQ m1 m1' → F.post m s e m1 m1' ∧ Saved m1 m1') :
    TasksW F m := fun s e hs he m1 hi ↦
  Eventually.monoW (eventually_wstep_mono (fun p hp ↦ hW s e m1 p hs he hi hp) (h.frame m1 (hP s e m1 hs he hi)))
    fun st ⟨h1, h2, h3, h4⟩ ↦ by
      obtain ⟨hq, hsv⟩ := hQ s e m1 st.data hs he hi h3
      exact ⟨h1, h2, hq, h4.mono fun p hp ↦ hW s e m1 p hs he hi hp, hsv⟩

/-- **A call of `dispatch`** with `dispatch`'s contract over the family: `dispatch_step` for one family. -/
theorem dispatch_stepF {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} {F : Family} {P : MachineData → Prop}
    (hd : Spec (Labels.label dispatchLabel) P (Post D F))
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : P st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Post D F st.data st'.data → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (stepX) R st') : Eventually (stepX) R st :=
  CallFrame.step (X := fun p ↦ F.out st.data 0 (nOf st.data) p ∨ Win D F st.data p) hcf hpc hd hP
    (fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩) hX cont

/-! ## The concurrency layer -/

/-- **The contract's task hypothesis is the concurrency layer's** (obligation (b), `TaskSpecs`) for `toConc F m`: a
task's view is an entry (`taskIn_of_view`), and a confined contract with no external function is a `SpecG`. -/
theorem taskSpecs_of_tasksW {F : Family} {m : MachineData} (h : TasksW F m) :
    X86.Conc.TaskSpecs X86.Conc.Oracle1.none (toConc F m) := by
  rintro m0 rfl s e hs he m1 hv
  exact (h s e hs he).specG m1 (taskIn_of_view hv)

/-- **`ConcDispatch` from the contract's hypotheses**: for a family that does not allocate, `Pre` and `TasksW` at the
dispatch entry `m` are the obligations the lifting theorem takes of the tasks (`TaskSpecs`, `TileDisjoint`), so with
the pool's code (`PoolCode`), Kraken's frame property and the lifting theorem, the multithreaded machine runs
`dispatch` to the join (`ConcDispatch`), which is `Joined` on the dispatcher's view (`joined_of_conc`). -/
theorem concDispatch_of_tasksW {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle} {alloc : Int64 → Prop} {D D' : Nat}
    {F : Family} {m : MachineData} (hL : X86.Conc.DispatchLift P O X86.Conc.Oracle1.none alloc D')
    (hK : X86.Conc.KrakenFrame) (hO : X86.Conc.OracleLocal O X86.Conc.Oracle1.none alloc)
    (hC : X86.Conc.PoolCode P O D' (toConc F m)) (hm : Pre D F m) (hw : TasksW F m) :
    X86.Conc.ConcDispatch P O D' (toConc F m) :=
  hL _ hK hO (taskSpecs_of_tasksW hw) (tileDisjoint_of_pre hm) hC

/-! ## Families that allocate -/

variable [AllocModel]

/-- **`dispatch`'s contract over one family**, at the entries `G` selects, from the pool's contract and the tasks'
confined contracts there. -/
theorem dispatchOn_of_mt {D : Nat} (hmt : PoolContractMT D) {F : Family} (hS : F.S ≤ D) {G : MachineData → Prop}
    (hW : ∀ m, Pre D F m → G m → TasksW F m) :
    Spec (Labels.label dispatchLabel) (fun m ↦ Pre D F m ∧ G m) (Post D F) :=
  Spec.pre (hmt.1 F) fun m hm ↦ ⟨hm.1, hS, hW m hm.1 hm.2⟩

/-- **`dispatch`'s contract over one family** at every entry. -/
theorem dispatch_of_mt {D : Nat} (hmt : PoolContractMT D) {F : Family} (hS : F.S ≤ D)
    (hW : ∀ m, Pre D F m → TasksW F m) : Spec (Labels.label dispatchLabel) (Pre D F) (Post D F) :=
  Spec.pre (dispatchOn_of_mt hmt hS (G := fun _ ↦ True) fun m hm _ ↦ hW m hm) fun _ hm ↦ ⟨hm, trivial⟩

/-- **`dispatch`'s contract over one allocating family**, at the entries `G` selects. -/
theorem adispatchOn_of_mt {D : Nat} (hmt : PoolContractMT D) {F : Family} (hS : F.S ≤ D) {G : MachineData → Prop}
    (hW : ∀ m, APre D F m → G m → TasksWA F m) :
    Spec (Labels.label dispatchLabel) (fun m ↦ APre D F m ∧ G m) (APost D F) :=
  Spec.pre (hmt.2 F) fun m hm ↦ ⟨hm.1, hS, hW m hm.1 hm.2⟩

/-- **`TasksWA` from the task's confined contract** at `call`. -/
theorem tasksWA_of {F : Family} {m : MachineData} {TP : MachineData → Prop} {TW : MachineData → BitVec 64 → Prop}
    {TQ : MachineData → MachineData → Prop} (h : SpecWX Alloc.Reg (callOf m) TP TW TQ)
    (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskInA F m s e m1 → TP m1)
    (hW : ∀ s e m1 p, s < e → e ≤ nOf m → TaskInA F m s e m1 → TW m1 p → TaskWA F m s e m1 p)
    (hQ : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskInA F m s e m1 → TQ m1 m1' →
      F.post m s e m1 m1' ∧ RegKept m1 m1' ∧ Saved m1 m1') :
    TasksWA F m := fun s e hs he m1 hi ↦
  Eventually.monoWX (eventually_wstepX_mono (fun p hp ↦ hW s e m1 p hs he hi hp) (h.frame m1 (hP s e m1 hs he hi)))
    fun st ⟨h1, h2, h3, h4⟩ ↦ by
      obtain ⟨hq, hrk, hsv⟩ := hQ s e m1 st.data hs he hi h3
      refine ⟨h1, h2, hq, h4.mono fun p hp ↦ ?_, hrk, hsv⟩
      rcases hp with hp | hp | hp
      · exact hW s e m1 p hs he hi hp
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr hp))

/-- **A call of `dispatch`** with an allocating family and `dispatch`'s contract over it: `adispatch_step` for one
family. -/
theorem adispatch_stepF {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} {F : Family} {P : MachineData → Prop}
    (hd : Spec (Labels.label dispatchLabel) P (APost D F))
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : P st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange AllocModel.base AllocModel.size (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (hM : ∀ p ∈ ws, ∀ j < 8, (st.data.dmem.get? (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      APost D F st.data st'.data → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st :=
  CallFrame.step (X := AX D F st.data) hcf hpc hd hP (fun _ hq ↦ ⟨hq.2.1, hq.2.2.2⟩)
    (fun p hp j hj hx ↦ by
      rcases hx with h | h | h | h
      · exact hX p hp j hj (.inl h)
      · exact hX p hp j hj (.inr (.inl h))
      · exact hX p hp j hj (.inr (.inr h))
      · have hm := hM p hp j hj
        rw [h] at hm
        exact absurd hm (by decide)) cont

end

end

end X86.Pilot.MTBridge
