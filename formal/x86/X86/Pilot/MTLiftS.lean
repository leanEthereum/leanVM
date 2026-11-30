module

public import X86.Pilot.MTLiftD
public import X86.Pilot.TransposeProgFam
public import X86.Cfg.ConcLiftSNC32
public import X86.Code.Placed

/-!
# The tasks' obligation with named stores (`TaskSpecsS`), and `Folded::transpose`'s family

`ConcLiftDMain.dispatchLiftD` takes of the tasks `Conc.TaskSpecsS`: every step's instruction names as stored to only
bytes the task may write. `TasksWS` is `EndMT.TasksW` over `SpecWS`; it gives `TaskSpecsS` for `toConc F m`
(`taskSpecsS_of_tasksWS`), as `TasksW` gives `TaskSpecs`.

**`Folded::transpose`'s family** (`TransposeDispatch.famB`, the task `New_call_32`): `NC32.specWS` in the program
gives `TasksWS famB m` where `Transpose` calls `dispatch` (`At`, the code pointer `New_call_32`), so its tasks'
obligation holds with no hypothesis (`taskSpecsS_transpose`). `tsoDispatch_transpose` gives `dispatch` over it on
x86-TSO from the pool's obligations, `PoolCode2D` among them.

**Vacuous for the ingested program.** The pool's obligation `PoolCode2D` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2D_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Pilot.MTLiftS

open X86 X86.Sym X86.Pilot.DispatchKit X86.EndMT

@[expose] public section

variable [XHost]

/-- **Each range's task, its stores named and its writes confined** (a family that does not allocate): `TasksW`
over `SpecWS`. -/
def TasksWS (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m → SpecWS (callOf m) (TaskIn F m s e) (TaskW F m s e) (TaskOut F m s e)

theorem TasksWS.tasksW {F : Family} {m : MachineData} (h : TasksWS F m) : TasksW F m :=
  fun s e hs he ↦ (h s e hs he).specW

/-- **`TasksWS` from the task's contract** at `call` (`MTBridge.tasksW_of` over `SpecWS`). -/
theorem tasksWS_of {F : Family} {m : MachineData} {TP : MachineData → Prop} {TW : MachineData → BitVec 64 → Prop}
    {TQ : MachineData → MachineData → Prop} (h : SpecWS (callOf m) TP TW TQ)
    (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskIn F m s e m1 → TP m1)
    (hW : ∀ s e m1 p, s < e → e ≤ nOf m → TaskIn F m s e m1 → TW m1 p → TaskW F m s e m1 p)
    (hQ : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskIn F m s e m1 → TQ m1 m1' → F.post m s e m1 m1' ∧ Saved m1 m1') :
    TasksWS F m := fun s e hs he m1 hi ↦
  Eventually.monoWS (eventually_wstepS_mono (fun p hp ↦ hW s e m1 p hs he hi hp) (h.frame m1 (hP s e m1 hs he hi)))
    fun st ⟨h1, h2, h3, h4⟩ ↦ by
      obtain ⟨hq, hsv⟩ := hQ s e m1 st.data hs he hi h3
      exact ⟨h1, h2, hq, h4.mono fun p hp ↦ hW s e m1 p hs he hi hp, hsv⟩

/-- A run naming stores in `W` is a run of `Conc.stepS` (no external function) for any set holding `W`. -/
theorem eventually_stepS_of {W W' : BitVec 64 → Prop} (hW : ∀ p, W p → W' p) {post : MachineState → Prop}
    {s : MachineState} (h : Eventually (wstepS W) post s) : Eventually (X86.Conc.stepS W') post s :=
  eventually_imp (fun _ _ hs ↦ ⟨fun p hp ↦ hW p (hs.1 p hp), fun he ↦ False.elim he,
    fun _ ↦ X86.Conc.step1_imp hs.2 fun _ h ↦ ⟨SameOutside.mono h.1 hW, h.2⟩⟩) h

/-- **The contract's task hypothesis with named stores is the lifting theorem's** (`TaskSpecsS`) for `toConc F m`. -/
theorem taskSpecsS_of_tasksWS {F : Family} {m : MachineData} (h : TasksWS F m) :
    X86.Conc.TaskSpecsS (toConc F m) := by
  rintro m0 rfl s e hs he m1 hv
  exact eventually_stepS_of (fun _ hp ↦ .inl hp) ((h s e hs he) m1 (taskIn_of_view hv))

/-- **`dispatch` on x86-TSO for a family with `TasksWS`**: `MTLiftD.tsoDispatch_of_pre`, the tasks' obligation
discharged. -/
theorem tsoDispatch_of_tasksWS {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle} {D D' : Nat} {F : Family}
    {m : MachineData} {G : X86.Conc.CState → X86.Conc.Thread → X86.Conc.Ghost → Prop}
    (hok : X86.Conc.ProgStoresOk) (hX : X86.Conc.ExtTraps O) (hKR : X86.Conc.KeepsRunning O)
    (hN : X86.Conc.InvNorm P) (hT : TasksWS F m) (hC : X86.Conc.PoolCode2D P O D' (toConc F m) G) (hm : Pre D F m)
    {σ : X86.Conc.CState} {i : Nat} {t : X86.Conc.Thread} {g : X86.Conc.Ghost}
    (hpre : X86.Conc.DispatchPre P (toConc F m) D' σ i t) (hg : G σ t g) :
    X86.Conc.TEventually O (X86.Conc.TsoGoal3 O (X86.Conc.DispatchPost P (toConc F m) D' σ i t)) σ.toT :=
  MTLiftD.tsoDispatch_of_pre hok hX hKR hN (taskSpecsS_of_tasksWS hT) hC hm hpre hg

/-! ## `Folded::transpose`'s family -/

namespace Transpose

open X86.Pilot.TransposeDispatch

/-- **`New_call_32` in the program, its stores named in its frame.** -/
theorem newCall32WS (h : Host.prog = X86.Code.prog) :
    SpecWS (Host.addrOf X86.Code.F.New_call_32.offset) NC32.Pre NC32.Wt NC32.Post :=
  NC32.specWS (X86.Code.F.New_call_32.placed h)

omit [XHost] in
/-- `New_call_32`'s write set lies in the bounded family's: the range's chunks and the task's stack. -/
theorem wt_sub {m m1 : MachineData} {s e : Nat} (hA : At m) (hi : TaskIn famB m s e m1) (hs : s < e)
    (he : e ≤ nOf m) {p : BitVec 64} (hp : NC32.Wt m1 p) : TaskW famB m s e m1 p := by
  have hi' := taskIn_of he hi
  have hs1 := sOf_eq hA hi' hs he
  have he1 := eOf_eq hA hi' he
  have hS := same hA hi'
  have hout : NC32.outOf m1 = rowA m s := by unfold NC32.outOf NC32.rowA rowA; rw [hS.outP, hs1]
  unfold NC32.Wt NC32.Xr at hp
  rw [hout, hs1, he1] at hp
  exact hp.elim (fun h ↦ .inl ⟨he, h⟩) .inr

/-- **`TasksWS` of the bounded family** from `New_call_32`'s contract at the closure's code pointer. -/
theorem tasksWS {m : MachineData} {a : Int64} (h32 : SpecWS a NC32.Pre NC32.Wt NC32.Post) (hc : callOf m = a)
    (hA : At m) : TasksWS famB m := by
  subst hc
  exact tasksWS_of h32 (fun _ _ _ hs he hi ↦ pre_of hA (taskIn_of he hi) hs he)
    (fun _ _ _ _ hs he hi hp ↦ wt_sub hA hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(out_of hA (taskIn_of he hi) hs he hq).1, (out_of hA (taskIn_of he hi) hs he hq).2.2⟩

/-- **The lifting theorem's task obligation for `Folded::transpose`'s dispatch**, no hypothesis beyond the call
site. -/
theorem taskSpecsS_transpose (h : Host.prog = X86.Code.prog) {m : MachineData}
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_32.offset) (hA : At m) :
    X86.Conc.TaskSpecsS (toConc famB m) :=
  taskSpecsS_of_tasksWS (tasksWS (newCall32WS h) hc hA)

/-- **`Folded::transpose`'s dispatch on x86-TSO**: from `DispatchKit.Pre`, the call site, and the pool's obligations
(`PoolCode2D`, `ExtTraps`, `KeepsRunning`, `InvNorm`, `ProgStoresOk`), the join over some tiling. It says nothing of
`X86.Code.prog`: there `PoolCode2D` holds only where no state meets `DispatchPre` with an entry ghost
(`poolCode2D_dead`). -/
theorem tsoDispatch_transpose (h : Host.prog = X86.Code.prog) {P : X86.Conc.PoolModel} {O : X86.Conc.Oracle}
    {D D' : Nat} {m : MachineData} {G : X86.Conc.CState → X86.Conc.Thread → X86.Conc.Ghost → Prop}
    (hok : X86.Conc.ProgStoresOk) (hX : X86.Conc.ExtTraps O) (hKR : X86.Conc.KeepsRunning O)
    (hN : X86.Conc.InvNorm P) (hc : callOf m = Host.addrOf X86.Code.F.New_call_32.offset) (hA : At m)
    (hC : X86.Conc.PoolCode2D P O D' (toConc famB m) G) (hm : Pre D famB m)
    {σ : X86.Conc.CState} {i : Nat} {t : X86.Conc.Thread} {g : X86.Conc.Ghost}
    (hpre : X86.Conc.DispatchPre P (toConc famB m) D' σ i t) (hg : G σ t g) :
    X86.Conc.TEventually O (X86.Conc.TsoGoal3 O (X86.Conc.DispatchPost P (toConc famB m) D' σ i t)) σ.toT :=
  tsoDispatch_of_tasksWS hok hX hKR hN (tasksWS (newCall32WS h) hc hA) hC hm hpre hg

end Transpose

end

end X86.Pilot.MTLiftS
