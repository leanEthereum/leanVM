module

public import X86.Cfg.ConcLiftBin

/-!
# The lifting theorem carrying the ownership ghost: the definitions

`ConcLiftBin.tsoDispatch` transfers a dispatch contract on the disciplined SC machine (`ConcDispatchD`, `dstep3`) to
x86-TSO. This module states the pool's obligation from which `ConcLiftDMain.dispatchLiftD` proves `ConcDispatchD`.

**The machine** (`astepD`): the two-phase machine of `ConcLift` with the ghost (`DState`). The difference: a task's
start (`TileStartD`) removes nothing from memory. The range's private bytes that are data memory are the starting
thread's under the ghost, so no other thread's disciplined step can read or write them (`accOf` excludes them), and
an external call made while they are held must be local (`LocalCall3`), on every state that differs from the current
one only in bytes other threads own. A pool step (instruction or call) is a step of `dexec`, writing only `U` and
keeping the inputs `ro` (`RoOwn`). A task's end is `TileEnd`, the ghost kept.

**The tasks' obligation** (`TaskSpecsS`): `TaskSpecs` with every instruction naming as stored to only bytes it may
write (`storesOf`). The discipline counts a named store as a write even when it stores a byte's value again, which a
confinement of value changes (`SpecW`) does not exclude.

**Vacuous for the ingested program.** The pool's obligation `PoolCode2D` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2D_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- The two-phase machine with the ghost: the machine, the ownership ghost, the threads inside a task. -/
abbrev DState := (CState × Ghost) × (Nat → Bool)

/-- The inputs that were data memory at the dispatch entry `m0` are owned `ro`. -/
def RoOwn (F : TaskFamily) (m0 : MachineData) (g : Ghost) : Prop :=
  ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → g.own p = .ro

/-- **A task's start** by thread `i` at `t`, with the ghost: the range within `0..n`, the thread's registers over the
memory restricted to the view a `TaskView` of the dispatch entry `m0`, the range's private bytes of data memory the
thread's, the thread not dirty; the thread becomes busy, memory and ghost unchanged. -/
def TileStartD (F : TaskFamily) (m0 : MachineData) (x : DState) (i : Nat) (t : Thread) (P : DState → Prop) :
    Prop :=
  sOf t.cpu < eOf t.cpu ∧ eOf t.cpu ≤ F.n ∧
    TaskView F (sOf t.cpu) (eOf t.cpu) m0 { t.cpu with dmem := restrictTo x.1.1.mem (viewOf F m0 t.cpu) } ∧
    (∀ p, privOf F m0 t.cpu p → (x.1.1.mem.get? p).isSome → x.1.2.own p = .thread i) ∧ x.1.2.dirty i = false ∧
    P (x.1, setB x.2 i true)

variable [Host]

/-- **A step of thread `i` on the two-phase machine with the ghost**: a busy thread ends its task (`TileEnd`, the
ghost kept); at the task's entry a thread starts it (`TileStartD`); otherwise a disciplined step writing only `U` and
keeping the inputs `ro`, an external call local on every state that differs only in bytes other threads own. -/
def athreadStepD (O : Oracle) (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop) (x : DState) (i : Nat)
    (P : DState → Prop) : Prop :=
  ∀ t, x.1.1.threads i = some t → t.status = .run →
    (x.2 i = true → TileEnd F m0 (x.1.1, x.2) i t fun y ↦ P ((y.1, x.1.2), y.2)) ∧
    (x.2 i = false → t.pc = F.fn → TileStartD F m0 x i t P) ∧
    (x.2 i = false → t.pc ≠ F.fn →
      (O.isExt t.pc → ∀ σ2, Unseen3 x.1.2 i x.1.1 σ2 → LocalCall3 O t.pc σ2 x.1.2 i) ∧
      dexec O x.1.1 x.1.2 i fun y ↦ SameOutside x.1.1.mem y.1.mem U ∧ RoOwn F m0 y.2 ∧ P (y, x.2))

/-- The two-phase machine's step with the ghost, the scheduler adversarial. -/
def astepD (O : Oracle) (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop) (x : DState)
    (P : DState → Prop) : Prop :=
  (∃ i, Enabled x.1.1 i) ∧ ∀ i, Enabled x.1.1 i → athreadStepD O F m0 U x i P

/-- **The pool's code on the two-phase machine with the ghost** (the obligation `ConcDispatchD` is proved from): from
`dispatch`'s entry and an entry ghost `G` allows, which owns the inputs `ro`, the machine inevitably reaches
`dispatch`'s return with no thread inside a task. -/
def PoolCode2D (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) (G : CState → Thread → Ghost → Prop) : Prop :=
  ∀ σ i t g, DispatchPre P F D σ i t → G σ t g → RoOwn F (dstate σ t) g ∧
    Eventually (astepD O F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1.1 ∧ ∀ j, x.2 j = false) ((σ, g), fun _ ↦ false)

/-- The bytes the instruction at `s` names as stored to (`storesAt` of a thread at `s`). -/
def storesOf (s : MachineState) (p : BitVec 64) : Prop := match instrAt s.pc with
  | some (i, n) => ∃ r ∈ instrStores i s.data.regs s.data.df ⟨s.pc, s.pc + Int64.ofNat n⟩, InRange r.1 r.2 p
  | none => False

/-- A step writing only in `W` whose instruction names as stored to only bytes of `W`. -/
def stepS (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  (∀ p, storesOf s p → W p) ∧ stepW Oracle1.none W s P

/-- **Each range's task, its stores named in its writes**: `TaskSpecs` over `stepS`. -/
def TaskSpecsS (F : TaskFamily) : Prop :=
  ∀ m0, F.dpre m0 → ∀ s e, s < e → e ≤ F.n → ∀ m, TaskView F s e m0 m →
    Eventually (stepS fun p ↦ (F.out s e m0 p ∨ InRange (stackWin F.stack m) F.stack p) ∨ m.dmem.get? p = none)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ F.post s e m st.data) ⟨m, F.fn⟩

theorem TaskSpecsS.toTaskSpecs {F : TaskFamily} (h : TaskSpecsS F) : TaskSpecs Oracle1.none F := by
  intro m0 hd s e hs he m hv
  have key : ∀ st, Eventually (stepS fun p ↦ (F.out s e m0 p ∨ InRange (stackWin F.stack m) F.stack p) ∨
      m.dmem.get? p = none) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ F.post s e m st.data) st →
      Eventually (stepW Oracle1.none fun p ↦ (F.out s e m0 p ∨ InRange (stackWin F.stack m) F.stack p) ∨
        m.dmem.get? p = none)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ F.post s e m st.data) st := by
    intro st hst
    induction hst with
    | done st hq => exact .done st hq
    | step st mid hs _ ih => exact .step st mid hs.2 ih
  exact key _ (h m0 hd s e hs he m hv)

/-- **The lifting theorem carrying the ghost** (proved: `ConcLiftDMain.dispatchLiftD`). -/
def DispatchLiftD (P : PoolModel) (O : Oracle) (D : Nat) : Prop :=
  ∀ (F : TaskFamily) (G : CState → Thread → Ghost → Prop), ProgStoresOk → ExtTraps O → KeepsRunning O → InvNorm P →
    TaskSpecsS F → TileDisjoint F → PoolCode2D P O D F G → ConcDispatchD P O D F G

end

end X86.Conc
