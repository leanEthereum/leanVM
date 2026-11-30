module

public import X86.Cfg.ConcPool
public import X86.Cfg.TsoRed3Fix
public import X86.Cfg.TsoKraken
public import X86.Cfg.SpecW

/-!
# The lifting theorem, restated so that it holds: the pool's machine with two-phase tasks

`ConcPool.DispatchLift` cannot be proved for every pool meeting its hypotheses (the counterexamples below are informal,
not formalized), because its `PoolCode` runs each task as one atomic step (`TileEvent`), a machine on which the pool's
code cannot be seen to interfere with a running task:

* `PoolCode` confines the pool's writes but not its reads: a pool that reads a range's outputs while its task runs
  sees the entry's values on the atomic machine and the task's partial writes on the real one.
* Two tasks run on overlapping stacks, or one on a stack overlapping another's outputs, are fine atomically and
  interfere when interleaved: nothing in `TileEvent` or `PoolCode` excludes it.
* `TileEvent` takes only the thread's general-purpose registers from its state, so a pool calling the task with DF set
  is covered atomically (some `TaskView` with DF clear exists) while the real task runs with DF set.
* `PoolCode` constrains no oracle call's writes, so one could change the shared inputs during a dispatch.

**The machine here** (`astep`): a state is the machine and the set of threads inside a task (`busy`). At the task's
entry a thread **starts** (`TileStart`): its view must be a `TaskView` of the dispatch entry, taken as the thread's own
registers over the memory restricted to the view, and its private bytes (`privOf`: the range's outputs, its stack
window with the return address) leave data memory, so that every later access of another thread to them faults. A
busy thread's next step **ends** the task (`TileEnd`): its private bytes come back holding a result of the family's
postcondition, its registers the result's. Every other step (instruction or oracle call) writes only `U`. The pool's
obligation `PoolCode2` is this machine reaching `dispatch`'s return with no thread busy.

The lifting theorem `DispatchLift2` (proved in `ConcLiftMain`) takes in place of `OracleLocal`, which a family that
does not allocate does not need, three facts about the pool's oracle and model: external entries are traps of the
program (`ExtTraps`), an oracle call does on a memory extended by bytes it is not given what it does without them and
leaves other running threads alone (`OracleExtend`, `KeepsRunning`), and the pool's invariant and bytes do not depend
on the memory field Kraken's threads carry (`InvNorm`).

**Vacuous for the ingested program.** `DispatchLift2`, and every lift built on it here and in the other `ConcLift*` and
`MTLift*` modules, is conditional on a pool obligation (`PoolCode2`, `PoolCode2I`, `PoolCode2D`, `PoolCode2DA`,
`PoolCode2R`) that the current ingested program cannot meet: in `X86.Code.prog`, `stable_parallel::dispatch` is a `ud2`
trap and `binOracle` does not implement it, so each holds for no state meeting `DispatchPre` (`poolCode2_dead` and its
variants, `X86.Pilot.MTPoolTrap`). The lifts become meaningful once the pool's code (`dispatch`, its drain, the worker
loop) is ingested, which needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Conc

open X86.End

@[expose] public section

/-- A thread with the memory field it carries cleared (no step reads it). -/
def normT (o : Option Thread) : Option Thread := o.map fun t ↦ { t with cpu := { t.cpu with dmem := ∅ } }

/-- The first index of the range the task at `c` runs. -/
def sOf (c : MachineData) : Nat := (reg c .rsi).toNat

/-- The end of the range the task at `c` runs. -/
def eOf (c : MachineData) : Nat := (reg c .rdx).toNat

/-- **A task's private bytes**, entered at `c`: the range's outputs and its stack window with the return address. -/
def privOf (F : TaskFamily) (m0 c : MachineData) (p : BitVec 64) : Prop :=
  F.out (sOf c) (eOf c) m0 p ∨ InRange (stackWin F.stack c) (F.stack + 8) p

/-- A task's view: the inputs and its private bytes. -/
def viewOf (F : TaskFamily) (m0 c : MachineData) (p : BitVec 64) : Prop := F.ro m0 p ∨ privOf F m0 c p

/-- The task's goal from its entry `m1`. -/
def TaskQ (F : TaskFamily) (m1 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧ F.post (sOf m1) (eOf m1) m1 st.data

/-- The bytes a task's step may write, from its entry `m1` (`TaskSpecs`' set). -/
def taskW (F : TaskFamily) (m0 m1 : MachineData) (p : BitVec 64) : Prop :=
  (F.out (sOf m1) (eOf m1) m0 p ∨ InRange (stackWin F.stack m1) F.stack p) ∨ m1.dmem.get? p = none

/-- The machine with the threads inside a task. -/
abbrev AState := CState × (Nat → Bool)

/-- `b` with thread `i` set. -/
def setB (b : Nat → Bool) (i : Nat) (v : Bool) : Nat → Bool := fun j ↦ if j = i then v else b j

/-- **A task's start** by thread `i` at `t`: the range within `0..n`, the thread's registers over the memory restricted
to the view a `TaskView` of the dispatch entry `m0`, and every outcome (the private bytes out of data memory, the
thread busy) in `P`. -/
def TileStart (F : TaskFamily) (m0 : MachineData) (x : AState) (i : Nat) (t : Thread) (P : AState → Prop) :
    Prop :=
  sOf t.cpu < eOf t.cpu ∧ eOf t.cpu ≤ F.n ∧
    TaskView F (sOf t.cpu) (eOf t.cpu) m0 { t.cpu with dmem := restrictTo x.1.mem (viewOf F m0 t.cpu) } ∧
    ∀ σ' : CState, σ'.threads = x.1.threads → σ'.live = x.1.live →
      (∀ p, privOf F m0 t.cpu p → σ'.mem.get? p = none) →
      (∀ p, ¬ privOf F m0 t.cpu p → σ'.mem.get? p = x.1.mem.get? p) → P (σ', setB x.2 i true)

/-- **A task's end** by the busy thread `i` at `t` (its registers the entry's): for every entry `m1` with those
registers that is a `TaskView`, and every result `m1'` the family's postcondition gives with RSP 8 above, the domain
kept and only private bytes changed, the thread returns with the result's registers and its private bytes of data
memory take the result's values. -/
def TileEnd (F : TaskFamily) (m0 : MachineData) (x : AState) (i : Nat) (t : Thread) (P : AState → Prop) : Prop :=
  ∀ m1 m1' c', { t.cpu with dmem := m1.dmem } = m1 → TaskView F (sOf t.cpu) (eOf t.cpu) m0 m1 →
    F.post (sOf t.cpu) (eOf t.cpu) m1 m1' → rspOf m1' = rspOf m1 + 8#64 →
    (∀ p, (m1'.dmem.get? p).isSome ↔ (m1.dmem.get? p).isSome) →
    (∀ p, ¬ privOf F m0 t.cpu p → m1'.dmem.get? p = m1.dmem.get? p) → { c' with dmem := m1'.dmem } = m1' →
    ∀ σ' : CState, σ'.threads = setThread x.1.threads i { t with cpu := c', pc := retOf m1 } →
      σ'.live = x.1.live →
      (∀ p, privOf F m0 t.cpu p → (m1.dmem.get? p).isSome → σ'.mem.get? p = m1'.dmem.get? p) →
      (∀ p, ¬ (privOf F m0 t.cpu p ∧ (m1.dmem.get? p).isSome) → σ'.mem.get? p = x.1.mem.get? p) →
      P (σ', setB x.2 i false)

variable [Host]

/-- **A step of thread `i` on the two-phase machine**: a busy thread ends its task; at the task's entry a thread
starts it; otherwise the oracle's or Kraken's step, writing only `U`. -/
def athreadStep (O : Oracle) (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop) (x : AState) (i : Nat)
    (P : AState → Prop) : Prop :=
  ∀ t, x.1.threads i = some t → t.status = .run →
    (x.2 i = true → TileEnd F m0 x i t P) ∧
    (x.2 i = false → t.pc = F.fn → TileStart F m0 x i t P) ∧
    (x.2 i = false → t.pc ≠ F.fn → O.isExt t.pc →
      (∃ σ', O.call t.pc i x.1 σ') ∧ ∀ σ', O.call t.pc i x.1 σ' → SameOutside x.1.mem σ'.mem U ∧ P (σ', x.2)) ∧
    (x.2 i = false → t.pc ≠ F.fn → ¬ O.isExt t.pc →
      step1 Host.exe (t.view x.1.mem) fun s' ↦
        SameOutside x.1.mem s'.data.dmem U ∧ P (x.1.after i t s', x.2))

/-- The two-phase machine's step, the scheduler adversarial. -/
def astep (O : Oracle) (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop) (x : AState)
    (P : AState → Prop) : Prop :=
  (∃ i, Enabled x.1 i) ∧ ∀ i, Enabled x.1 i → athreadStep O F m0 U x i P

/-- What the pool's steps may write during a dispatch from `σ` with the dispatcher `t`: the pool's bytes, the
dispatcher's window and bytes that were not data memory, none of them an input. -/
def poolU (P : PoolModel) (F : TaskFamily) (D : Nat) (σ : CState) (t : Thread) (p : BitVec 64) : Prop :=
  (P.uses σ p ∨ InRange (stackWin D (dstate σ t)) D p ∨ σ.mem.get? p = none) ∧ ¬ F.ro (dstate σ t) p

/-- **The pool's code on the two-phase machine** (replaces `PoolCode`): from `dispatch`'s entry the machine
inevitably reaches `dispatch`'s return with no thread inside a task. -/
def PoolCode2 (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) : Prop :=
  ∀ σ i t, DispatchPre P F D σ i t →
    Eventually (astep O F (dstate σ t) (poolU P F D σ t)) (fun x ↦ DispatchPost P F D σ i t x.1 ∧ ∀ j, x.2 j = false)
      (σ, fun _ ↦ false)

/-- **External functions are traps**: Kraken's step faults at an external entry. -/
def ExtTraps (O : Oracle) : Prop := ∀ (s : MachineState) (P : MachineState → Prop), O.isExt s.pc → ¬ step1 Host.exe s P

/-- A thread `j` is running in `σ`. -/
def Running (σ : CState) (j : Nat) : Prop := ∃ t, σ.threads j = some t ∧ t.status = .run

/-- **The oracle does not see bytes it is not given** (an assumption on the pool's oracle): from `σ` and `σr`, `σr`
being `σ` with bytes `X` added and other running threads changed, a call by `k` has an outcome on `σr` if it has one
on `σ`, and each outcome on `σr` is one on `σ` with `X` added unchanged: the same caller, the same threads that were the
same, the same allocator. -/
def OracleExtend (O : Oracle) : Prop :=
  ∀ a k (σ σr : CState) (X : BitVec 64 → Prop),
    σr.live = σ.live → normT (σr.threads k) = normT (σ.threads k) →
    (∀ j, j ≠ k → normT (σr.threads j) = normT (σ.threads j) ∨ (Running σ j ∧ Running σr j)) →
    (∀ p, X p → σ.mem.get? p = none) → (∀ p, ¬ X p → σr.mem.get? p = σ.mem.get? p) →
    (∃ σ', O.call a k σ σ') →
    (∃ σr', O.call a k σr σr') ∧ ∀ σr', O.call a k σr σr' → ∃ σ', O.call a k σ σ' ∧
      σr'.live = σ'.live ∧ normT (σr'.threads k) = normT (σ'.threads k) ∧
      (∀ j, j ≠ k → normT (σr.threads j) = normT (σ.threads j) → normT (σr'.threads j) = normT (σ'.threads j)) ∧
      (∀ p, X p → σr'.mem.get? p = σr.mem.get? p ∧ σ'.mem.get? p = none) ∧
      ∀ p, ¬ X p → σr'.mem.get? p = σ'.mem.get? p

/-- **The pool's model ignores the memory field threads carry**. -/
def InvNorm (P : PoolModel) : Prop :=
  ∀ σ σ' : CState, σ'.mem = σ.mem → σ'.live = σ.live → (∀ j, normT (σ'.threads j) = normT (σ.threads j)) →
    (P.Inv σ → P.Inv σ') ∧ ∀ p, P.uses σ' p ↔ P.uses σ p

/-- **The lifting theorem for a family that does not allocate** (proved: `dispatchLift2`). -/
def DispatchLift2 (P : PoolModel) (O : Oracle) (D : Nat) : Prop :=
  ∀ F : TaskFamily, ExtTraps O → OracleExtend O → KeepsRunning O → InvNorm P → TaskSpecs Oracle1.none F →
    TileDisjoint F → PoolCode2 P O D F → ConcDispatch P O D F

end

end X86.Conc
