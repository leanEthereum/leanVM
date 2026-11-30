module

public import X86.Cfg.ConcFrame
public import X86.Cfg.EndStatement

/-!
# `stable_parallel::dispatch` on the multithreaded machine: its contract and what lifts the tasks' contracts to it

`dispatch(n, call, data)` runs `call(data, s, e)` over ranges tiling `0..n` on the dispatching thread and the pool's
workers, and returns when every range is done. Its contract here (`ConcDispatch`) is over the machine of
`X86.Conc.cstep`, with every schedule: from the dispatcher at `dispatch`'s entry, the pool's invariant and a task family
`F`, the machine inevitably returns the dispatcher with the pool's invariant again and its memory the **join** of one
run of the task per range of some tiling (`Joined`), nothing else changed but the dispatcher's stack window and the
pool's own bytes.

**What it is proved from** (`DispatchLift`, the lifting theorem, a statement here):

* `PoolCode`: the pool's code, proved once, on the machine where a call of the task is one atomic step of a range's
  effect (`Oracle.withTasks`, `TileEvent`), its steps writing only the pool's bytes and the dispatcher's stack
  (`cstepW`). It is about `dispatch`, the worker loop, the futex mutex and condition variable, and the oracle's futex
  and thread calls, for every family.
* `TaskSpecs`: each range's task, on its view (the ranges' shared inputs, its outputs and its stack), returns with the
  family's postcondition and writes, at every step, only its outputs, its stack and its own fresh blocks (`SpecG`).
* `TileDisjoint`: a range's outputs are apart from the inputs and from every other range's outputs.
* `KrakenFrame` and `OracleLocal`: an instruction or an allocator call on a view does on the shared memory what it does
  on the view.

The proof is a reduction (Lipton's movers): a task's steps touch only its view, which no other thread writes, so each
task's run can be moved to one point, the atomic `TileEvent`.

A caller then turns `Joined` into its own postcondition by `Additive`: range additivity of its task's contract.
-/

namespace X86.Conc

open X86.End

@[expose] public section

/-! ## The pool's data as the binary addresses it -/

/-- Offsets of `stable_parallel::Pool`'s fields from the pool's pointer (the heap block `pool()` leaks, its address in
the static `POOL`), as `dispatch` and the worker loop use them: the state mutex's futex word (a `u32`), `generation`,
the job (the task's function, its data, `n_tasks`), `sleeping`, `published`, `running`, `counter`, the panic slot's
mutex and payload, the condition variables `start` and `done` (futex words), the dispatch mutex. `IN_TASK` is the byte
at `%fs - 0x18` of each thread. -/
def poolOffsets : List (String × Nat) :=
  [("state", 0x00), ("generation", 0x08), ("job.call", 0x10), ("job.data", 0x18), ("job.n_tasks", 0x20),
    ("sleeping", 0x28), ("published", 0x30), ("running", 0x38), ("counter", 0x40), ("panic.lock", 0x48),
    ("panic.payload", 0x50), ("start", 0x60), ("done", 0x64), ("dispatch", 0x68)]

/-- **The pool's invariant**, a parameter of the statements here (the pool's proof defines it): `Inv` over the
machine (the pool uninitialized, or its workers each at a known point of the worker loop with its generation, the
futex words consistent with the waiters, every thread but the dispatcher a worker, `IN_TASK` clear on the
dispatcher), `uses` the bytes the pool's machinery owns (the pool's block, the workers' stacks and thread-local
storage, the dispatcher's `IN_TASK` byte). -/
structure PoolModel where
  Inv : CState → Prop
  uses : CState → BitVec 64 → Prop

/-! ## A dispatch's tasks -/

/-- **A task family**: what `dispatch(n, fn, data)` is called with, and the task's contract per range. Footprints are
read in the dispatcher's state `m0` at `dispatch`'s entry, where the closure at `data` locates them. -/
structure TaskFamily where
  n : Nat
  fn : Int64
  data : BitVec 64
  /-- What the dispatcher knows at the entry. -/
  dpre : MachineData → Prop
  /-- The inputs every range reads and none writes. -/
  ro : MachineData → BitVec 64 → Prop
  /-- Range `s..e`'s outputs. -/
  out : Nat → Nat → MachineData → BitVec 64 → Prop
  /-- The stack a task uses below its entry RSP. -/
  stack : Nat
  /-- Range `s..e`'s result, from the task's entry to its return, over its view. -/
  post : Nat → Nat → MachineData → MachineData → Prop

/-- **The task over `s..e` entered from the dispatch entry `m0`**, on some thread's stack: its arguments (RDI the data,
RSI and RDX the range), a stack ABI-aligned with DF clear, and its view: the shared memory on the inputs and the range's
outputs, its stack, and nothing else. -/
structure TaskView (F : TaskFamily) (s e : Nat) (m0 m1 : MachineData) : Prop where
  data : reg m1 .rdi = F.data
  start : reg m1 .rsi = BitVec.ofNat 64 s
  stop : reg m1 .rdx = BitVec.ofNat 64 e
  stack : StackOk m1 F.stack
  align : (rspOf m1).toNat % 16 = 8
  df : m1.df = false
  shared : ∀ p, F.ro m0 p ∨ F.out s e m0 p → m1.dmem.get? p = m0.dmem.get? p
  only : ∀ p, ¬ (F.ro m0 p ∨ F.out s e m0 p ∨ InRange (stackWin F.stack m1) (F.stack + 8) p) → m1.dmem.get? p = none
  apart : ∀ p, InRange (stackWin F.stack m1) (F.stack + 8) p → ¬ (F.ro m0 p ∨ F.out s e m0 p)

/-- Nonempty ranges within `0..n`, each index in exactly one. -/
def Tiling (n : Nat) (ts : List (Nat × Nat)) : Prop :=
  (∀ t ∈ ts, t.1 < t.2 ∧ t.2 ≤ n) ∧ ∀ i, i < n → ts.countP (fun t ↦ decide (t.1 ≤ i ∧ i < t.2)) = 1

/-- **The join of the ranges' runs**: for some tiling, each range has a run from a view of the dispatch entry `m0`
to a result `post` relates it to, and `m'` holds each run's outputs and the blocks it left allocated; the inputs are
as at the entry. -/
def Joined (F : TaskFamily) (m0 m' : MachineData) : Prop :=
  (∃ ts, Tiling F.n ts ∧ ∀ t ∈ ts, ∃ m1 m1', TaskView F t.1 t.2 m0 m1 ∧ F.post t.1 t.2 m1 m1' ∧
    ∀ p, F.out t.1 t.2 m0 p ∨ (m1.dmem.get? p = none ∧ (m1'.dmem.get? p).isSome) →
      m'.dmem.get? p = m1'.dmem.get? p) ∧
  ∀ p, F.ro m0 p → m'.dmem.get? p = m0.dmem.get? p

/-! ## `dispatch`'s contract -/

/-- The dispatcher's state as Kraken sees it. -/
def dstate (σ : CState) (t : Thread) : MachineData := { t.cpu with dmem := σ.mem }

variable [Host]

/-- **At `dispatch`'s entry**: thread `i`, running, at `dispatch` with the family's arguments, the dispatcher's
precondition, the pool's invariant, `D` bytes of stack, DF clear, and the family's footprint and the stack apart from
the pool's bytes. -/
structure DispatchPre (P : PoolModel) (F : TaskFamily) (D : Nat) (σ : CState) (i : Nat) (t : Thread) : Prop where
  thread : σ.threads i = some t
  run : t.status = .run
  pc : t.pc = Labels.label dispatchLabel
  n : reg t.cpu .rdi = BitVec.ofNat 64 F.n
  fn : Int64.ofBitVec (reg t.cpu .rsi) = F.fn
  data : reg t.cpu .rdx = F.data
  dpre : F.dpre (dstate σ t)
  inv : P.Inv σ
  stack : StackOk (dstate σ t) D
  df : t.cpu.df = false
  apart : ∀ p, F.ro (dstate σ t) p ∨ F.out 0 F.n (dstate σ t) p ∨ InRange (stackWin D (dstate σ t)) (D + 8) p →
    ¬ P.uses σ p

/-- **At `dispatch`'s return**: the dispatcher at its return address, RSP 8 above, its callee-saved registers and DF
kept, the pool's invariant, its memory the join of the ranges' runs, and every other byte that was data memory as it
was outside the outputs, the stack window and the pool's bytes. -/
def DispatchPost (P : PoolModel) (F : TaskFamily) (D : Nat) (σ : CState) (i : Nat) (t : Thread) (σ' : CState) : Prop :=
  ∃ t', σ'.threads i = some t' ∧ t'.status = .run ∧ t'.pc = retOf (dstate σ t) ∧
    rspOf t'.cpu = rspOf t.cpu + 8#64 ∧ (∀ r, calleeSaved r = true → t'.cpu.regs.get64 r = t.cpu.regs.get64 r) ∧
    t'.cpu.df = t.cpu.df ∧ P.Inv σ' ∧ Joined F (dstate σ t) (dstate σ' t') ∧
    ∀ p, (σ.mem.get? p).isSome → ¬ (F.out 0 F.n (dstate σ t) p ∨ InRange (stackWin D (dstate σ t)) D p ∨
      P.uses σ p ∨ P.uses σ' p) → σ'.mem.get? p = σ.mem.get? p

/-- **`dispatch`'s contract on the multithreaded machine**, the task's code run instruction by instruction. -/
def ConcDispatch (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) : Prop :=
  ∀ σ i t, DispatchPre P F D σ i t → CEventually O (DispatchPost P F D σ i t) σ

/-! ## The pool's code, the task one atomic step -/

/-- **A range's effect in one step**: thread `i`, entered in the task as from the dispatch entry `m0` (its registers a
`TaskView`'s, its view the shared memory there), returns at once with the registers of some result `post` gives, the
shared memory taking that result's outputs, stack and blocks, which were not data memory before. -/
def TileEvent (F : TaskFamily) (m0 : MachineData) (i : Nat) (σ σ' : CState) : Prop :=
  ∃ t t' m1 m1', σ.threads i = some t ∧ σ'.threads = setThread σ.threads i t' ∧
    TaskView F (reg t.cpu .rsi).toNat (reg t.cpu .rdx).toNat m0 m1 ∧ m1.regs = t.cpu.regs ∧
    (∀ p, (m1.dmem.get? p).isSome → σ.mem.get? p = m1.dmem.get? p) ∧
    F.post (reg t.cpu .rsi).toNat (reg t.cpu .rdx).toNat m1 m1' ∧ rspOf m1' = rspOf m1 + 8#64 ∧
    t' = { t with cpu := m1', pc := retOf m1 } ∧
    (∀ p, (m1.dmem.get? p).isSome ∨ (m1'.dmem.get? p).isSome →
      σ'.mem.get? p = m1'.dmem.get? p ∧ ((m1.dmem.get? p).isNone → σ.mem.get? p = none)) ∧
    (∀ p, (m1.dmem.get? p).isNone → (m1'.dmem.get? p).isNone → σ'.mem.get? p = σ.mem.get? p)

/-- The oracle with the task's function one more external function: a range's effect in one step. -/
def Oracle.withTasks (O : Oracle) (F : TaskFamily) (m0 : MachineData) : Oracle :=
  ⟨fun a ↦ O.isExt a ∨ a = F.fn, fun a i σ σ' ↦ (a = F.fn → TileEvent F m0 i σ σ') ∧ (a ≠ F.fn → O.call a i σ σ')⟩

/-- A thread's step whose instruction steps write only in `U`. -/
def threadStepW (O : Oracle) (U : BitVec 64 → Prop) (σ : CState) (i : Nat) (P : CState → Prop) : Prop :=
  ∀ t, σ.threads i = some t → t.status = .run →
    (O.isExt t.pc → (∃ σ', O.call t.pc i σ σ') ∧ ∀ σ', O.call t.pc i σ σ' → P σ') ∧
    (¬ O.isExt t.pc → step1 Host.exe (t.view σ.mem) fun s' ↦ SameOutside σ.mem s'.data.dmem U ∧ P (σ.after i t s'))

/-- The machine's step, its instruction steps writing only in `U`. -/
def cstepW (O : Oracle) (U : BitVec 64 → Prop) (σ : CState) (P : CState → Prop) : Prop :=
  (∃ i, Enabled σ i) ∧ ∀ i, Enabled σ i → threadStepW O U σ i P

theorem threadStep_of_W {O : Oracle} {U : BitVec 64 → Prop} {σ : CState} {i : Nat} {P : CState → Prop}
    (h : threadStepW O U σ i P) : threadStep O σ i P :=
  fun t ht hr ↦ ⟨(h t ht hr).1, fun hn ↦ step1_imp ((h t ht hr).2 hn) fun _ h ↦ h.2⟩

/-- A run whose instruction steps confine their writes is a run. -/
theorem ceventually_of_W {O : Oracle} {U : BitVec 64 → Prop} {Q : CState → Prop} {σ : CState}
    (h : Eventually (cstepW O U) Q σ) : CEventually O Q σ := by
  induction h with
  | done σ hq => exact .done σ hq
  | step σ mid hstep _ ih => exact .step σ mid ⟨hstep.1, fun i hi ↦ threadStep_of_W (hstep.2 i hi)⟩ ih

/-- **The pool's code** (obligation (a)): from `dispatch`'s entry, on the machine where the task is one atomic step,
the machine inevitably reaches `dispatch`'s return, the instruction steps of every thread writing only the pool's
bytes, the dispatcher's stack window and bytes that were not data memory at the entry. -/
def PoolCode (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) : Prop :=
  ∀ σ i t, DispatchPre P F D σ i t →
    Eventually (cstepW (O.withTasks F (dstate σ t))
      (fun p ↦ P.uses σ p ∨ InRange (stackWin D (dstate σ t)) D p ∨ σ.mem.get? p = none))
      (DispatchPost P F D σ i t) σ

/-! ## What the tasks' contracts must state -/

/-- **Each range's task** (obligation (b)): on its view, entered from any dispatch entry the dispatcher's precondition
holds at, it returns with the family's postcondition, every step writing only the range's outputs, its stack below the
return address and its own fresh blocks. -/
def TaskSpecs (O1 : Oracle1) (F : TaskFamily) : Prop :=
  ∀ m0, F.dpre m0 → ∀ s e, s < e → e ≤ F.n →
    SpecG O1 F.fn (TaskView F s e m0) (fun m1 p ↦ F.out s e m0 p ∨ InRange (stackWin F.stack m1) F.stack p)
      (F.post s e)

/-- **The ranges do not interfere** (obligation (c)): outputs lie in the whole range's, apart from the inputs, and two
disjoint ranges within `0..n` have outputs apart (past `n` a range of offsets from a base wraps). -/
def TileDisjoint (F : TaskFamily) : Prop :=
  ∀ m0, F.dpre m0 →
    (∀ s e p, s < e → e ≤ F.n → F.out s e m0 p → F.out 0 F.n m0 p ∧ ¬ F.ro m0 p) ∧
    ∀ s1 e1 s2 e2 p, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ F.n → F.out s1 e1 m0 p → ¬ F.out s2 e2 m0 p

/-- **The allocator on a view** (obligation (d), an assumption on the oracles): a call by thread `i` of an external
function `isAlloc` holds (the allocator's) does to the shared memory what the view's oracle `O1` does to any view of
it: the view's new bytes were no thread's (fresh in the machine), the machine's memory is the view's on the view and
the new bytes, and unchanged elsewhere; the other threads are unchanged. This is the allocator's thread safety. -/
def OracleLocal (O : Oracle) (O1 : Oracle1) (isAlloc : Int64 → Prop) : Prop :=
  ∀ a, isAlloc a → ∀ σ i t σ' (R : BitVec 64 → Prop) d, σ.threads i = some t → O.call a i σ σ' →
    Restrict σ.mem R d →
    ∃ t' d', σ'.threads = setThread σ.threads i t' ∧ t'.status = .run ∧ t'.pc = retOf (dstate σ t) ∧
      O1.call a { t.cpu with dmem := d } { t'.cpu with dmem := d' } ∧
      (∀ p, ¬ R p → (d'.get? p).isSome → σ.mem.get? p = none) ∧
      (∀ p, R p ∨ (d'.get? p).isSome → σ'.mem.get? p = d'.get? p) ∧
      (∀ p, ¬ R p → (d'.get? p).isNone → σ'.mem.get? p = σ.mem.get? p)

/-- **The lifting theorem** (to prove; stated): the pool's code and the tasks' contracts give `dispatch`'s contract on
the machine that runs the task's code. `alloc` holds the allocator's entries, the only external functions a task
calls. -/
def DispatchLift (P : PoolModel) (O : Oracle) (O1 : Oracle1) (alloc : Int64 → Prop) (D : Nat) : Prop :=
  ∀ F : TaskFamily, KrakenFrame → OracleLocal O O1 alloc → TaskSpecs O1 F → TileDisjoint F → PoolCode P O D F →
    ConcDispatch P O D F

/-- **Range additivity** (the caller's obligation): the join of the ranges' runs is the result the caller states for
the whole range, `Q`; for a postcondition that is a conjunction over the indices of the range plus a frame, as the
pool tasks' contracts are, it is a lemma per family. -/
def Additive (F : TaskFamily) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m0 m', F.dpre m0 → Joined F m0 m' → Q m0 m'

/-! ## Between dispatches -/

/-- **The main thread's code between dispatches** (to prove; stated): a single-thread contract on the main thread's
view (the shared memory without the pool's bytes) holds on the machine, the workers running alongside: every worker
step keeps the invariant and writes only the pool's bytes, and every worker blocks after finitely many steps unless
woken, so the adversarial scheduler cannot starve the main thread. -/
def LiftSeq (P : PoolModel) (O : Oracle) (O1 : Oracle1) : Prop :=
  ∀ (entry : Int64) (Pre : MachineData → Prop) (Post : MachineData → MachineData → Prop), SpecX O1 entry Pre Post →
    ∀ σ i t d, σ.threads i = some t → t.status = .run → t.pc = entry → P.Inv σ →
      Restrict σ.mem (fun p ↦ ¬ P.uses σ p) d → Pre { t.cpu with dmem := d } →
      CEventually O (fun σ' ↦ ∃ t' d', σ'.threads i = some t' ∧ t'.status = .run ∧ P.Inv σ' ∧
        t'.pc = retOf { t.cpu with dmem := d } ∧ Restrict σ'.mem (fun p ↦ ¬ P.uses σ' p) d' ∧
        Post { t.cpu with dmem := d } { t'.cpu with dmem := d' }) σ

end

end X86.Conc
