module

public import X86.Basic

/-!
# A multithreaded machine over Kraken's single-thread step (design prototype)

`conc-design.md` (the scratchpad of the session that wrote it) explains the design; this module is its trusted part:
the state and the step relation the multithreaded end statement is to be about.

**The state** (`CState`): one shared data memory, threads by number, and the C library's allocator state (the live
blocks, which only the C library reads or writes). A thread (`Thread`) is Kraken's `MachineData` for its registers,
flags and DF (the `dmem` it carries is ignored: memory is shared; its `%fs` base, `Thread.fs`, is the register file's
`fsBase`, which Kraken's `%fs:` addresses add and no instruction writes), its program counter, its run state (running,
blocked in `FUTEX_WAIT` on a word, exited, or aborted: the thread ended the process because an allocation request or
a thread's creation failed, **Abort**, an outcome of the oracle), and its budget of spurious futex wake-ups. As in the
single-thread machine, Abort satisfies every goal: a goal `Q` is read `Q σ ∨ Aborted σ`.

**The step** (`cstep`): the scheduler is adversarial. Some thread must be able to run (a state where every thread is
blocked is a deadlock, a fault), and whichever running thread runs, every outcome of its step must satisfy the goal.
A thread's step is one instruction, Kraken's `step1` on its registers over the shared memory, or, at the entry of a
function of the C library or the kernel, one atomic step of the oracle (`Oracle`): CompCert's external calls. The
oracle is the semantics' parameter, so its contracts are assumptions about libc and Linux that are satisfiable by
construction, unlike a `Spec` hypothesis about the trap the program has at such a label (`ConcVacuity`).

`CEventually O Q σ` (Kraken's `Eventually` over `cstep`): under every schedule the machine inevitably reaches `Q`,
without a fault. Quantifying over every schedule, not only fair ones, is stronger than a fairness assumption; the pool
admits it because every busy wait in it is bounded (`SPIN_LIMIT`, the mutex's 100 spins) and then blocks on a futex.

**The memory model** is sequential consistency at instruction granularity. x86-TSO executions of this program are
SC executions by the reduction of Cohen and Schirmer (ITP 2010) under its ownership discipline, which the pool's
proof establishes as an invariant: racing accesses are lock-prefixed or `xchg`, or aligned plain loads and stores of
at most 8 bytes, and between a plain store to shared memory and a racing load there is a locked instruction.
-/

namespace X86.Conc

@[expose] public section

/-- A thread's run state. -/
inductive Status where
  | run
  /-- Blocked in `FUTEX_WAIT` on the 4-byte word at the address. -/
  | futexWait (addr : BitVec 64)
  | exited
  /-- The thread ended the process in **Abort**: an allocation request or a thread's creation failed (the binary's
  immediate-abort handling, or its panic, which aborts). A state with an aborted thread satisfies every goal
  (`Aborted`), as Abort does in the single-thread machine. -/
  | aborted

/-- A thread: its registers (the `%fs` base among them), flags and DF (Kraken's; the `dmem` field is ignored), its
program counter, its run state, and how many spurious futex wake-ups it may still see (`spur`: the kernel's, which only
the oracle reads or changes; a statement quantifying over it covers every run with finitely many per thread). -/
structure Thread where
  cpu : MachineData
  pc : Int64
  status : Status
  spur : Nat

/-- A thread's `%fs` base: its register file's, which Kraken's `%fs:` addresses use. -/
def Thread.fs (t : Thread) : BitVec 64 := t.cpu.regs.fsBase.toBitVec

/-- The machine: the shared data memory, the threads by number, and the C library's live blocks with their sizes. -/
structure CState where
  mem : DataMem
  threads : Nat → Option Thread
  live : BitVec 64 → Option Nat

/-- A thread as Kraken runs it: its registers over the shared memory. -/
def Thread.view (t : Thread) (mem : DataMem) : MachineState := ⟨{ t.cpu with dmem := mem }, t.pc⟩

/-- The threads with thread `i` replaced. -/
def setThread (ts : Nat → Option Thread) (i : Nat) (t : Thread) : Nat → Option Thread :=
  fun j ↦ if j = i then some t else ts j

/-- The machine after thread `i`, which was `t`, ran to the Kraken state `s'`: its registers and program counter are
`s'`'s, the shared memory `s'`'s memory. -/
def CState.after (σ : CState) (i : Nat) (t : Thread) (s' : MachineState) : CState :=
  { σ with mem := s'.data.dmem, threads := setThread σ.threads i { t with cpu := s'.data, pc := s'.pc } }

/-- **The C library and the kernel**, the semantics' parameter: `isExt a` when `a` is the entry of an external
function (`malloc`, `free`, `syscall`, `pthread_create`, ...; its trap in the program), and `call a i σ σ'` the
outcomes of thread `i` calling it with the return address at its RSP, each one atomic step: a return (the program
counter at the return address, RSP 8 above), a block (`futexWait`), a wake-up of other threads, a new thread. A call
with no outcome (outside its precondition) is a fault. -/
structure Oracle where
  isExt : Int64 → Prop
  call : Int64 → Nat → CState → CState → Prop

/-- Thread `i` can run. -/
def Enabled (σ : CState) (i : Nat) : Prop := ∃ t, σ.threads i = some t ∧ t.status = .run

/-- **Abort**: a thread ended the process, an allocation request or a thread's creation failed. A goal `Q` is read
`Q σ ∨ Aborted σ`, as `Eventually stepX p s` reads "every run reaches `p` or aborts" in the single-thread machine. -/
def Aborted (σ : CState) : Prop := ∃ i t, σ.threads i = some t ∧ t.status = .aborted

/-! ## Steps -/

/-- What every outcome of an effect satisfies, weakened. -/
theorem Effects.All_imp {e : Effects} {P Q : MachineState → Prop} (h : e.All P) (k : ∀ s, P s → Q s) : e.All Q := by
  induction e with
  | done a => exact k a h
  | undefined ret ih => exact fun v ↦ ih v (h v)
  | require_read_access _ ok ih => exact ih () h
  | require_write_access _ ok ih => exact ih () h
  | require_exec_access _ ok ih => exact ih () h
  | _ => exact h

/-- Kraken's step, its goal weakened. -/
theorem step1_imp [Layout] [Labels] {e : Executable} {s : MachineState} {P Q : MachineState → Prop}
    (h : step1 e s P) (k : ∀ s, P s → Q s) : step1 e s Q :=
  Effects.All_imp h k

/-! ## One thread: Kraken's semantics -/

/-- Thread 0 is `t`, running, and there is no other. -/
def Single (σ : CState) (t : Thread) : Prop :=
  σ.threads 0 = some t ∧ t.status = .run ∧ ∀ j, j ≠ 0 → σ.threads j = none

/-- An oracle with no external function. -/
def Oracle.none : Oracle := ⟨fun _ ↦ False, fun _ _ _ _ ↦ False⟩

theorem single_after {σ : CState} {t : Thread} (h : Single σ t) (s' : MachineState) :
    Single (σ.after 0 t s') { t with cpu := s'.data, pc := s'.pc } := by
  refine ⟨by simp [CState.after, setThread], h.2.1, fun j hj ↦ ?_⟩
  simp only [CState.after, setThread, hj, ↓reduceIte]
  exact h.2.2 j hj

theorem view_after {σ : CState} {t : Thread} (s' : MachineState) :
    ({ t with cpu := s'.data, pc := s'.pc } : Thread).view (σ.after 0 t s').mem = s' := rfl

variable [Host]

/-- **One step of thread `i`**, every outcome in `P`: at an external function's entry, the oracle's outcomes (at
least one); elsewhere Kraken's instruction step on the thread's registers over the shared memory. -/
def threadStep (O : Oracle) (σ : CState) (i : Nat) (P : CState → Prop) : Prop :=
  ∀ t, σ.threads i = some t → t.status = .run →
    (O.isExt t.pc → (∃ σ', O.call t.pc i σ σ') ∧ ∀ σ', O.call t.pc i σ σ' → P σ') ∧
    (¬ O.isExt t.pc → step1 Host.exe (t.view σ.mem) fun s' ↦ P (σ.after i t s'))

/-- **One step of the machine**, the scheduler adversarial: some thread can run, and whichever does, every outcome is
in `P`. -/
def cstep (O : Oracle) (σ : CState) (P : CState → Prop) : Prop :=
  (∃ i, Enabled σ i) ∧ ∀ i, Enabled σ i → threadStep O σ i P

/-- Under every schedule the machine inevitably reaches `Q`, with no fault on the way. -/
abbrev CEventually (O : Oracle) (Q : CState → Prop) (σ : CState) : Prop := Eventually (cstep O) Q σ

/-- **One thread with no external function is Kraken's machine**: what inevitably reaches `post` in Kraken's
semantics inevitably reaches it as the only thread of the multithreaded machine, under every schedule. -/
theorem ceventually_of_single {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) post s) :
    ∀ σ t, Single σ t → t.view σ.mem = s →
      CEventually Oracle.none (fun σ' ↦ ∃ t', Single σ' t' ∧ post (t'.view σ'.mem)) σ := by
  induction h with
  | done s hp =>
    intro σ t hs hv
    exact .done _ ⟨t, hs, hv ▸ hp⟩
  | step s mid hstep _ ih =>
    intro σ t hs hv
    refine .step σ (fun σ' ↦ ∃ t', Single σ' t' ∧ mid (t'.view σ'.mem)) ⟨⟨0, t, hs.1, hs.2.1⟩, ?_⟩ ?_
    · intro i ⟨ti, hti, _⟩ t' ht' _
      have hi : i = 0 := Classical.byContradiction fun hne ↦ by rw [hs.2.2 i hne] at hti; cases hti
      subst hi
      rw [hs.1] at ht'
      obtain rfl := Option.some.inj ht'
      refine ⟨fun hx ↦ hx.elim, fun _ ↦ ?_⟩
      rw [hv]
      exact step1_imp hstep fun s' hm ↦ ⟨_, single_after hs s', by rw [view_after]; exact hm⟩
    · rintro σ' ⟨t', hs', hm⟩
      exact ih _ hm σ' t' hs' rfl

end

end X86.Conc
