module

public import X86.Cfg.EndStatement
public import X86.Cfg.EndConc
public import X86.Cfg.TsoState

/-!
# The end statement over the multithreaded binary

What the proofs about `fv_entry` are to conclude for every thread count: `X86.End.EndStatement`'s target, arguments,
result and allocator, run on the x86-TSO machine (`TsoState`: threads with store buffers over one memory, the
scheduler and the flushes adversarial) with the C library and the kernel as the oracle `endOracle` (`EndConc`). Its
trusted text is this file, `EndStatement`'s, `ConcState`, `TsoState` and `EndConc`.

**The statement** (`EndStatementMT`). From every machine whose only thread, thread 0, is at `leanvm_fv_prove`'s entry
with no buffered store, whose registers over the memory (`tdata`) satisfy `EndStatement`'s precondition (`Pre`, with a
thread count of at most `2^32`, `dispatch`'s bound), whose allocator registry is the one the allocator model encodes,
and whose `errno` bytes are apart from everything the program uses (`ErrnoApart`), under every schedule and every
order of flushes, the machine reaches a state where a thread has aborted (an allocation request or a thread's
creation failed: the binary's abort ends the process), or thread 0 has returned (pc at the return address, RSP 8 above)
and its view of memory (memory with its own store buffer applied) satisfies `PostMT`: `EndStatement`'s result, the
callee-saved registers and DF kept, every byte of data memory unchanged outside the output buffer, the stack window,
the registry, the pool's state (`POOL`, which a multithreaded dispatch writes) and thread 0's `errno`; and the other
threads are done (`Quiet`): from then on, while thread 0 executes nothing (its buffered stores may still reach
memory), whatever the other threads do and whenever any buffer flushes, no thread aborts, the other threads never
fault, and their moves never change a byte that was data memory at the entry, outside `POOL`.

**Its parameters**, any values meeting `ConcEnv`: a new thread's usable stack `stk` (at least `poolStackBytes`; glibc
gives the pool's threads 2 MiB, less the guard page and the thread's descriptor and TLS), the static TLS image `img` a
new thread's block holds (`IN_TASK`'s byte inside it), and `errno`'s place in a thread's TLS block (`errno fs`: bytes
below the `%fs` base `fs`, not `IN_TASK`'s). For this binary, dynamically linked, glibc's `errno` lies in
`libc.so`'s TLS block, below the executable's, with malloc's per-thread state beside it: the faithful instance is
`errno := ∅`, glibc's `errno` being libc's state outside data memory as in the single-thread statement (`Alloc`), and
a nonempty `errno` tests the parameter only. Each thread's budget of spurious futex wake-ups is any (thread 0's by the
quantifier over its state, a new thread's by the oracle): the statement covers every run in which each thread sees
finitely many, the pool's wait loops re-checking their condition after each.

**The assumptions** (`AssumptionsMT`, hypotheses): `EndStatement.Assumptions` without `Alloc.Libc`, which the oracle
replaces: the allocator model's stack within `allocStackBytes`, its blocks below `2^47` and above the null page, its
registry nonempty and above the null page. The oracle's own terms are assumptions about glibc and Linux, stated in
`EndConc`: atomic calls, the frame of each call, fresh stacks and TLS blocks for new threads, the futex semantics with
spurious wake-ups.

**Satisfiable**: `X86.Pilot.MTGate.mt_hyps` builds, in a host of the program, the assumptions, the parameters and a
machine meeting every hypothesis, for any input of at most `2^32` bytes and capacity up to `2^32`, with a thread count
of 2 (`dispatch` spawns a worker) and a nonempty `errno` (the parameter exercised, not this binary's layout).

**Not proved.** The statement is a `Prop`. Its proof is to compose the single-thread program theorems (on thread 0's
view, the workers parked) with the pool's concurrent proof (`ConcLiftR.dispatchLiftR` at each `dispatch` call, its
obligation for the ingested pool code) and the reduction from x86-TSO (`TsoRed3.tsoReduction3`), then carry the
reduction's goal (a coupled SC replay through `GoalMT`) to `GoalMT` on the TSO state.
-/

namespace X86.EndMT

open X86 X86.Conc X86.End X86.AllocModel

@[expose] public section

section

variable [Host] [AllocModel]

/-- **The oracle's parameters**: a new thread's usable stack at least `poolStackBytes`; `IN_TASK`'s byte inside the TLS
image, below the `%fs` base; `errno` inside a thread's TLS block, apart from `IN_TASK`'s byte. -/
structure ConcEnv (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) : Prop where
  stk : poolStackBytes ≤ stk
  inTask : -(img.length : Int) ≤ (Labels.tpoff inTaskLabel).toInt ∧ (Labels.tpoff inTaskLabel).toInt < 0
  errnoTls : ∀ fs p, errno fs p → InRange (fs - BitVec.ofNat 64 img.length) img.length p ∧ img.length ≤ fs.toNat
  errnoInTask : ∀ fs p, errno fs p → p ≠ fs + (Labels.tpoff inTaskLabel).toBitVec

/-- **Thread 0's `errno` bytes** at the entry `m` (machine `σ`): data memory, apart from the stack window, the
registry, the three buffers, the image, the pool's statics and every live block. -/
def ErrnoApart (T : Target) (errno : BitVec 64 → BitVec 64 → Prop) (σ : CState) (m : MachineData) : Prop :=
  ∀ p, errno m.regs.fsBase.toBitVec p → (σ.mem[p]?).isSome ∧ ¬ InRange (stackWin stackBytes m) (stackBytes + 8) p ∧
    ¬ InRange base size p ∧ ¬ InRange (outOf m) (capOf m) p ∧ ¬ InRange (reg m .rdi) T.guestBytes.length p ∧
    ¬ InRange (reg m .rdx) (reg m .rcx).toNat p ∧ T.image.All (fun l ds _ => ¬ InRange (Labels.label l).toBitVec
      (usizes ds) p) ∧ (∀ a k, (a, k) ∈ staticsOf m → ¬ InRange a k p) ∧ ∀ q n, σ.live q = some n → ¬ InRange q n p

/-- **The precondition** on thread `t` of `σ` at the entry: `EndStatement`'s `Pre` on its registers over the memory,
a thread count of at most `2^32` (`dispatch` stores the count less one as a `u32`, `running`), the registry the one the
allocator model encodes, thread 0's `errno` apart, and the return address outside the program (`leanvm_fv_prove` is
called from outside the verified code: no directive is there, so a step there changes nothing). -/
structure PreMT (T : Target) (errno : BitVec 64 → BitVec 64 → Prop) (σ : CState) (t : Thread) : Prop where
  pre : Pre T stackBytes (tdata t σ.mem)
  threads : numThreads (tdata t σ.mem) ≤ 2 ^ 32
  live : ∀ q, AllocModel.live σ.mem q = σ.live q
  errno : ErrnoApart T errno σ (tdata t σ.mem)
  ret : Host.exe.directivesAtAddress (retOf (tdata t σ.mem)) = []

/-- **The postcondition**, from the entry `m` to thread 0's view `m'` at its return: `EndStatement`'s result, the
callee-saved registers and DF kept, every byte of data memory unchanged outside the output buffer, the stack window,
the registry, `POOL` and thread 0's `errno`. -/
def PostMT (T : Target) (errno : BitVec 64 → BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  Result T m m' ∧ Saved m m' ∧ KeptOutside m.dmem m'.dmem
    (fun p ↦ Changes stackBytes m p ∨ InRange poolAddr 72 p ∨ errno m.regs.fsBase.toBitVec p)

/-- **The other threads are done** at `τ`: some set of states holding `τ`, none with an aborted thread, is kept by
thread 0's flushes and by every enabled move of a thread other than 0, which has an outcome (no fault) and changes no
byte of `keep`. Thread 0's own steps are not among the moves: it has returned, and what runs next is its caller's. -/
def Quiet (O : Oracle) (keep : BitVec 64 → Prop) (τ : TState) : Prop :=
  ∃ I : TState → Prop, I τ ∧ ∀ τ', I τ' → ¬ Aborted τ'.c ∧
    (enabled O τ' (Move.flush 0) → move O τ' (Move.flush 0) I) ∧
    ∀ i, i ≠ 0 → ∀ mv ∈ [Move.exec i, Move.flush i], enabled O τ' mv →
      move O τ' mv fun τ'' ↦ I τ'' ∧ ∀ p, keep p → τ''.c.mem[p]? = τ'.c.mem[p]?

/-- **The goal** from the entry `σ`, thread 0 `t`, on the machine with oracle `O`: a thread aborted, or thread 0
returned with `PostMT` on its view and the other threads done (`Quiet`): while thread 0 executes nothing, their moves
never change a byte that was data memory at the entry outside `POOL`, and no thread aborts. -/
def GoalMT (T : Target) (O : Oracle) (errno : BitVec 64 → BitVec 64 → Prop) (σ : CState) (t : Thread)
    (τ : TState) : Prop :=
  Aborted τ.c ∨ ∃ t', τ.c.threads 0 = some t' ∧ t'.pc = retOf (tdata t σ.mem) ∧ rspOf t'.cpu = rspOf t.cpu + 8#64 ∧
    PostMT T errno (tdata t σ.mem) (tdata t' (τ.view 0)) ∧
    Quiet O (fun p ↦ (σ.mem[p]?).isSome ∧ ¬ InRange poolAddr 72 p) τ

/-- **What the multithreaded statement assumes**: `X86.End.Assumptions` without libc's single-thread contracts. -/
structure AssumptionsMT : Prop where
  allocStack : AllocModel.stack ≤ allocStackBytes
  liveLow : ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 47
  liveHi : ∀ d p n, AllocModel.live d p = some n → 4096 ≤ p.toNat
  regSize : 0 < AllocModel.size
  baseLo : 4096 ≤ AllocModel.base.toNat

/-- **The end statement over the multithreaded binary**: under the assumptions, for every value of the oracle's
parameters and every machine with thread 0 alone at `entry` meeting the precondition, every schedule of the x86-TSO
machine with the binary's oracle reaches the goal. -/
def EndStatementMT (T : Target) (entry : Int64) : Prop :=
  AssumptionsMT → ∀ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop), ConcEnv stk img errno →
    ∀ (σ : CState) (t : Thread), Single σ t → t.pc = entry → PreMT T errno σ t →
      TEventually (endOracle stk img errno AllocModel.stack)
        (GoalMT T (endOracle stk img errno AllocModel.stack) errno σ t) σ.toT

end

end

end X86.EndMT
