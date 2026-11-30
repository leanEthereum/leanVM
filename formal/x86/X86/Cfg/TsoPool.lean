module

public import X86.Cfg.TsoOracle

/-!
# The pool of commit 3d9e9a750d under the ownership discipline

The rewritten `stable_parallel` pool (7 functions, 310 instructions, no std): `dispatch` (the dispatchers' 3-state
futex lock, the one-time spawn, publishing, the wait and the drain inlined), `worker_main`, `os::spawn::start`,
`no_task`. Its externals are `pthread_attr_init`, `pthread_attr_setstacksize` (2 MiB), `pthread_create` (never
joined), `pthread_attr_destroy` and `syscall(SYS_futex = 202, word, op, ...)` with op `0x80` (wait on the expected
value, no timeout) and `0x81` (wake `INT_MAX`); no allocator, no `__errno_location`. The pool is the static
`POOL` (`poolLayout`; the prototype's `ConcPool.poolOffsets` is the old pool's), and `IN_TASK` a byte of each
thread's TLS at `%fs`.

**Ownership of its bytes** (`TsoOwn.Ghost`), by phase, which the pool's proof carries in its invariant:
* `lock`, `published`, `running`, `counter`, `panic`, `started`: `shared` always. They are written by locked
  instructions (`lock cmpxchg`, `xchg`, `lock xadd`, `lock inc`/`dec`) or atomic `mov` stores, and read by plain
  loads; futex words are read by the kernel at the wait.
* `job` (the `UnsafeCell`): the dispatcher's while it holds the lock and `running` is 0 (it writes the job plainly);
  released to `ro` at the locked instruction or futex wake that publishes the generation; while `ro` the workers read
  it plainly; the last worker's `lock dec running` makes it `shared` (`Movable`), and the dispatcher acquires it at
  the futex wait or locked instruction where it sees `running` 0.
* A task's range outputs: the claiming worker's from the `lock xadd` on `counter` that claims the range to its
  `lock dec running`; the shared inputs `ro` during the dispatch.
* Each thread's `IN_TASK` byte and its stack: its own.

Its locked instructions (`lock cmpxchg`, `xchg`, `lock xadd`, `lock inc`, `lock dec`) are `instrLocked`, their
destinations `opMemDst`.
-/

namespace X86.Conc

@[expose] public section

/-- Offsets of the pool's fields in the static `POOL` in this build: the job (function, data, task count, thread
count) at `0x00..0x20`, `counter`, `panic`, the dispatchers' futex lock, `published`, `sleeping`, `running`,
`started`. -/
def poolLayout : List (String × Nat × Nat) :=
  [("job", 0x00, 0x20), ("counter", 0x20, 8), ("panic", 0x28, 8), ("lock", 0x30, 4), ("published", 0x34, 4),
    ("sleeping", 0x38, 4), ("running", 0x3c, 4), ("started", 0x40, 1)]

/-- The bytes of the field `f` of the pool at `pool`. -/
def poolField (pool : BitVec 64) (f : String) (p : BitVec 64) : Prop :=
  ∃ o n : Nat, (f, o, n) ∈ poolLayout ∧ InRange (pool + BitVec.ofNat 64 o) n p

/-- **The pool's bytes' owners while no dispatch runs** (`dispatcher` the thread about to dispatch): the job its,
every other field shared. -/
def poolIdleOwn (pool : BitVec 64) (dispatcher : Nat) (g : Ghost) : Prop :=
  (∀ p, poolField pool "job" p → g.own p = .thread dispatcher) ∧
  ∀ f p, f ≠ "job" → poolField pool f p → g.own p = .shared


/-- **The start of the machine**: only the main thread, at `entry`, and the pool's static zero outside the job (no
worker started, the lock free, nothing published, sleeping or running). The job's initial words are `&no_task`, null,
0 and 1, which no thread reads before the first publish. -/
def PoolInit (entry : Int64) (pool : BitVec 64) (σ : CState) : Prop :=
  (∃ t, σ.threads 0 = some t ∧ t.status = .run ∧ t.pc = entry) ∧ (∀ j, j ≠ 0 → σ.threads j = none) ∧
    ∀ f p, f ≠ "job" → poolField pool f p → σ.mem[p]? = some 0

end

end X86.Conc
