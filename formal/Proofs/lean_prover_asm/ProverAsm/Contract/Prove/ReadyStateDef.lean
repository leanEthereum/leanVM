module

public import ProverAsm.Contract.Prove.LoadedImage
public import ProverAsm.Runtime.X64.PoolInitReady
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# The mutable state between two calls: its definition

A legal call is the process's first one, or one that starts after an earlier call returned. The statics are not the same for both: the first call finds them as the file holds them,
and a later one finds the pool, `TOPOLOGY` and `TABLES` as an earlier call left them.

- `ReadyState`: the statics at a legal call, each cold or as a call leaves it. `M` is the memory that they hold.
- `PoolStatics`: the statics that the pool's threads write (`startStatics`). They are writable objects of the image, so they have their own part of `ReadyState` and are not in `M`.
- `MemSafe`: `M` is off the runtime's memory, the GOT slots and the image.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

@[expose] public section

/-- **The writable statics whose values a call reads**, with their sizes. -/
def readyStatics : List (Label × Nat) :=
  [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8), (spawnMinLabel, 8), (minStackDlsymLabel, 8),
    (envLockLabel, 12), (hrkDevice, 8), (hrkAvail, 1), (hrkInsecure, 1), (gPowTablesLabel, 56)]

variable [Kraken.Labels]

/-! ## The state -/

/-- **The dispatcher's thread-locals**, the byte `p` of them: `SCRATCH`, `WORKER_ID` at `cell`, `IN_TASK` and
`SPAWN_HOOKS`. -/
def OwnThread (tb cell : BitVec 64) (off : Nat) (p : BitVec 64) : Prop :=
  InRange (scratchCell tb off) scratchCellBytes p ∨ InRange cell 8 p ∨
    InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRange (spawnHooksCell tb) 16 p

/-- **The pool before its first use**: `POOL` is not set up, std's statics are usable, the dispatcher's number is `0`,
no worker's thread exists, and the dispatcher's `SCRATCH` holds a line in `M` that is none of `TABLES`' buffers, or none. -/
structure PoolCold (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop where
  once : PoolUninit d
  std : StdUsable tb d
  worker : ProverAsm.Runtime.WordAt d cell 8 0
  threads : ∀ i, 0 < i → σ.tls i = 0
  scratch : ∃ line, TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) d ∧
    ∀ p, InRange (lineBlock line).1 (lineBlock line).2 p → M p ∧ ¬ InRegions (gPowBlocks d) p

/-- The byte `p` is in one of the statics that the code of the pool's threads can write. -/
def StartStatic (p : BitVec 64) : Prop := ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 p

/-- **The threads' own part of what they write between two dispatches**: each worker's record, the thread-locals that
its start writes, and its `WORKER_ID`. -/
def LateOwn (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  (∃ i, 0 < i ∧ i < T ∧
      (InRange (σ.thr i) threadBytes p ∨ ∃ l ∈ startLocals, InRange (tbs i + addrOf l.1) l.2 p)) ∨
    ∃ i, 0 < i ∧ i < T ∧ InRange (tbs i + addrOf workerIdDtpoffLabel) 8 p

/-- **The statics of the pool's threads** (`startStatics`), in the memory `d` with the runtime at `σ`. By label:

- `ThreadId::new`'s `COUNTER`, 8 bytes: the last thread id given. Each spawn takes one, so the pool's setup writes it.
- the thread-local destructors' key `enable::DTORS`, 16 bytes: a thread writes it at its start if it is `0`.
- `SPIN_LOCK` and `LOCK` of the table of the guard pages, 8 bytes each: a thread takes and gives them back when it ends.

**Who writes them, and when**: before the pool's setup only the calling thread. After it, with two threads or more, a
worker too, at any time, also between two calls (`LateMem`, `lateMem_iff`). So no value is stated. What holds at each
time is that they are data memory, off the runtime's memory and the live blocks. -/
structure PoolStatics (σ : RtState) (d : DataMem) : Prop where
  mapped : ∀ l ∈ startStatics, Mapped d (addrOf l.1) l.2
  noWrap : ∀ l ∈ startStatics, NoWrap (addrOf l.1) l.2
  off : ∀ p, StartStatic p → ¬ σ.own p ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p

/-- **Where the pool and its threads are, beside `PoolReady`**, with two threads or more. Each clause compares places that the pool's setup fixed, or that
the allocator handed out while the others were live; the runtime's contracts say it at the setup, a dispatch keeps it (`PoolPlaces.of_dispatchRt`), and
`PoolReady` alone does not give it (a scratch's lines could be the `Pool` itself).

- `start`: what a worker's start writes is off every worker's `WORKER_ID`;
- `lines`: no scratch's line is in the pool's memory or in a thread's record;
- `cells`: a worker's `SCRATCH` cell is none of the program's bytes that a dispatch or a start names (`PoolProg`: the statics, `IN_TASK`). -/
structure PoolPlaces (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop where
  start : StartApart σ T sc.tbs
  lines : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
    ¬ PoolMem pool wp T d q ∧ ∀ j, 0 < j → j < T → ¬ InRange (σ.thr j) threadBytes q
  cells : ∀ i, 0 < i → i < T → ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ PoolProg (sc.tbs 0) cell q

/-- **What this state reads and no dispatch writes**: `TABLES`' buffers, the statics whose values a call reads, the dispatcher's `SPAWN_HOOKS`. -/
def Still (tb : BitVec 64) (d : DataMem) (p : BitVec 64) : Prop :=
  InRegions (gPowBlocks d) p ∨ (∃ l ∈ readyStatics, InRange (addrOf l.1) l.2 p) ∨ InRange (spawnHooksCell tb) 16 p

/-- **The pool between two dispatches**: `PoolReady`, `PoolPlaces`, and all that its threads can write or keep is in `M`, but for the
statics of `PoolStatics`, and off what no dispatch writes (`Still`). -/
def PoolWarm (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d ∧
    (2 ≤ T → PoolPlaces σ T pool wp cell sc d) ∧ ∀ p, PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨
      (∃ i < T, ThreadWord sc.tbs i p) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs p → M p ∧ ¬ Still tb d p

/-- **The statics at a legal call**, in the memory `d` with the runtime at `σ`, the memory that they hold in `M`:

- `topology`: `TOPOLOGY` not detected, or detected with a number of threads below `2 ^ 64`;
- `pool`: the pool before its first use, or between two dispatches;
- `starts`: the statics that the pool's threads write, which are not in `M`;
- `tables`, `tablesMem`: `g_pow`'s `TABLES` not built, or built with its buffers live and in `M`;
- `panic`, `env`, `random`, `inTask`: no thread panics, std's lock of the environment is free, the statics of
  `hashmap_random_keys` are usable, and the dispatcher is in no task. -/
structure ReadyState (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (d : DataMem) : Prop where
  topology : ProverAsm.Runtime.WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 ∨
    ∃ T < 2 ^ 64, TopologyAt T d
  pool : PoolCold σ tb cell off M d ∨ PoolWarm σ tb cell off M d
  starts : PoolStatics σ d
  tables : GPowTablesAt σ d
  tablesMem : ∀ p, InRegions (gPowBlocks d) p → M p
  panic : NoPanic d
  env : ProverAsm.Runtime.WordAt d (addrOf envLockLabel) 4 0
  random : RandomStatics d
  inTask : ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0
  thread : ∀ p, OwnThread tb cell off p → M p

/-- **The statics' memory is the program's**: none of it is the runtime's, a GOT slot's or the image's. -/
def MemSafe (I : Image) (σ : RtState) (M : BitVec 64 → Prop) : Prop :=
  ∀ p, M p → ¬ σ.own p ∧ GotApart p 1 ∧ ¬ InRegions (I.fixed ++ I.writable) p

end

end ProverAsm.Contract.Prove.EntryImage
