module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The threads' scratch

Each thread of the pool keeps a scratch for the NTT's passes between calls: the thread-local
`ntt::scratch::SCRATCH` of `with_scratch`, a `RefCell<Vec<Line>>` (`ScratchAt`). Its lines are a
heap block that the passes grow (`realloc`) and never free while the thread lives. Every worker has
its own, in its own block of thread-local storage (`TlsScratch`).

The older sequential form of a dispatch (`DrainPost`) runs every claim on the dispatcher, so in it the claims grow the dispatcher's scratch, where in the concurrent run each grows its
own worker's. What a scratch holds between passes is no result: a job that uses it names the
workers' scratches, with the runtime's memory they may grow into, as the memory the dispatch leaves
unstated (`ScratchFree`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- Bytes of a thread's `SCRATCH`, the thread-local `RefCell<Vec<Line>>`, with its state byte. -/
def scratchCellBytes : Nat := 40

/-- Bytes of a `Line`, eight words, 64-byte aligned. -/
def lineBytes : Nat := 64

/-- **A thread's scratch at `cell`, its lines' buffer `line`** (an address and a capacity in
lines): the 40 bytes of `SCRATCH` (`.tdata`, the pinned assembly's
`…with_scratch7SCRATCH…VAL`, read at `@DTPOFF` and `@DTPOFF+8`, its state byte at `@DTPOFF+32`)
hold the `RefCell`'s borrow flag `0` (no pass holds it between calls), its `Vec<Line>`'s capacity at
`8`, buffer at `16` and length at `24`, at most the capacity, and the thread-local's state byte at
`32`: `0` (alive) or `1` (initial, as `.tdata` holds it: the first use registers the thread's
destructor, `CxaThreadAtexitSpec`, and sets it to `0`; the destroyed state `2` panics). The buffer
is 64-byte aligned, does not wrap around and is data memory; with capacity `0` it holds nothing, and
its address is not stated (Rust's dangling `0x40`, which `scratchEmpty` holds, is not asked). The cell's 40 bytes, its padding after the state byte included, are data
memory and do not wrap around (the thread's block of thread-local storage holds them whole). -/
def ScratchAt (d : DataMem) (cell : BitVec 64) (line : BitVec 64 × Nat) : Prop :=
  WordAt d cell 8 0 ∧ WordAt d (cell + 8#64) 8 line.2 ∧ WordAt d (cell + 16#64) 8 line.1.toNat ∧
    (∃ len, WordAt d (cell + 24#64) 8 len ∧ len ≤ line.2) ∧
    (∃ s, WordAt d (cell + 32#64) 1 s ∧ (s = 0 ∨ s = 1)) ∧
    line.1.toNat % lineBytes = 0 ∧ NoWrap line.1 (lineBytes * line.2) ∧
    Mapped d line.1 (lineBytes * line.2) ∧ Mapped d cell scratchCellBytes ∧
    NoWrap cell scratchCellBytes

/-- The heap block a scratch's lines occupy, in bytes. -/
def lineBlock (line : BitVec 64 × Nat) : BitVec 64 × Nat := (line.1, lineBytes * line.2)

/-- The scratch a thread starts with, as `.tdata` holds it (the pinned assembly's 40 bytes of
`…with_scratch7SCRATCH…VAL`: borrow flag, capacity and length `0`, buffer the dangling `0x40`, state
byte `1`): no lines. -/
def scratchEmpty : BitVec 64 × Nat := (0x40#64, 0)

/-- The byte `p` is one of a scratch's: its cell's at `cell` or its lines'. -/
def InScratch (cell : BitVec 64) (line : BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  InRange cell scratchCellBytes p ∨ InRange (lineBlock line).1 (lineBlock line).2 p

/-- The `SCRATCH` of the thread whose block of thread-local storage is at `tb`, `off` its
`@DTPOFF`. -/
def scratchCell (tb : BitVec 64) (off : Nat) : BitVec 64 := tb + BitVec.ofNat 64 off

/-- The label of `WORKER_ID`'s offset in its module's block of thread-local storage in the pinned prover:
the shim's `…WORKER_ID…@DTPOFF` operand, which the code adds to `__tls_get_addr`'s result. -/
def workerIdDtpoffLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- A label's address. -/
def addrOf [Kraken.Labels] (l : Label) : BitVec 64 := (Kraken.label! l).toBitVec

/-- The label of `IN_TASK`'s offset in its module's block of thread-local storage in the pinned prover:
the shim's `…IN_TASK…@DTPOFF` operand, which the code adds to `__tls_get_addr`'s result. -/
def inTaskDtpoffLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- **The thread-local words that a worker writes when it starts**, besides its `WORKER_ID`: each its offset's label in the
block of thread-local storage and its size: `IN_TASK`, and `std`'s `ID`, its list of destructors and
`SPAWN_HOOKS`. These are all that the pinned code of a pool worker's thread names (`worker_main`, `thread_start` and their callees), with
`SCRATCH` and `WORKER_ID`. `CURRENT` is not among them: it counts as the runtime's memory (`TCB-runtime.md`, StartBlocks). -/
def startLocals : List (Label × Nat) := [
  (inTaskDtpoffLabel, 1),
  ("_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF", 8),
  ("_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors4list5DTORS@DTPOFF", 32),
  ("_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@DTPOFF", 16)]

/-- **The statics that std's code of a worker's thread can write**: `std`'s counter of thread ids, its key for the destructors,
and the lock (with its spin lock) of the table of the threads' guard pages. The code of a worker writes the counter only if its `CURRENT` is
still `0` at its first wait (`prover-x86v3clmul.s`, 233875), which its start excludes; the key only if it is `0`; the two locks when a thread
ends, not when it starts (`TCB-runtime.md`, STD-SPAWN). No claim may touch them in any case. -/
def startStatics : List (Label × Nat) := [
  ("_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER", 8),
  ("_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS", 16),
  ("_RNvNtNtNtNtNtCs8ZKwes1zzDd_3std3sys3pal4unix14stack_overflow11thread_info9SPIN_LOCK", 8),
  ("_RNvNtNtNtNtNtCs8ZKwes1zzDd_3std3sys3pal4unix14stack_overflow11thread_info4LOCK", 8)]

/-- The functions that the code of the pool's threads calls through the GOT, besides `runtimeSyms`. -/
def threadSyms : List Label :=
  ["__errno_location", "pthread_setspecific", "pthread_self", "pthread_setname_np", "pthread_key_create",
    "pthread_key_delete"]

/-- The `tls_index` of the local-dynamic access to `SPAWN_HOOKS`: the `…SPAWN_HOOKS…@TLSLD` operand. -/
def spawnHooksTlsIndexLabel : Label :=
  "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The `tls_index` of the local-dynamic access to `CURRENT`, the thread's own handle. -/
def currentTlsIndexLabel : Label := "_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT@TLSLD"

/-- The vtable of a worker's closure, and the function at `24` that the new thread calls. -/
def startVtableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.19"
def startCallLabel : Label :=
  "_RNSNvYNCINvNtNtCs8ZKwes1zzDd_3std6thread9lifecycle15spawn_uncheckedNCNCNvCsbEINLP2WzYj_8parallel4pool0s_0uEs_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceuE9call_once6vtableB19_"

/-- The vtable of the closure by which a worker publishes its handle, and the function at `32` that `Once::call` calls. -/
def handleVtableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.11"
def handleClosureLabel : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockNtNtNtBc_6thread6thread6ThreadE10initializeNCINvB1a_11get_or_initNCNvB1a_10try_insert0E0zE0E0CsbEINLP2WzYj_8parallel"

/-- The byte `p` is in one of worker `i`'s thread-local words that its thread writes: its `WORKER_ID`, and, for a worker
of the pool (`0 < i`), the words `startLocals`. -/
def ThreadWord [Kraken.Labels] (tbs : Nat → BitVec 64) (i : Nat) (p : BitVec 64) : Prop :=
  InRange (tbs i + addrOf workerIdDtpoffLabel) 8 p ∨
    (0 < i ∧ ∃ l ∈ startLocals, InRange (tbs i + addrOf l.1) l.2 p)

/-- **The workers' scratches and numbers**: worker `i < T`'s block of thread-local storage is at `tbs i` (the
dispatcher's, worker `0`, is the contracts' `tb`), its `SCRATCH` holds the lines `lines i`, a live
heap block unless empty, no byte is in the scratches of two workers, and no byte of a `SCRATCH`
cell is the runtime's or a byte of its own lines.

The last clause's first half is glibc's: a thread's block of thread-local storage is the loader's,
but once it exists the runtime never writes the module's thread-local data in it while the thread
lives. The pinned prover links its thread-locals into the executable's static TLS block, which
`pthread_create` places with the thread's descriptor in the thread's own stack mapping and copies
`.tdata` into; a module loaded by `dlopen` would instead get a block that `__tls_get_addr` allocates
on the thread's first access, and that block too is handed out to the thread, as `malloc`'s blocks
are, not kept by the runtime. Its second half holds because the lines are a block `malloc` handed
out, which never overlaps the thread's block of thread-local storage that holds the cell.

Then `tbs i` is worker `i`'s true block (`RtState.tls`). Its thread's words (`ThreadWord`) are mapped, not the runtime's
and in no worker's `SCRATCH`, and no byte of the cell or of the words is in a live block. The reasons are
those of the cell: all are in the thread's static TLS block, which is no block that the allocator handed out. A pool
worker writes the words at its start, which can be during a later dispatch. That the cells and the words are apart from the GOT slots is `CellsGot`, not said here. -/
def TlsScratch [Kraken.Labels] (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∀ i < T, ScratchAt d (scratchCell (tbs i) off) (lines i) ∧
    (0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) ∧
    (∀ j < T, i ≠ j → ∀ p, InScratch (scratchCell (tbs i) off) (lines i) p →
      ¬ InScratch (scratchCell (tbs j) off) (lines j) p) ∧
    (∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p →
      ¬ σ.own p ∧ ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
    σ.tls i = tbs i ∧
    (∀ p, ThreadWord tbs i p →
      (d.get? p).isSome ∧ ¬ σ.own p ∧
        ∀ j < T, ¬ InRange (scratchCell (tbs j) off) scratchCellBytes p) ∧
    ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p ∨ ThreadWord tbs i p →
      ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p

/-- **The `SCRATCH` cells and the threads' words of `T` workers are apart from the runtime's GOT slots**: worker `i`'s block
of thread-local storage at `tbs i`, `SCRATCH` at its `@DTPOFF` `off`, its thread's words `ThreadWord`. A pass writes its cell, a
worker its words, and the code calls through the slots. It is a condition on addresses alone: no dispatch moves a cell or a word,
so it holds at every dispatch on the same blocks once it holds at one. -/
def CellsGot [Kraken.Labels] (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) : Prop :=
  ∀ i < T, GotApart (scratchCell (tbs i) off) scratchCellBytes ∧ ∀ p, ThreadWord tbs i p → GotApart p 1

/-- **What the workers' scratches may change in a dispatch**: their cells and lines, and the
memory the runtime owns or that is unmapped, from which a pass regrows its lines. -/
def ScratchFree (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) (p : BitVec 64) : Prop :=
  (∃ i < T, InScratch (scratchCell (tbs i) off) (lines i) p) ∨ σ.own p ∨ (d.get? p).isNone

/-! ## `RandomState::new`'s thread-local `KEYS` -/

/-- `KEYS`'s offset in its module's block of thread-local storage (a `Cell<(u64, u64)>` with its
state byte, 24 bytes, in the pinned prover): the `…KEYS…@DTPOFF` operand. -/
def keysDtpoffLabel : Label :=
  "_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

end

end ProverAsm.Runtime
