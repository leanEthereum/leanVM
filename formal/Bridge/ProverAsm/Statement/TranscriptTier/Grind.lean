module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverAsm.Statement.Commit.X64
public import Spec.Prover.Run

/-!
# The grind's contracts in the pinned prover

`ProverState::grind(ps)` (RDI) with `FiatShamirState::grind` inlined. Its one caller passes
`QUERY_GRINDING_BITS`, and rustc propagated it: the code grinds `Whir.queryGrindingBits` (`17`) bits and
reads no second argument. It returns `Result<(), GrindFailed>` in AL: `0` for `Ok`, `1` for
`GrindFailed`.

The code copies the state, absorbs a zero nonce with `DS_POW_NONCE` into the copy (calling `duplex`
on a full queue), and searches the `GRIND_TRIES / 64` batches of 64 nonces in `1024` windows of
`512` batches. For each window it runs `parallel::find_first(512, |i| batch(w + i).is_some())`,
inlined: it checks that the thread runs no pool task (`IN_TASK`, a thread-local byte), then
with one thread (`TOPOLOGY`'s count below `2`) scans the batches itself, and otherwise locks the
pool's dispatch, publishes the job (the closure's environment on its own frame, its vtable
`grindVtableLabel`, `512` tasks), wakes the parked workers (`syscall`, a futex wake), calls
`parallel::drain`, waits for the joined workers, takes the panic payload (none, else
`resume_unwind`) and unlocks. A batch's nonce is `keccak256::lanes::first_nonce`'s
(`Keccak.FirstNonceSpec`). On a found nonce it absorbs it into the state (calling `duplex` on a full
queue), permutes (`duplex`), keeps the challenge as the ground one and sends the nonce as a scalar
(growing the proof by `do_reserve_and_handle`).

The pool's trampoline is the closure's `Fn::call` (`grindClaimSym`), called with the environment
and a range of tasks (RDI, RSI, RDX): it scans its tasks in order, stops at one at or past the
shared word `best` or at its first batch that holds a passing nonce, which it takes into `best` by
an atomic minimum (`findScan`; `GrindClaimSpec`). Its precondition has the shape of the pool's
`ClaimPre`: the job's invariant `GrindInv` (the environment, the tables, `best` mapped) and a stack
apart from the job's bytes `GrindJ`. Its `FnOnce::call_once` shim is the vtable's other slot,
which `drain` does not call.

The post-state is the specification's search on the state's sponge: `findNonceM` finds the nonce
the state then binds (`absorbNonce`) and sends. The model's `ProverState.grind` and the site lemma
`grindPool_findNonceM` (`ProverAsm/Runtime/Sites/Commit/Grind.lean`) are its proof's route: the
pool's search over windows is `grindNonce`, which `grindNonce_eq` proves `findNonceM`.

The grind's preconditions on the runtime's shared state: no panic so far (`GLOBAL_PANIC_COUNT`'s
count zero, so `is_zero_slow_path` is not called), the topology set up, and with two threads or
more the pool set up between two dispatches (`PoolAt`: its locks free, so `lock_contended` is not
called). The thread-local `IN_TASK` byte is reached by a local-dynamic TLS access
(`IN_TASK@TLSLD`, `__tls_get_addr`, `IN_TASK@DTPOFF`): the `tls_index` the access names is at the
address of the label `inTaskTlsIndexLabel`, and the byte's offset in the thread's block is the address
of the label `inTaskDtpoffLabel`, the host's relocations of the two operands. Kraken's pin does not
ingest `grind`, so `GrindCorrect` takes its placement as a parameter.
-/

@[expose] public section

namespace ProverAsm.Statement.TranscriptTier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Statement.Commit.X64 (Scratches ScratchPre DispatchMem DispatchRt PoolReady)

/-! ## The search -/

/-- The grind's mask, `(1 << bits) - 1`. -/
def grindMask (bits : Nat) : UInt64 := (1 <<< bits.toUInt64) - 1

/-- Batch `b` holds a nonce that passes: `batch(b).is_some()`, `first_nonce` over the nonces
`64 b .. 64 b + 64`. -/
def batchHits (template : KeccakState) (pos : Nat) (mask : UInt64) (b : Nat) : Bool :=
  (firstPassing template pos (b * 64).toUInt64 (b * 64 + 64).toUInt64 mask).isSome

/-- A claim's scan of its tasks in `find_first`: it stops at a task at or past the shared word `b`,
or at its first hit, which it takes into `b`. -/
def findScan (pred : Nat → Bool) : List Nat → Nat → Nat
  | [], b => b
  | i :: is, b => if b ≤ i then b else if pred i then min b i else findScan pred is b

/-! ## The closure -/

/-- The addresses in the closure's environment: `best` (the shared word), the window's context
`ctx` (the inner environment and the window's first batch `w`), and the inner environment `inner`
(the template, the nonce's lane, the bits). -/
structure GrindEnv where
  best : BitVec 64
  ctx : BitVec 64
  inner : BitVec 64
  window : BitVec 64
  template : BitVec 64
  lane : BitVec 64
  bits : BitVec 64

/-- The closure's environment at `data`: `[&best, &ctx]`, `ctx = [&inner, &w]`,
`inner = [&template, &lane, &bits]`, with the window's first batch `w`, the template `tmpl`, the
lane `pos` and the bits `bits` (a byte). -/
def GrindEnvAt (d : DataMem) (data : BitVec 64) (e : GrindEnv) (tmpl : KeccakState)
    (pos bits w : Nat) : Prop :=
  WordAt d data 8 e.best.toNat ∧ WordAt d (data + 8#64) 8 e.ctx.toNat ∧
    WordAt d e.ctx 8 e.inner.toNat ∧ WordAt d (e.ctx + 8#64) 8 e.window.toNat ∧
    WordAt d e.window 8 w ∧
    WordAt d e.inner 8 e.template.toNat ∧ WordAt d (e.inner + 8#64) 8 e.lane.toNat ∧
    WordAt d (e.inner + 16#64) 8 e.bits.toNat ∧
    BytesAt d e.template (lanesBytes tmpl) ∧ WordAt d e.lane 8 pos ∧ WordAt d e.bits 1 bits

/-- The regions the closure reads, but for `best`. -/
def GrindEnv.reads (e : GrindEnv) (data : BitVec 64) : List Region :=
  [(data, 16), (e.ctx, 16), (e.inner, 24), (e.window, 8), (e.template, 200), (e.lane, 8),
    (e.bits, 1)]

/-- The closure's stack: seven pushes, then a call of `first_nonce`. -/
abbrev grindClaimStack : Nat := 56 + 8 + firstNonceStack

/-- The tables hold their bytes at their labels, aligned and not wrapping around: `TablesAt`
without the stack. -/
def TablesHeld [Kraken.Labels] (d : DataMem) (ts : List (Label × List UInt8)) : Prop :=
  ∀ t ∈ ts, BytesAt d (Kraken.label! t.1).toBitVec t.2 ∧ NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
    (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- The job's bytes: `best`, what the closure reads and `first_nonce`'s tables. -/
def grindJobRegions [Kraken.Labels] (e : GrindEnv) (data : BitVec 64) : List Region :=
  (e.best, 8) :: e.reads data ++ tableRegions firstNonceTables

/-- The bytes of `grindJobRegions`, which a claim's stack must not hold (the pool's `J`). -/
def GrindJ [Kraken.Labels] (e : GrindEnv) (data : BitVec 64) (p : BitVec 64) : Prop :=
  InRegions (grindJobRegions e data) p

/-- **The grind job's invariant** (the pool's `Inv`), what every claim reads and the dispatcher sets
up before `drain`: the environment at `data`, `best` data memory, `first_nonce`'s tables, a lane
below `25` and fewer than `64` bits, the window's nonces below `2^64`, and `best` apart from what
the closure reads and from the tables. It reads no byte of `best`'s but its mapping, so the
claims' writes keep it. -/
def GrindInv [Kraken.Labels] (data : BitVec 64) (e : GrindEnv) (tmpl : KeccakState) (pos bits w : Nat)
    (d : DataMem) : Prop :=
  GrindEnvAt d data e tmpl pos bits w ∧ Mapped d e.best 8 ∧ TablesHeld d firstNonceTables ∧
    pos < 25 ∧ bits < 64 ∧ (w + 512) * 64 + 64 < 2 ^ 64 ∧
    ∀ r ∈ e.reads data ++ tableRegions firstNonceTables, Disjoint [(e.best, 8), r]

/-- The closure's precondition on tasks `start .. stop` (`stop ≤ 512`, a window) with `best`
holding `b`, in the shape of the pool's `ClaimPre`: the direction flag clear, the environment at
RDI, the job's invariant, and the stack, its return address included, apart from the job's bytes
(`best`, what the closure reads, the tables): the closure's `lock cmpxchg` on `best` must not
overwrite its return address, and `first_nonce`'s frame must not hold the template. -/
def GrindClaimPre [Kraken.Labels] (e : GrindEnv) (tmpl : KeccakState) (pos bits w b start stop : Nat)
    (m : MachineData) : Prop :=
  let data := reg m .rdi
  m.df = false ∧ (reg m .rsi).toNat = start ∧ (reg m .rdx).toNat = stop ∧ stop ≤ 512 ∧
    StackOk m grindClaimStack ∧
    (∀ p, scratchRet m grindClaimStack p → ¬ GrindJ e data p) ∧
    GrindInv data e tmpl pos bits w m.dmem ∧ WordAt m.dmem e.best 8 b

/-- The closure's postcondition: `best` holds its scan of the tasks (`findScan`), each task `i` the
batch `w + i`; memory changes only there and on the scratch stack. -/
def GrindClaimPost (e : GrindEnv) (tmpl : KeccakState) (pos bits w b start stop : Nat)
    (m m' : MachineData) : Prop :=
  WordAt m'.dmem e.best 8
      (findScan (fun i ↦ batchHits tmpl pos (grindMask bits) (w + i))
        (List.range' start (stop - start)) b) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange e.best 8 p ∨ scratch m grindClaimStack p) ∧
    Saved m m' ∧ m'.df = false

/-- **The grind closure's contract.** -/
def GrindClaimSpec [Host] : Prop :=
  ∀ e tmpl pos bits w b start stop, Spec (Kraken.label! grindClaimSym)
    (GrindClaimPre e tmpl pos bits w b start stop) (GrindClaimPost e tmpl pos bits w b start stop)

/-- The job a window's dispatch publishes: the environment at `data`, the closure's vtable, `512`
tasks, the closure's `call`. With `GrindInv` as `Inv`, `GrindJ` as `J`, and the effect that
writes `best`'s scan, the pool's `JobSpec` follows from `GrindClaimSpec`. The claims write only
`best`, by an atomic minimum, and read it by aligned 8-byte loads, so that word is the only byte that two footprints share
(`RaceFree` with `best`'s 8 bytes atomic) and commute (`findClaim_commute`): on the pool's machine each access to `best`
ends a segment (`SegEnd`). -/
def grindJob [Kraken.Labels] (data : BitVec 64) : Job :=
  ⟨data, addrOf grindVtableLabel, 512, Kraken.label! grindClaimSym⟩

/-- The vtable `grind`'s dispatch publishes, with its closure (`dispatchVtables`). -/
def grindVtables : List (Label × Label) := [(grindVtableLabel, grindClaimSym)]

/-! ## `ProverState::grind` -/

/-- `grind`'s stack: six pushes, a 616-byte frame, then a call of `duplex`, `first_nonce`, or a
runtime callee with `S` bytes (`drain` with `S + drainFrame`). -/
abbrev grindStack (S : Nat) : Nat :=
  664 + 8 + max (max duplexStack firstNonceStack) (S + drainFrame)

/-- The shared memory that `grind` reads besides the `ProverState`, with the thread's block of
thread-local storage at `tb`: a dispatch's (`DispatchShared`: the pool, `TOPOLOGY`, `POOL` and its
`WORKER_ID` at `cell`), `GLOBAL_PANIC_COUNT` and the thread's `IN_TASK` byte at `tb + addrOf inTaskDtpoffLabel`. What no code writes is in `GrindRo`. -/
def GrindShared [Kraken.Labels] (p wp : BitVec 64) (T : Nat) (tb cell : BitVec 64) (d : DataMem)
    (q : BitVec 64) : Prop :=
  DispatchShared p wp T cell d q ∨ InRange panicCountAddr 8 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q

/-- **What `grind` reads besides and no code writes**: the closure's vtable and the `tls_index` of `IN_TASK`. They may share bytes with the tables, which nobody writes either. -/
def GrindRo [Kraken.Labels] (q : BitVec 64) : Prop :=
  InRange (addrOf grindVtableLabel) 48 q ∨ InRange (addrOf inTaskTlsIndexLabel) 16 q

/-- `grind(ps)`'s precondition: a call on the `ProverState` at RDI (`PsCallPre`) with no grind's
challenge waiting, reading `first_nonce`'s tables (the round constants among them, which `duplex`
reads too), which hold none of the runtime's GOT slots (`GotApart`: the dispatch's job reads them,
and `drain` asks its job's bytes off the runtime's state); no panics so far; the pool ready
(`PoolReady`: the topology of `T` threads, the pool at `p`, workers at `wp`, between two
dispatches, the `T` workers' scratches `sc` holding their lines,
which `drain` takes), with two threads or more the pool apart from the statics, `IN_TASK`, the cell,
the runtime's memory and its GOT slots, its workers' parker words apart from it (`PoolPre`), the
statics not wrapping around, the scratches apart from the stack, the tables, the state and its
blocks (`ScratchPre`); the closure's vtable holding its `call` slot; the `tls_index` at
`inTaskTlsIndexLabel`, not wrapping around, with offset `0` (local-dynamic); the thread's `IN_TASK` at
`tb + addrOf inTaskDtpoffLabel` clear and none of the bytes the pool's readiness reads (`PoolReads`), the runtime's GOT slots or the closure's vtable (`vtableRegions`); the
pool's threads write neither the vtable nor `IN_TASK`'s `tls_index` (`LateMem`); the words that only the threads' code reads (`ThreadRo`) off the memory that the call writes (the tables, which nobody writes, may share bytes with them); that shared memory apart
from the stack, the tables, the state, its blocks and the scratches, and not the runtime's; the vtable and the `tls_index` too (`GrindRo`), but for the tables. With `T < 2` the code scans
on the calling thread and never reads the pool, and `PoolReady` states none. -/
def GrindPre [Kraken.Labels] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (σ : RtState)
    (T : Nat) (p wp : BitVec 64) (sc : Scratches) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (m : MachineData) : Prop :=
  let ps := reg m .rdi; let n := grindStack S
  PsCallPre rt n σ ps sponge proof openings h (tableRegions firstNonceTables) m ∧ RcAt m.dmem ∧
    TablesAt m n firstNonceTables ∧
    (∀ t ∈ firstNonceTables, GotApart (Kraken.label! t.1).toBitVec t.2.length) ∧
    sponge.ground = none ∧ NoPanics m.dmem ∧ PoolReady σ T p wp cell sc m.dmem ∧
    (2 ≤ T → PoolPre p wp T (tb + addrOf inTaskDtpoffLabel) cell σ m.dmem) ∧
    NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes ∧
    NoWrap (addrOf globalPanicCountLabel) 8 ∧
    ScratchPre T sc (stackRegion m n :: tableRegions firstNonceTables ++ (ps, psSize) :: h.blocks) ∧
    VtableSlotAt m.dmem (addrOf grindVtableLabel) vtableCall (Kraken.label! grindClaimSym) ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ NoWrap (addrOf inTaskTlsIndexLabel) 16 ∧
    WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧ WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    ¬ PoolReads p wp T cell sc.tbs sc.off m.dmem (tb + addrOf inTaskDtpoffLabel) ∧
    GotApart (tb + addrOf inTaskDtpoffLabel) 1 ∧
    Commit.X64.RegionsApart [(tb + addrOf inTaskDtpoffLabel, 1)]
      (vtableRegions (dispatchVtables grindVtables)) ∧
    RodataSafe σ p wp T m.dmem (vtableRegions (dispatchVtables grindVtables)) ∧
    (∀ q, GrindShared p wp T tb cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q →
      ¬ InRegions (stackRegion m n :: tableRegions firstNonceTables ++ (ps, psSize) :: h.blocks ++
        sc.regions T) q ∧ ¬ σ.own q) ∧
    (∀ q, GrindRo q → ¬ InRegions (stackRegion m n :: (ps, psSize) :: h.blocks ++ sc.regions T) q ∧ ¬ σ.own q) ∧
    StartReady σ T sc.tbs m.dmem ∧
    (2 ≤ T → ∀ q, ThreadRo q →
      ¬ InRegions (stackRegion m n :: (ps, psSize) :: h.blocks ++ sc.regions T) q ∧ ¬ σ.own q ∧ GotApart q 1) ∧
    (2 ≤ T → ∀ q, LateMem σ T sc.tbs q → ¬ InRegions (vtableRegions (dispatchVtables grindVtables) ++ [(addrOf inTaskTlsIndexLabel, 16)]) q)

/-- The nonce the specification's search finds on `sponge`, if one passes. -/
def grindFound (sponge : Sponge) : Option E :=
  Id.run (findNonceM (m := Id) keccakF1600 Whir.queryGrindingBits sponge)

/-- `grind`'s postcondition. The runtime and the pool after a call that dispatches (`DispatchRt`,
with the proof's old block among the blocks it may hand back: the runtime at `σ'`, the pool ready
again with the scratches at `lines'`, every live block but the scratches' old lines and the proof's
old block still live, the runtime owning only what it owned, the unmapped, those lines and that
block); memory changes only in the state, the proof's old block, `IN_TASK` and where code that
dispatches may write (`DispatchMem`: the stack, the runtime's memory, what was unmapped, the pool,
the workers' scratches); the proof's block is live, the old one or a new one handed out of the old one
or of the memory the runtime could change at the start, a scratch line a dispatch gave back included
(`MovedD`), and `IN_TASK` clear.
If the search finds no nonce, AL is `1` (`GrindFailed`) and the state is as it was. If it finds
`x`, AL is `0`, the state binds `x` (`absorbNonce`, which keeps the permutation's challenge for the
next `sample`), and the proof ends with `x`'s 24 bytes (`ProverState.grind`). What a next call
needs again holds: the runtime owns neither the state, nor the pool, nor `IN_TASK`, and the stack
is apart from the state and its blocks. -/
def GrindPost [Kraken.Labels] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (σ : RtState)
    (T : Nat) (p wp : BitVec 64) (sc : Scratches) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (m m' : MachineData) : Prop :=
  let ps := reg m .rdi; let n := grindStack S
  ∃ σ' pv lines', DispatchRt rt σ σ' p wp cell T sc (h.proof.block 1) lines' m m' ∧
    SavedOff (fun q ↦ RtMem σ T sc.lines m.dmem q ∨ InRegions (h.proof.block 1) q) m m' ∧
    SameOutside m.dmem m'.dmem (fun q ↦ DispatchMem n σ p wp T sc m q ∨ InRange ps psSize q ∨
      InRegions (h.proof.block 1) q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) ∧
    (∀ b ∈ pv.block 1, b ∈ σ'.live) ∧ MovedD n σ σ' T sc.lines m m' (h.proof.block 1) (pv.block 1) ∧
    WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ m'.df = false ∧
    NotOwned σ' [(ps, psSize)] ∧
    (∀ q, PoolMem p wp T m'.dmem q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → ¬ σ'.own q) ∧
    Disjoint (stackRegion m n :: (ps, psSize) :: { h with proof := pv }.blocks) ∧
    ((grindFound sponge = none ∧ (reg m' .rax).setWidth 8 = 1 ∧ pv = h.proof ∧
        bytesOf m'.dmem ps psSize = bytesOf m.dmem ps psSize ∧
        ProverStateAt σ' m'.dmem ps sponge proof openings h) ∨
      (∃ x, grindFound sponge = some x ∧ (reg m' .rax).setWidth 8 = 0 ∧
        ProverStateAt σ' m'.dmem ps (Id.run (absorbNonce (m := Id) keccakF1600 sponge x)).2
          (proof ++ x.toBytes) openings { h with proof := pv }))

/-- **`grind`'s contract**, with the thread's block of thread-local storage at `tb` (worker `0`'s
of the scratches `sc`), its `WORKER_ID` at `cell`, the workers' `SCRATCH` at its `@DTPOFF` `off`,
and the local-dynamic access to `IN_TASK` through `inTaskTlsIndexLabel` and `inTaskDtpoffLabel`: it
returns as `GrindPost`, or stops when the proof's growth fails. -/
def GrindSpec [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T p wp (sc : Scratches) sponge proof openings h, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! grindSym)
      (GrindPre rt S tb cell σ T p wp sc sponge proof openings h)
      (GrindPost rt S tb cell σ T p wp sc sponge proof openings h)

/-! ## The callees -/

/-- **The contracts `grind` calls**, with the thread's block at `tb` and its `WORKER_ID` at `cell`:
`duplex`, `first_nonce`, the closure (whose stack fits the runtime's budget `S`),
`__tls_get_addr`, the futex wake, `do_reserve_and_handle`, and `drain` (`DrainSpec`, as the
runtime's `Contracts` state it; a window's job is `grindJob`). `off` is the
workers' `SCRATCH` `@DTPOFF` the pool's contract carries (`grind`'s job keeps no scratch). -/
def GrindCallees [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  grindClaimStack ≤ S ∧ DuplexSpec ∧ FirstNonceSpec ∧ GrindClaimSpec ∧ TlsGetAddrSpec rt S tb ∧
    PltJmp "__tls_get_addr" ∧ FutexWakeSpec S ∧ DrainSpec rt S cell off ∧ ReserveSpec rt S

/-- The closure's code, on a host that `placed` holds of, meets its contract given `first_nonce`'s. -/
def GrindClaimCorrect (placed : ∀ [Host], Prop) : Prop :=
  ∀ [Host] (_hPlaced : placed) (_hFirstNonce : FirstNonceSpec), GrindClaimSpec

/-- `grind`'s code, on a host that `placed` holds of, meets its contract given its callees' contracts
(`GrindCallees`, with the NTT's `SCRATCH` at any `@DTPOFF` `off`). -/
def GrindCorrect (placed : ∀ [Host], Prop) : Prop :=
  ∀ [Host] (_hPlaced : placed) (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat)
    (_hCallees : GrindCallees rt S tb cell off), GrindSpec rt S tb cell off

end ProverAsm.Statement.TranscriptTier

end
