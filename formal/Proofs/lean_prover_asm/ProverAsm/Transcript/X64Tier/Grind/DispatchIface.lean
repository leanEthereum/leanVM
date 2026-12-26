module

public import Bridge.ProverAsm.Statement.TranscriptTier.Grind
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.Reduce

/-!
# `grind`'s window dispatch: its interface

`ProverState::grind` searches each window of `512` batches with `parallel::find_first`, inlined. With
two threads or more (`TOPOLOGY`'s count, checked at directive 111) the code goes to `.LBB151_9`
(directive 153) and dispatches the window on the pool. It checks `POOL`, takes the dispatch lock,
publishes `grindJob` (the closure's environment on grind's frame), zeroes the counters and wakes the
parked workers. It then calls `drain(p)`, joins the workers, takes the panic payload, unlocks, and
reaches `.LBB151_77` (directive 259) with `best`'s word holding `find_first`'s answer. That block
follows the dispatch kit (`ProverX64V3Clmul.Runtime.{Publish,Join}`, `ProverAsm.Runtime.Open*`).

`DispatchSpec` states it from directive 153 to directive 259. The proof of the rest of `grind`
takes it as a hypothesis; `dispatch_spec` (`DispatchProof`) proves it from the pool's one contract
(`DrainSpecMachine`), the code of the closure and of `first_nonce`, and two facts on the placement.

The frame, at RSP `F` from directive 153 on (the 616 bytes `grind` reserves, then its six pushes
and the return address at `F + 664`):

- `F + 28`: the bits (a byte); `F + 72`: the nonce's lane; `F + 416`: the template's 200 bytes;
- `F + 80`: `best`, `usize::MAX` before the dispatch; `F + 128`: the window's first batch `w`;
- `F + 88`: the closure's environment `[&best, &ctx]`;
- `F + 136`: `ctx = [&inner, &w]`; `F + 152`: `inner = [&template, &lane, &bits]`;
- `F + 12` and `F + 16`: the dispatch lock's guard (its "was panicking" flag and the lock's
  address), which the dispatch writes (directives 170 and 160);
- `F + 56`: `IN_TASK`'s address, stored at directive 81, which the dispatch reloads into R14 after
  `drain` (directive 218).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak
open LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (Scratches DispatchMem DispatchRt)
open ProverX64V3Clmul.Runtime (Statics)

@[expose] public section

/-- The closure's environment on `grind`'s frame at `F` (`DispatchIface`'s layout). -/
def frameEnv (F : BitVec 64) : GrindEnv :=
  ⟨F + 80#64, F + 136#64, F + 152#64, F + 128#64, F + 416#64, F + 72#64, F + 28#64⟩

/-- The closure's environment's address on the frame at `F`. -/
abbrev frameData (F : BitVec 64) : BitVec 64 := F + 88#64

/-- `grind`'s frame at `F`: the 672 bytes from `F` up to and with the return address. -/
abbrev frameBytes : Nat := 672

/-- The stack a window's dispatch uses below `F`: `drain`'s call's return address, `drain`'s frame and
its callees' `S` bytes, which also hold the futex wake's. -/
abbrev dispatchStack (S : Nat) : Nat := S + drainFrame + 8

/-- The stack a window's dispatch may touch, from `dispatchStack S` below the frame at `F` up to the
frame's end. -/
def dispatchArea (S : Nat) (F : BitVec 64) : Region :=
  (F - BitVec.ofNat 64 (dispatchStack S), dispatchStack S + frameBytes)

/-- The frame's bytes the dispatch writes: the lock guard's two slots and `best`. -/
def dispatchFrameW (F : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (F + 12#64) 12 q ∨ InRange (F + 80#64) 8 q

/-- Task `i` of window `w` hits: batch `w + i` holds a passing nonce. -/
def windowPred (tmpl : KeccakState) (pos bits w : Nat) (i : Nat) : Bool :=
  batchHits tmpl pos (grindMask bits) (w + i)

/-- **At the window's dispatch** (directive 153 of `grind` placed at `k`): RSP `F`, 16-aligned, R15 the
window's first batch `w`, R14 the thread's `IN_TASK` at `it` (set: `1`), RBP `CLOSED` (`2^63`), the
direction flag clear. `T ≥ 2` threads, `IN_TASK` in the block of thread-local storage of the scratches' thread `0`, the pool ready (`PoolReady`, the scratches `sc` with them;
its `ready.1.2.2.1` is `drain`'s `WORKER_ID` word at `cell` below `T`),
and the pool's memory apart from the statics, `IN_TASK`, `WORKER_ID` at `cell`, the runtime's
memory and the GOT (`PoolPre`), the statics not wrapping around. The runtime at `σ` (`RtAt`). The
job's invariant on the frame (`GrindInv`, `frameEnv`) with `best` `usize::MAX`, and `w` at
`F + 128`, `IN_TASK`'s address at `F + 56` (the dispatch reloads R14 from it after `drain`). The
closure's vtable holds its `call` slot (`drain`'s `JobAt`), and its 48 bytes are none of the pool's
memory. The stack below `F` (`dispatchStack S` bytes) is data memory. The frame, that stack and
`first_nonce`'s tables are off the runtime's state (`OffRt`) and none of the pool's memory, the
statics, `IN_TASK` or `WORKER_ID`. The tables are apart from the frame and that stack
(`dispatchArea`), which the dispatch writes; the bytes the dispatch reads (`DispatchReads`: the pool's
memory, `TOPOLOGY`'s 20 bytes, `POOL`'s 12, `WORKER_ID` and `GLOBAL_PANIC_COUNT`; the vtable's `call`
slot; `IN_TASK`) are apart from the scratches, the tables and `dispatchArea`, and not the runtime's.
The statics' padding and the vtable's other words, which no dispatch reads, are not among them.

A worker of the pool may start late, during the dispatch. So what the pool's threads write (`WorkerMem`) is apart from the
scratches, the tables and `dispatchArea` too, and not the runtime's; the words that only their code reads (`ThreadRo`) are apart from
the scratches and `dispatchArea`, not the runtime's and in no GOT slot; and the threads write no byte of the vtable's `call` slot
(`LateMem`). The threads are ready to start (`StartReady`) if `IN_TASK` is none of the `ThreadRo` words: `grind` has set it since its
entry, and `GrindPre` does not keep the two apart. -/
structure DispatchPre [Host] (k : Nat) (rt : Runtime) (S : Nat) (cell : BitVec 64) (σ : RtState)
    (T : Nat) (p wp : BitVec 64) (sc : Scratches) (it : BitVec 64) (tmpl : KeccakState)
    (pos bits w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 153)
  align : (rspOf st.data).toNat % 16 = 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 w
  r14 : reg st.data .r14 = it
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ 63)
  df : st.data.df = false
  two : 2 ≤ T
  itEq : it = sc.tbs 0 + addrOf inTaskDtpoffLabel
  ready : ProverAsm.Statement.Commit.X64.PoolReady σ T p wp cell sc st.data.dmem
  pool : PoolPre p wp T it cell σ st.data.dmem
  inTask : WordAt st.data.dmem it 1 1
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  poolNw : NoWrap (addrOf poolLabel) poolStaticBytes
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  rtAt : RtAt rt σ st.data.dmem
  inv : GrindInv (frameData (rspOf st.data)) (frameEnv (rspOf st.data)) tmpl pos bits w st.data.dmem
  best : WordAt st.data.dmem (rspOf st.data + 80#64) 8 usizeMax
  window : WordAt st.data.dmem (rspOf st.data + 128#64) 8 w
  stack : StackOk st.data (dispatchStack S)
  frameNw : NoWrap (rspOf st.data) frameBytes
  frameMapped : Mapped st.data.dmem (rspOf st.data) frameBytes
  itSlot : WordAt st.data.dmem (rspOf st.data + 56#64) 8 it.toNat
  vt : VtableSlotAt st.data.dmem (addrOf grindVtableLabel) vtableCall (Kraken.label! grindClaimSym)
  vtPool : ∀ i < 48, ¬ PoolMem p wp T st.data.dmem (addrOf grindVtableLabel + BitVec.ofNat 64 i)
  tablesOff : ∀ q, InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q →
    ¬ InRegions (tableRegions firstNonceTables) q
  shared : ∀ q, DispatchReads p wp T cell st.data.dmem q ∨ InRange it 1 q →
    ¬ InRegions (sc.regions T ++ tableRegions firstNonceTables) q ∧ ¬ σ.own q ∧
      ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q
  slotOff : ∀ q, InRange (addrOf grindVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ InRegions (sc.regions T) q ∧ ¬ σ.own q ∧
      ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q
  workers : ∀ q, WorkerMem σ wp T sc.tbs st.data.dmem q →
    ¬ InRegions (sc.regions T ++ tableRegions firstNonceTables) q ∧ ¬ σ.own q ∧
      ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q
  threadRo : ∀ q, ThreadRo q → (¬ InRegions (sc.regions T) q ∧ ¬ σ.own q ∧
    ¬ InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q) ∧ GotApart q 1
  lateVt : ∀ q, LateMem σ T sc.tbs q → ¬ InRange (addrOf grindVtableLabel + BitVec.ofNat 64 vtableCall) 8 q
  start : ¬ ThreadRo it → StartReady σ T sc.tbs st.data.dmem
  off : ∀ q, (InRange (dispatchArea S (rspOf st.data)).1 (dispatchArea S (rspOf st.data)).2 q ∨
      InRegions (tableRegions firstNonceTables) q) →
    OffRt σ T sc.tbs sc.off sc.lines q ∧ ¬ PoolMem p wp T st.data.dmem q ∧ ¬ Statics q ∧
      ¬ InRange it 1 q ∧ ¬ InRange cell 8 q

/-- **After the window's dispatch** (directive 259), from `st`: RSP, R15, R14, RBP as at the dispatch,
the direction flag clear, `IN_TASK` still set; the join reads no other register (RBX, R12 and R13 are
restored from the frame at the return). `best` holds `find_first`'s word for some tiling of the
window's `512` tasks among the `T` workers and some order that keeps each worker's claims in order:
the scan of the claims by `findClaim` from `usize::MAX`. The runtime and the pool as after a call
that dispatches (`DispatchRt`, nothing freed); the mapped memory kept but for what the runtime could hand out at the dispatch
(`RtMem`: a worker that starts late may unmap some of it), changed only where code that dispatches may
write (`DispatchMem`, the stack below `F` with it) and the frame's `dispatchFrameW`. The dispatcher's
`WORKER_ID` word is as at the dispatch. The workers' array need not be: a worker that starts writes its
handle and its `Once` word there (`DispatchRt` has the pool ready again). -/
def DispatchPost [Host] (k : Nat) (rt : Runtime) (S : Nat) (cell : BitVec 64) (σ : RtState)
    (T : Nat) (p wp : BitVec 64) (sc : Scratches) (it : BitVec 64) (tmpl : KeccakState)
    (pos bits w : Nat) (st st' : MachineState) : Prop :=
  let F := rspOf st.data
  st'.pc = Host.addrOf (k + 259) ∧ rspOf st'.data = F ∧ reg st'.data .r15 = BitVec.ofNat 64 w ∧
    reg st'.data .r14 = it ∧ reg st'.data .rbp = BitVec.ofNat 64 (2 ^ 63) ∧ st'.data.df = false ∧
    WordAt st'.data.dmem it 1 1 ∧
    (∃ (cs ρ : List Claim), Tiles T 0 512 cs ∧ Reorder cs ρ ∧
      WordAt st'.data.dmem (F + 80#64) 8
        (runClaims (findClaim (windowPred tmpl pos bits w)) ρ usizeMax)) ∧
    (∃ σ' lines', DispatchRt rt σ σ' p wp cell T sc [] lines' st.data st'.data) ∧
    KeptOff (RtMem σ T sc.lines st.data.dmem) st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ DispatchMem (dispatchStack S) σ p wp T sc st.data q ∨ dispatchFrameW F q) ∧
    ∀ j < 8, st'.data.dmem.get? (cell + BitVec.ofNat 64 j) = st.data.dmem.get? (cell + BitVec.ofNat 64 j)

/-- **`grind`'s window dispatch meets its interface**: from directive 153 with `DispatchPre`, the
machine reaches directive 259 with `DispatchPost`, or a stop entry; the thread's `WORKER_ID` is at `cell`, its `IN_TASK` at `it`, and
`SCRATCH` is at the `@DTPOFF` `off`. -/
def DispatchSpec [Host] (k : Nat) (rt : Runtime) (S : Nat) (cell it : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T p wp (sc : Scratches) tmpl pos bits w st, sc.off = off →
    DispatchPre k rt S cell σ T p wp sc it tmpl pos bits w st →
    Eventually (step1 Host.exe)
      (fun st' ↦ DispatchPost k rt S cell σ T p wp sc it tmpl pos bits w st st' ∨ AtStop st') st

end

end ProverAsm.Transcript.X64Tier.Grind
