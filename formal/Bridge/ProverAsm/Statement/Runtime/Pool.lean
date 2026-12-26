module

public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverAsm.Statement.Runtime.Claims
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.Statement.Runtime.Once
public import Bridge.ProverAsm.Statement.Runtime.Tls

/-!
# The thread pool's contract

The prover runs its data-parallel loops on one fixed pool of threads (`crates/prover/parallel`).
Each call of `for_each_chunk`, inlined at its call site, publishes a type-erased job in the pool
(the closure's environment `data`, its vtable, and the task count `n`), opens the dispatch, and calls
`parallel::drain`, as every joined worker does: each claims ranges of `[0, n)` from the pool's
counter, by an atomic add, and calls the closure's `call` method (the trampoline) on each range.
The dispatcher then waits for the joined workers.

The contract is stated at `drain`, the one out-of-line function of a dispatch, in `Runtime/Machine.lean`
(`DrainSpec`): a machine of `T` workers with one shared memory runs the claims segment by segment, a job that no two
running claims have conflicting footprints on is safe on it, and what the client proves of the machine's end holds when the dispatch site's wait is over.
This file has what that contract is written in: the job (`Job`, `JobAt`, `ClaimPre`), `drain`'s precondition
(`DrainPre`), the steps of a claim's code with their accesses confined to a footprint (`step1In`, `RunStepIn`), the
library calls taken as one step, and the ghost state that the claims share (`Ghost`).

It also has the vocabulary of sequential runs that component contracts and the proofs use (`JobSpec`, `UpToBlocks`,
`ConfinedB`, `Linearizable`'s readiness, `DrainPost`, `DrainPostAnyOrder`). No hypothesis about the pool names these:
the proofs derive them from the machine's end.

The pool's setup, the first time a dispatch needs it, has its own contracts (`TopologyInitSpec`,
`PoolInitSpec`): they cover the threads' creation, the futexes, `sched_getaffinity`, `sysconf`, the
files under `/proc` and `/sys` and the environment variables that the setup reads. The pool's layout
(`Pool`'s byte offsets) is the pinned assembly's.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- A type-erased job: the closure's environment, its vtable, the task count, and the trampoline
(what the vtable's `call` slot holds). -/
structure Job where
  data : BitVec 64
  vtable : BitVec 64
  tasks : Nat
  entry : Int64

/-- The trampoline's precondition on a claim: RDI is the job's environment, RSI and RDX the range,
the stack has `S` bytes, which with the return address are apart from the job's bytes `J`, RSP is
`8` modulo `16` (the System V ABI's alignment at a function's entry, which a trampoline spilling a
vector register to an aligned slot of its frame needs), the running thread's `WORKER_ID` (its
thread-local word at `cell`) holds the claim's worker, memory meets the job's invariant `Inv` and
the claim's readiness `Ready c`, and the direction flag is clear (the System V ABI). -/
def ClaimPre (S : Nat) (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (c : Claim) (m : MachineData) :
    Prop :=
  reg m .rdi = job.data ∧ (reg m .rsi).toNat = c.start ∧ (reg m .rdx).toNat = c.stop ∧
    StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ p, scratchRet m S p → ¬ J p) ∧
    WordAt m.dmem cell 8 c.worker ∧
    Inv m.dmem ∧ Ready c m.dmem ∧ m.df = false

/-- **The memory the runtime may change** under a call from `d`, with the runtime at `σ` and the
workers' scratches holding `lines`: the runtime's memory, what is unmapped (which the runtime may
map and take), and the scratches' lines (which a pass may hand back to the runtime when it regrows
them). A claim that calls the runtime (`__tls_get_addr`, the allocator) changes these bytes in ways
its effect cannot state; the job's bytes are never among them (`OffRt`). -/
def RtMem (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (p : BitVec 64) :
    Prop :=
  σ.own p ∨ (d.get? p).isNone ∨ ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p

/-- The byte `p` is in a heap block that is live in `σ'` and is no worker's scratch line there
(`lines'`), and that was not live in `σ` or was a scratch line there (`lines`): a block handed out
between the two and kept, an old line freed and handed out again included. -/
def NewLive (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat) (p : BitVec 64) :
    Prop :=
  ∃ b ∈ σ'.live, (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) ∧
    (∀ i < T, b ≠ lineBlock (lines' i)) ∧ InRange b.1 b.2 p

/-- Each block live in `σ'` that was not live in `σ` or was a scratch line there (`lines`) is one of
`extra` or a scratch line in `lines'`: the blocks `NewLive` can see, bounded. -/
def NewLiveIn (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat)
    (extra : List (BitVec 64 × Nat)) : Prop :=
  ∀ b ∈ σ'.live, (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) →
    b ∈ extra ∨ ∃ i < T, b = lineBlock (lines' i)

/-- **What a call that may call the runtime leaves unstated**, from the runtime at `σ` with the
workers' scratches holding `lines`, to the runtime at `σ'`: the scratch stack, and the memory the
runtime may change (`RtMem`) but for the blocks handed out and still live (`NewLive`), whose
contents are the caller's. -/
def RtFrame (S : Nat) (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat)
    (m : MachineData) (p : BitVec 64) : Prop :=
  scratch m S p ∨ (RtMem σ T lines m.dmem p ∧ ¬ NewLive σ σ' T lines lines' p)

/-- The trampoline's postcondition on a claim from the runtime at `σ` with the workers' scratches
holding `lines`, to the runtime at `σ'`: memory is the claim's effect `eff c` up to `Same` outside
`RtFrame` (the scratch stack and the memory the runtime may change, but for the blocks the claim
allocates and keeps); the callee-saved registers are kept, the direction flag is clear, and the
hole is left alone (`HoleKept`: the claim's code writes only mapped bytes, and its runtime calls
map none of the hole). Every form of the trampoline's contract (`JobSpec`, `JobSpecIn`,
`KeepsLiveJob`) states this post, so each has `HoleKept`. -/
def ClaimPost (S : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat) (c : Claim)
    (m m' : MachineData) : Prop :=
  (∃ d, Same d (eff c m.dmem) ∧ SameOutside d m'.dmem (RtFrame S σ σ' T lines lines' m)) ∧
    SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m'

/-- The byte `p` is off the runtime's state: not the runtime's memory, no byte of its GOT slots,
and in no worker's scratch. -/
def OffRt [Kraken.Labels] (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  ¬ σ.own p ∧ GotApart p 1 ∧ ∀ i < T, ¬ InScratch (scratchCell (tbs i) off) (lines i) p

/-- **The runtime's state after a dispatch**, from `σ` with the workers' scratches holding `lines`
at `tbs` (`SCRATCH` at `@DTPOFF` `off`), to `σ'` with `lines'`: `σ'` holds in memory (`RtAt`), the
workers' scratches are in place with `lines'` (`TlsScratch`), each new line comes from the memory
the runtime could change (`RtMem`: the runtime's, the unmapped, or an old line, as `Handed` gives),
every live block but the scratches' old lines (which a pass may regrow) is still live, the
runtime owns only what it owned, what was unmapped, and the old lines, and each block live in `σ'`
that was not in `σ` comes from that memory too (as `Handed` gives a block); the threads are the same. -/
def RtStep [Kraken.Labels] (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  RtAt rt σ' m'.dmem ∧ TlsScratch σ' T tbs off lines' m'.dmem ∧
    (∀ i < T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      RtMem σ T lines m.dmem p) ∧
    (∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (lines i)) → b ∈ σ'.live) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨
      ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ T lines m.dmem p) ∧ SameThreads σ σ'

/-- **The job's heap** `H d` (the blocks that the job's claims keep across claims, read from memory
`d`, as `map_reduce_with_state`'s per-worker slots) with the runtime at `σ` and the workers'
scratches holding `lines`: each block is live, and its bytes are off the runtime's state
(`OffRt`), so a claim's frame (`RtFrame`) never leaves them unstated. `H` lists only blocks of at
least one byte (an empty `Vec`'s dangling pointer is no block, as `VecHdr.block` has it). A job
that keeps no block takes `fun _ ↦ []`. -/
def JobHeap [Kraken.Labels] (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∀ b ∈ H d, b ∈ σ.live ∧ ∀ p, InRange b.1 b.2 p → OffRt σ T tbs off lines p

/-- The job's heap `H` reads only the job's bytes `J` and its own blocks (a `Box` of a struct that
holds `Vec`s keeps their pointers in its block): two memories that agree on `J` and on the blocks
of `H d` have the same heap, so what `drain` itself writes (its stack, the pool's counter, apart
from both) does not change it. -/
def HeapReads (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ d d', (∀ p, (J p ∨ ∃ b ∈ H d, InRange b.1 b.2 p) → d.get? p = d'.get? p) → H d = H d'

/-- The memory the runtime at `σ` could hand out in `d`, the scratches holding `lines` (`RtMem`), is among the
bytes `Fresh`. -/
def RtFreshAt (Fresh : BitVec 64 → Prop) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop :=
  ∀ q, RtMem σ T lines d q → Fresh q

/-- The job's heap's blocks are off the stack of a call from `m` whose stack has `S` bytes: no byte of
them is on the stack or the return address. -/
abbrev HeapOffStack (S : Nat) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ∀ b ∈ H m.dmem, ∀ p, InRange b.1 b.2 p → ¬ scratchRet m S p

/-- The job's heap at a call from `m` whose stack has `S` bytes: `JobHeap`, and its blocks off the
stack (`HeapOffStack`). -/
def HeapPre [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) :
    Prop :=
  JobHeap σ T tbs off lines H m.dmem ∧ HeapOffStack S H m

/-- `RtStep` to some `σ'` and `lines'`. -/
def DrainRt [Kraken.Labels] (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m'

/-- The trampoline's entry on claim `c`, with `S` bytes of stack, the runtime at `σ` and the workers'
scratches holding `lines`: `ClaimPre`, the job's heap `H` in place and off the stack (`HeapPre`),
the runtime's state (`RtAt`), the workers' scratches in place, and the job's bytes and the stack off
the runtime's state (`OffRt`). -/
abbrev JobPre [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) (c : Claim) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ClaimPre S job cell Inv J Ready c m ∧ HeapPre S σ T tbs off lines H m ∧
    RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p

/-- **The trampoline's contract**, on every claim that a dispatch among `T` workers makes, from a
memory that meets `Inv` and the claim's `Ready` and a stack apart from `J`, with the effect `eff`
up to `Same`; from any runtime state `σ` and workers' scratches `lines` in place, with the job's
bytes, the job's heap `H` (`HeapPre`) and the stack off them (`OffRt`) (`JobPre`), the workers'
`SCRATCH` cells apart from the GOT slots (`CellsGot`, a condition on the cells' addresses that every
form of the contract takes, so none speaks of a cell that overlaps a slot), it either reaches
a stop entry (a failed allocation's `handle_error`) or returns keeping them, to some `σ'` and
`lines'` (`RtStep`), with the job's heap in place there (`JobHeap`), its effect outside
`RtFrame` of those and the hole left alone (`ClaimPost`). -/
def JobSpec [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  CellsGot T tbs off → ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (JobPre rt S T tbs off job cell Inv J Ready H c σ lines)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem)

/-- The job's heap `H` gains, from `m` to `m'`, only blocks that were not live in `σ` (blocks the claim or
call allocated) or that were an old scratch line, one of `T` workers' lines `lines` at `m` and none of
their lines `lines'` at `m'` (a claim that regrows its scratch line frees the old one, which a later
allocation can hand back): each block of `H m'` was in `H m`, was not live, or was such a line. -/
abbrev HeapOld (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (T : Nat)
    (lines lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  ∀ b ∈ H m'.dmem, b ∈ H m.dmem ∨ b ∉ σ.live ∨
    ∃ i < T, b = lineBlock (lines i) ∧ ∀ k < T, b ≠ lineBlock (lines' k)

/-- The job's heap `H` drops no block from `m` to `m'`: each block of `H m` is in `H m'`. -/
abbrev HeapMono (H : DataMem → List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  ∀ b ∈ H m.dmem, b ∈ H m'.dmem

/-- **The trampoline's contract on claims from runtime states that hand out only `Fresh`**: `JobSpec`
with a stronger precondition, the memory the runtime could hand out at the claim's entry (`RtMem`
of `σ` and `lines`) among the bytes `Fresh`. `JobSpec` quantifies over every runtime state `σ` at a
claim's entry and ties none of them to the dispatch's start, so a claim cannot know that what the
runtime hands it is apart from the memory its caller holds; `drain` can, as every claim of the
dispatch starts from a state the dispatch's own `RtStep`s reach from its start. A job whose claims hand the runtime's blocks to code that places them by
a model (the Merkle sink's flags' block, `SinkJob.Fresh`) states this contract; any other job's
`JobSpec` gives it for every `Fresh`, its precondition being the weaker, when its heap is empty. Its post
also has the job's heap gain only blocks the claim allocated or old scratch lines it gave up (`HeapOld`, as
`SinkSpec`'s post has it): a claim that writes its heap only through the sink meets it, and
another claim then never moves a live block of a claim's (its window, its stack, its
worker's line) into the heap between that claim's segments (`TCB-runtime.md`). -/
def JobSpecIn [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) :
    Prop :=
  CellsGot T tbs off → ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (fun m ↦ JobPre rt S T tbs off job cell Inv J Ready H c σ lines m ∧
      ∀ p, RtMem σ T lines m.dmem p → Fresh p)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      HeapOld H σ T lines lines' m m')

/-- A bound on the blocks a claim leaves live: of the runtime's states `σ`, `σ'`, the scratch lines
`lines`, `lines'` and the machine at the claim's entry and return. -/
abbrev LiveBound : Type :=
  RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData →
    Prop

/-- The bound of the sink's callers (the NTT's `hand_over`) on a claim's live blocks (a `LiveBound`): each block live
after the claim that was not live before it or was a scratch line before it is in the job's heap `H` or a
scratch line after it (`NewLiveIn` with `H m'` as `extra`), and the heap drops no block (`HeapMono`). -/
abbrev LiveInHeap (T : Nat) (H : DataMem → List (BitVec 64 × Nat)) : LiveBound :=
  fun σ lines σ' lines' m m' ↦ NewLiveIn σ σ' T lines lines' (H m'.dmem) ∧ HeapMono H m m'

/-- **The trampoline's contract with a bound on the blocks a claim leaves live** (`Live`, a
`LiveBound`): `JobSpec` with `Live` on every claim. `KeepsLiveJob` is its instance. -/
def JobSpecLive [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) (Live : LiveBound) :
    Prop :=
  CellsGot T tbs off → ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (JobPre rt S T tbs off job cell Inv J Ready H c σ lines)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      Live σ lines σ' lines' m m')

/-- **A job whose claims hand out no block they keep but scratch lines**: the trampoline's contract
(`JobSpecLive`) with, on every claim, each block live after it that was not live before it or was a
scratch line before it a scratch line after it (`NewLiveIn` with no `extra`). A claim may regrow its
worker's scratch line (the transpose's `do_reserve_and_handle`, the gathered pass's `with_scratch`:
`GrownPost` frees the old line and hands out the new one), so the live blocks after it need not be
those before it; every block but the old lines stays live (`RtStep`). -/
abbrev KeepsLiveJob [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  JobSpecLive rt S T tbs off job cell Inv J Ready eff Same H
    fun σ lines σ' lines' _ _ ↦ NewLiveIn σ σ' T lines lines' []

/-- The job's invariant reads no byte that a claim writes: it survives a change of memory confined
to the claims' footprints `W` that keeps mapped memory mapped. -/
def InvFrame (Inv : DataMem → Prop) (W : Claim → BitVec 64 → Prop) : Prop :=
  ∀ d d', Inv d → Kept d d' → SameOutside d d' (fun p ↦ ∃ c, W c p) → Inv d'

/-- The job's invariant reads no byte that a claim writes, the blocks claims allocate included
(`ConfinedB`'s `B`): it survives a change of memory confined to the footprints `W` and to the blocks
`B d'` of the memory after it, that keeps mapped memory mapped. -/
def InvFrameB (Inv : DataMem → Prop) (W : Claim → BitVec 64 → Prop) (B : DataMem → BitVec 64 → Prop) :
    Prop :=
  ∀ d d', Inv d → Kept d d' → SameOutside d d' (fun p ↦ (∃ c, W c p) ∨ B d' p) → Inv d'

/-- A claim's readiness survives the other claims' writes: a change of memory confined to the
footprints `W` of claims on ranges disjoint from it, that keeps mapped memory mapped, keeps it. -/
def ReadyFrame (Ready : Claim → DataMem → Prop) (W : Claim → BitVec 64 → Prop) : Prop :=
  ∀ c d d', Ready c d → Kept d d' → SameOutside d d' (fun p ↦ ∃ c', RangesApart c c' ∧ W c' p) →
    Ready c d'

/-- A claim's readiness survives each step of the claims on ranges disjoint from it, among the
dispatch's claims (inside its `n` tasks), in every state of the run that a run invariant `Q` covers:
`Q` holds of each memory `Pre` with every claim at its first local state `l0`, gives the job's
invariant `Inv`, every step of the dispatch's claims keeps it, and from a state in `Q` a step of a
claim on a range apart from `c` keeps `c`'s readiness. The interleavings `Linearizable` covers start
from such a state and run only the dispatch's claims' steps, so each of their states is in `Q`. -/
def ReadySteps {L : Type} (Pre Inv : DataMem → Prop) (l0 : Claim → L) (Ready : Claim → DataMem → Prop)
    (steps : Claim → List (DataMem × L → DataMem × L)) (n : Nat) : Prop :=
  ∃ Q : DataMem × (Claim → L) → Prop, (∀ d, Pre d → Q (d, l0)) ∧ (∀ s, Q s → Inv s.1) ∧
    (∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s)) ∧
    ∀ c c', c.stop ≤ n → c'.stop ≤ n → RangesApart c c' → ∀ f ∈ steps c', ∀ s, Q s → Ready c s.1 →
      Ready c (liftStep c' f s).1

/-- The job's invariant holds of every memory that `Same` relates to one where it holds: in the
concurrent run a claim starts from memory that is only `Same` as the sequential run's (the
allocator put the blocks elsewhere). -/
def InvSame (Same : DataMem → DataMem → Prop) (Inv : DataMem → Prop) : Prop :=
  ∀ d d', Same d d' → Inv d → Inv d'

/-- A claim's readiness holds of every memory that `Same` relates to one where it holds, as
`InvSame`. -/
def ReadySame (Same : DataMem → DataMem → Prop) (Ready : Claim → DataMem → Prop) : Prop :=
  ∀ c d d', Same d d' → Ready c d → Ready c d'

/-- **Equal up to the allocator's choice of blocks.** `Same d d'` says that `d'` is `d` with the
heap blocks that the allocator handed out during the dispatch moved by a bijection, and every
pointer to them renamed; which words are pointers is the job's layout, so the job supplies `Same`.
It is an equivalence that the claims respect, and it relates two states only if they agree outside
the blocks handed out during the dispatch (`B d`, `B d'`) and the pointer words that may point into
them (`P`). Equality is one (`B` and `P` empty), for claims that do not allocate. -/
structure UpToBlocks (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) : Prop where
  refl : ∀ d, Same d d
  symm : ∀ d d', Same d d' → Same d' d
  trans : ∀ d d' d'', Same d d' → Same d' d'' → Same d d''
  congr : ∀ c d d', Same d d' → Same (eff c d) (eff c d')
  agree : ∀ d d', Same d d' → ∀ p, ¬ B d p → ¬ B d' p → ¬ P p → d.get? p = d'.get? p

/-- The claims' footprints, the blocks they allocate apart: a claim `c` writes only `W c` and the
blocks `B` of its result (the blocks a claim allocates, which `UpToBlocks`'s `Same` renames), and what
it writes in `W c` depends only on `R c` and `W c`. Neither holds a byte of the thread-local word at
`cell`: the claim reads its worker from the claim, not from memory. -/
def ConfinedB (eff : Claim → DataMem → DataMem) (W R : Claim → BitVec 64 → Prop)
    (B : DataMem → BitVec 64 → Prop) (cell : BitVec 64) : Prop :=
  (∀ c d, SameOutside d (eff c d) (fun p ↦ W c p ∨ B (eff c d) p)) ∧
    (∀ c d d', (∀ p, R c p ∨ W c p → d.get? p = d'.get? p) →
      ∀ p, W c p → (eff c d).get? p = (eff c d').get? p) ∧
    ∀ c i, i < 8 → ¬ W c (cell + BitVec.ofNat 64 i) ∧ ¬ R c (cell + BitVec.ofNat 64 i)

/-- The claims' footprints: a claim `c` writes only `W c`, and what it writes there depends only on
`R c` and `W c` (`ConfinedB` with no block allocated, `confined_iff`). -/
def Confined (eff : Claim → DataMem → DataMem) (W R : Claim → BitVec 64 → Prop)
    (cell : BitVec 64) : Prop :=
  (∀ c d, SameOutside d (eff c d) (W c)) ∧
    (∀ c d d', (∀ p, R c p ∨ W c p → d.get? p = d'.get? p) →
      ∀ p, W c p → (eff c d).get? p = (eff c d').get? p) ∧
    ∀ c i, i < 8 → ¬ W c (cell + BitVec.ofNat 64 i) ∧ ¬ R c (cell + BitVec.ofNat 64 i)

/-- No conflicting footprints of concurrent claims: a byte that one writes and the other reads or writes
is in `A`. -/
def RaceFree (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) : Prop :=
  ∀ c c', Concurrent c c' → ∀ p, W c p → R c' p ∨ W c' p → A p

/-- `A` is made of aligned 8-byte words. The claims access them only by atomic instructions
(`lock`-prefixed read-modify-writes and aligned 8-byte loads), which `TCB-runtime.md` lists. -/
def AtomicWords (A : BitVec 64 → Prop) : Prop :=
  ∀ p, A p → ∃ w : BitVec 64, w.toNat % 8 = 0 ∧ InRange w 8 p ∧ ∀ i < 8, A (w + BitVec.ofNat 64 i)

/-- The label of `parallel::drain` in the pinned prover. -/
def drainLabel : Label := "_RNvCsbEINLP2WzYj_8parallel5drain"

/-- The label of the static `parallel::topology::TOPOLOGY`, a `OnceLock<Topology>`. -/
def topologyLabel : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY"

/-- The label of the static `parallel::pool::POOL`, a `OnceLock<&'static Pool>`. -/
def poolLabel : Label := "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL"

/-- The label of the `tls_index` (a module id and an offset, 8 bytes each) of the local-dynamic access to the
thread-local `parallel::IN_TASK` in the pinned prover: the shim's `…IN_TASK…@TLSLD` operand, RDI at each
`callq __tls_get_addr@PLT` that reaches `IN_TASK` (`fill_eq_table`'s, `prove_execution`'s, `grind`'s). -/
def inTaskTlsIndexLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The label of the `tls_index` (a module id and an offset, 8 bytes each) of the local-dynamic access to the
thread-local `parallel::WORKER_ID` in the pinned prover: the shim's `…WORKER_ID…@TLSLD` operand, RDI at each
`callq __tls_get_addr@PLT` that reaches `WORKER_ID` (`worker_main`'s, which sets it, and each `drain_into_slots`
trampoline's, `mle_eval_par`'s among them, which reads it). -/
def workerIdTlsIndexLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The label of the NTT's thread-local `ntt::scratch::SCRATCH` (`with_scratch`'s) in the pinned prover. -/
def scratchLabel : Label :=
  "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL"

/-- The label of the `tls_index` of the local-dynamic access to `SCRATCH`: the `…SCRATCH…@TLSLD` operand, RDI at
the `callq __tls_get_addr@PLT` of `transpose_lane_major`'s closure. A literal (rule 34: no `String.append` at a
label's every use); `scratchLabel`'s by the `example` below. -/
def scratchTlsIndexLabel : Label :=
  "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The label of `SCRATCH`'s offset in its module's block of thread-local storage: the `…SCRATCH…@DTPOFF`
operand, which the code adds to `__tls_get_addr`'s result. A literal, `scratchLabel`'s by the `example` below. -/
def scratchDtpoffLabel : Label :=
  "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL@DTPOFF"

example : scratchTlsIndexLabel = scratchLabel ++ "@TLSLD" := by decide

example : scratchDtpoffLabel = scratchLabel ++ "@DTPOFF" := by decide

/-- **`SCRATCH`'s `@DTPOFF` is `off`**, a link-time constant: the contracts that name the workers' scratches at
`scratchCell tb off` (`TlsScratch`) read them at `__tls_get_addr`'s result plus `scratchDtpoffLabel`. -/
def ScratchDtpoff [Kraken.Labels] (off : Nat) : Prop := BitVec.ofNat 64 off = addrOf scratchDtpoffLabel

/-- **`__cxa_thread_atexit_impl` is linked**: its address is not null, a link-time fact of the pinned program. The
registration of a thread-local's destructor (`thread_local::destructors::linux_like::register`) tail-calls it only
then; `transpose_lane_major`'s closure registers `SCRATCH`'s. -/
def CxaThreadAtexitLinked [Kraken.Labels] : Prop := (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0

/-- `TOPOLOGY` is initialized (its `Once` word, at offset 16, is `0`, complete), and its
performance and efficiency workers (offsets 0 and 8) are `T ≥ 1` workers in all: `num_threads()`
is `T`. -/
def TopologyAt [Kraken.Labels] (T : Nat) (d : DataMem) : Prop :=
  ∃ perf eff, WordAt d (addrOf topologyLabel) 8 perf ∧
    WordAt d (addrOf topologyLabel + 8#64) 8 eff ∧ WordAt d (addrOf topologyLabel + 16#64) 4 0 ∧
    T = perf + eff ∧ 1 ≤ T

/-- The offset of `Pool::counter`, the next task to claim. -/
def poolCounter : Nat := 128

/-- The offsets of `Pool::entry`, the number of the workers that joined the open dispatch, and of `Pool::exited`, the number of
those that have left it. -/
def poolEntry : Nat := 256
def poolExited : Nat := 384

/-- `CLOSED`, the bit of `Pool::entry` that refuses joins (`crates/prover/parallel/src/lib.rs`). -/
def entryClosed : Nat := 2 ^ 63

/-- The pool's counts of workers, for the pool at `p`: `Pool::entry` and `Pool::exited`. -/
def Counts (p q : BitVec 64) : Prop :=
  InRange (p + BitVec.ofNat 64 poolEntry) 8 q ∨ InRange (p + BitVec.ofNat 64 poolExited) 8 q

/-- The offset of `Pool::job`: the environment (`0` for `None`), the vtable, the task count. -/
def poolJob : Nat := 512

/-- The offset of the `call` method in a `dyn Fn` vtable: after the drop, size and alignment words
and the `call_once` and `call_mut` methods. -/
def vtableCall : Nat := 40

/-- The slot at offset `off` of the vtable at `vt` holds the function `entry`, and the vtable up to
that slot's end does not wrap around. A contract whose code reads a vtable of the pinned
`.data.rel.ro` states it as `VtableSlotAt d (addrOf vt) off (Kraken.label! f)`, with `vt` the
vtable's label and `f` the function the code calls through the slot (the rodata gate's `labels`). -/
def VtableSlotAt (d : DataMem) (vt : BitVec 64) (off : Nat) (entry : Int64) : Prop :=
  WordAt d (vt + BitVec.ofNat 64 off) 8 entry.toBitVec.toNat ∧ NoWrap vt (off + 8)

/-- The job `job` is published in the pool at `p` (`Pool::job` is `Some`), and the vtable's `call`
slot holds the trampoline; the vtable's six words do not wrap around. -/
def JobAt (p : BitVec 64) (job : Job) (d : DataMem) : Prop :=
  job.data ≠ 0 ∧ WordAt d (p + BitVec.ofNat 64 poolJob) 8 job.data.toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 job.vtable.toNat ∧
    WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 job.tasks ∧
    VtableSlotAt d job.vtable vtableCall job.entry

/-- The byte size of `Pool`. -/
def poolBytes : Nat := 640

/-- The stack `drain` needs for itself, above a claim's. -/
def drainFrame : Nat := 128

/-- Every claim that a dispatch among `T` workers can make from the counter's value `c` is ready
in `d`. -/
def AllReady (T : Nat) (job : Job) (c : Nat) (Ready : Claim → DataMem → Prop) (d : DataMem) :
    Prop :=
  ∀ k, ClaimOf T job.tasks k → c ≤ k.start → Ready k d

/-- `drain(pool)`'s precondition (RDI): the stack has `S + drainFrame` bytes, RSP is `8` modulo
`16` (the System V ABI's alignment at a function's entry, which `drain` passes on to the
trampoline it jumps to), `num_threads()` is
`T`, the `Pool` at RDI does not wrap around, its counter holds `c`, the job is published, the
running thread's `WORKER_ID` (at `cell`) holds `w0`, one of the `T` workers (the dispatcher is
worker `0`, and a joined worker that drains has its own index), and the direction flag is clear
(the System V ABI). -/
def DrainPre [Kraken.Labels] (S T : Nat) (job : Job) (cell : BitVec 64) (c w0 : Nat) (m : MachineData) :
    Prop :=
  let p := reg m .rdi
  StackOk m (S + drainFrame) ∧ (rspOf m).toNat % 16 = 8 ∧ TopologyAt T m.dmem ∧ NoWrap p poolBytes ∧
    WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 c ∧ JobAt p job m.dmem ∧
    WordAt m.dmem cell 8 w0 ∧ w0 < T ∧ m.df = false

/-- **The memory a dispatch leaves unstated, `Free`**: in the sequential view every claim runs on
the dispatcher, with its thread-local storage, where in the concurrent run each runs on its worker's
thread. A job whose claims keep a thread-local cache (the NTT's scratch, `TlsScratch`) names the
caches of all the workers, with the memory they may grow into, as `Free` (`ScratchFree`); a job
without one takes nothing (`fun _ ↦ False`). The invariant and every claim's readiness survive any
change to `Free`, also one that unmaps a byte of it (a claim that regrows its line frees the old one), and what a claim writes outside `Free` does not
depend on `Free`. -/
structure FreeFrame (eff : Claim → DataMem → DataMem) (Inv : DataMem → Prop)
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) : Prop where
  inv : ∀ d d', Inv d → KeptOff Free d d' → SameOutside d d' Free → Inv d'
  ready : ∀ c d d', Ready c d → KeptOff Free d d' → SameOutside d d' Free → Ready c d'
  eff : ∀ c d d', SameOutside d d' Free → ∀ p, ¬ Free p → (eff c d).get? p = (eff c d').get? p

/-- `drain`'s postcondition: for some tiling of `c` to the job's task count among `T` workers and
some order of its claims that keeps each worker's claims in index order, memory is the claims'
effects in that order up to `Same`, but for the scratch stack, the pool's counter, `Free` and the
memory the runtime may change (`RtMem` of `σ` and `lines`) outside the blocks handed out during the
dispatch and still live (`NewLive`, whose contents are the claims'); the runtime goes from `σ` and
`lines` to the `σ'` and `lines'` of that frame (`RtStep`), with the job's heap `H` in place there
(`JobHeap`); if `Keep` holds (the job's claims keep the live blocks, `KeepsLiveJob`), each block
live in `σ'` that was not live in `σ` or was a scratch line in `lines` is a worker's scratch line in
`lines'` (`NewLiveIn`); the hole is left alone (`HoleKept`: neither the pool nor the runtime calls
of the claims map a byte of it); the callee-saved registers are kept and the direction flag is
clear. -/
def DrainPost [Kraken.Labels] (S T : Nat) (job : Job) (c : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (Free : BitVec 64 → Prop) (rt : Runtime) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (Keep : Prop) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  (∃ cs π d σ' lines', Tiles T c job.tasks cs ∧ Reorder cs π ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
      (InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts p q) ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
    (Keep → NewLiveIn σ σ' T lines lines' []) ∧ HoleKept m m') ∧
    SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false

/-- `drain`'s postcondition for a linearizable job: for some tiling of `c` to the job's task count
among `T` workers and some order of its claims, memory is the claims' effects in that order up to
`Same`, but for the scratch stack, the pool's counter, `Free` and `RtMem` outside `NewLive`; the
runtime goes to that frame's `σ'` and `lines'` (`RtStep`), with the job's heap in place there
(`JobHeap`) and each block live there that was not live in `σ` or was a scratch line in `lines` in the
job's heap there or a scratch line in `lines'` (`NewLiveIn` with the heap as `extra`); the hole is left alone (`HoleKept`); the callee-saved
registers are kept and the direction flag is clear. -/
def DrainPostAnyOrder [Kraken.Labels] (S T : Nat) (job : Job) (c : Nat)
    (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop) (Free : BitVec 64 → Prop)
    (rt : Runtime) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m m' : MachineData) :
    Prop :=
  let p := reg m .rdi
  (∃ cs π d σ' lines', Tiles T c job.tasks cs ∧ π.Perm cs ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
      (InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts p q) ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
    NewLiveIn σ σ' T lines lines' (H m'.dmem) ∧ HoleKept m m') ∧
    SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false

/-! ### A linearizable job's code, step by step -/

/-- The address that the memory operand `e` of an instruction with address size `as` names, with the
registers `regs`, the instruction spanning `p` (Kraken's `AddrExpr.interp`, zero-extended as Kraken's
read-modify-writes take it). -/
def operandAddr [Kraken.Labels] (as : Width) (e : AddrExpr) (regs : Reg64s) (p : Std.Rco Int64) :
    BitVec 64 :=
  letI : AddressSize := ⟨as⟩
  (e.interp regs p).zeroExtend 64

/-- **The atomic instruction forms**: the instruction `i`, spanning `p`, with the registers `regs`,
accesses the word of `w` bytes at `a` as a whole, in one of the forms that x86-64 performs atomically:
a `lock`-prefixed read-modify-write (`lock xadd` for `fetch_add`, `lock cmpxchg` for
`compare_exchange` and each try of `fetch_min`'s loop, `lock inc`, `lock dec`), an `xchg` with a memory
operand (`swap`, atomic without a prefix), or a `mov` load of the whole word into a register (an
aligned load reads one write whole). The operand's width is the word's. -/
def AtomicForm [Kraken.Labels] (i : Instr) (regs : Reg64s) (p : Std.Rco Int64) (a : BitVec 64)
    (w : Nat) : Prop :=
  match i with
  | .regular as ow (.lock _ e) => ow.bytes = w ∧ operandAddr as e regs p = a
  | .regular as ow (.xchg (.mem e) _) => ow.bytes = w ∧ operandAddr as e regs p = a
  | .regular as ow (.mov (.reg _) (.regOrMem (.mem e))) => ow.bytes = w ∧ operandAddr as e regs p = a
  | _ => False

/-- The machine at `st`, running the laid out program `exe`, is about to run an atomic access
(`AtomicForm`) to one of the words `L`, each an address and a byte count: the directive at `st.pc` is
that instruction. -/
def AtomicAt [Kraken.Labels] (exe : Executable) (L : List (BitVec 64 × Nat)) (st : MachineState) :
    Prop :=
  ∃ k i sz, exe.program[k]? = some { directive := .instr i, size := sz } ∧ 0 < sz ∧
    exe.addrOf k = st.pc ∧ ∃ a ∈ L, AtomicForm i st.data.regs ⟨exe.addrOf k, exe.addrOf (k + 1)⟩ a.1 a.2

/-- The words `L` are naturally aligned words of 1, 2, 4 or 8 bytes, which x86-64 accesses whole. A
job's atomic words may live in a block a claim allocates during the dispatch (the Merkle builder's
flags): the job names them as a function of memory, `L d`, aligned in every memory `d`. -/
def AlignedWords (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ a ∈ L, (a.2 = 1 ∨ a.2 = 2 ∨ a.2 = 4 ∨ a.2 = 8) ∧ a.1.toNat % a.2 = 0

/-- The byte `q` is one of the words `W`, each an address and a byte count. -/
def InWords (W : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := ∃ a ∈ W, InRange a.1 a.2 q

/-- The span `sp` of a memory access (Kraken's `require_access` span; an access that wraps around is two
spans) holds only bytes of `A`. -/
def SpanIn (A : BitVec 64 → Prop) (sp : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a : BitVec 64, sp.lower.val ≤ a.toNat → a.toNat < sp.upper.val → A a

/-- **Kraken's `Effects.All` with its data accesses confined**: the effects reach `post`, as `All`
says, and every read Kraken's semantics asks access for (`require_read_access`) is of bytes of `Rd`
and every write (`require_write_access`) of bytes of `Wr`. Kraken's `All` passes over the requests;
this one checks them, so a run under it accesses only those bytes (instruction fetches aside). -/
def AllIn (Rd Wr : BitVec 64 → Prop) (post : MachineState → Prop) : Effects → Prop
  | .done a => post a
  | @Kraken.Effects.undefined _ _ _ cont => ∀ v, AllIn Rd Wr post (cont v)
  | .require_read_access sp cont => SpanIn Rd sp ∧ AllIn Rd Wr post (cont ())
  | .require_write_access sp cont => SpanIn Wr sp ∧ AllIn Rd Wr post (cont ())
  | .require_exec_access _ cont => AllIn Rd Wr post (cont ())
  | _ => False

/-- One step of the laid out program `exe`, as `step1`, that reads only `Rd` and writes only `Wr`. -/
def step1In (exe : Executable) (Rd Wr : BitVec 64 → Prop) (s : MachineState)
    (post : MachineState → Prop) : Prop :=
  AllIn Rd Wr post (Executable.step exe s .done)

/-- The return of a call entered at `m`, as `Spec` states it: at `m`'s return address, RSP `8` above,
in a state `Q` relates to `m`. -/
def RetOf (Q : MachineData → MachineData → Prop) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data

/-- **A call of `memcpy`, `memmove`, `memset` or `bcmp`, taken as one step**: functions with no machine proof
of their own (the C library's), each called at its entry as its runtime contract asks (`MemcpySpec`,
`MemsetSpec`, `BcmpSpec`, with some `S` bytes of stack), whose accesses are the contract's region, within `Rd` and `Wr`, and
every return the contract allows reaches `post`. The regions: `memcpy` and `memmove` read their source and write their
destination, `memset` writes its destination, `bcmp` reads its two strings and writes none; each its stack and return address.
None touches the runtime's memory. That a call accesses only its region is trusted (`TCB-runtime.md`, the x86-TSO item). -/
def MemCallIn [Kraken.Labels] (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  let m := st.data
  let n := (reg m .rdx).toNat
  (∃ S, rt.budget ≤ S ∧ st.pc = Kraken.label! "memcpy" ∧ MemcpyPre m ∧ StackOk m S ∧ m.df = false ∧
    (∀ q, InRange (reg m .rsi) n q ∨ scratchRet m S q → Rd q) ∧
    (∀ q, InRange (reg m .rdi) n q ∨ scratch m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) m st' → post st') ∨
  (∃ S, rt.budget ≤ S ∧ st.pc = Kraken.label! "memmove" ∧ MemmovePre S m ∧ m.df = false ∧
    (∀ q, InRange (reg m .rsi) n q ∨ scratchRet m S q → Rd q) ∧
    (∀ q, InRange (reg m .rdi) n q ∨ scratch m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false) m st' → post st') ∨
  (∃ S, rt.budget ≤ S ∧ st.pc = Kraken.label! "memset" ∧ MemsetPre m ∧ StackOk m S ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q) ∧ (∀ q, InRange (reg m .rdi) n q ∨ scratch m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) m st' → post st') ∨
  (∃ S, rt.budget ≤ S ∧ st.pc = Kraken.label! "bcmp" ∧ BcmpPre S m ∧ m.df = false ∧
    (∀ q, InRange (reg m .rdi) n q ∨ InRange (reg m .rsi) n q ∨ scratchRet m S q → Rd q) ∧
    (∀ q, scratch m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ BcmpPost S m m' ∧ m'.df = false) m st' → post st')

/-- **A call of `calloc`, taken as one step**, as its contract (`CallocSpec`) asks, with some `S` bytes of stack and the
runtime at some `σ`: its stack and return address are within `Rd` and `Wr`; its accesses to the runtime's memory and to unmapped
memory, the block it hands out included, are the runtime's (`CallocSpec`'s `RtPost` bounds them), not the claim's. That
the allocator's own accesses touch no byte of a claim's footprint is trusted (`TCB-runtime.md`). -/
def CallocIn [Kraken.Labels] (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  let m := st.data
  ∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "calloc" ∧ RtPre rt S σ m ∧
   0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ m.df = false ∧
   (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
   ∀ st', RetOf (fun m m' ↦ CallocPost rt S σ m m' ∧ m'.df = false) m st' → post st'

/-- **A call of the C library that has a contract and ends by itself**: `MemCallIn` or `CallocIn`. -/
def LeafCallIn [Kraken.Labels] (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  MemCallIn rt Rd Wr st post ∨ CallocIn rt Rd Wr st post

/-- **One step inside a segment of the machine** (`Safe.move`): an instruction of the prover's code, or a call of `memcpy`,
`memmove`, `memset` or `bcmp`. No such step touches the runtime's memory, so a segment has no effect on it but at its end. -/
def RunStepIn [Kraken.Labels] (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  step1In exe Rd Wr st post ∨ MemCallIn rt Rd Wr st post

/-- One step of a claim's code that accesses only `Rd` and `Wr`: an instruction (`step1In`), or a
call of the C library's `memcpy`, `memmove`, `memset`, `bcmp` or `calloc` (`LeafCallIn`). -/
def step0In [Kraken.Labels] (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  step1In exe Rd Wr st post ∨ LeafCallIn rt Rd Wr st post

/-- **A call of std's `Once::call`, taken as one step**, as its contract (`OnceCallSpec`) with the
runtime at `σ` and `S` bytes of stack for the closure: from its entry (`OncePre`, as the contract's),
the closure at `f` (the vtable's `call_mut` word) running, from every `OnceCallback`, under `step0In`
with the closure's accesses `Rc` and `Wc` to its return (`OnceReturn`, and `Q`) or a stop entry;
`Once::call`'s own accesses (the `Once` word, the vtable's word, its stack) and the closure's are
within `Rd` and `Wr`, and every return `OnceCallSpec` allows (`OncePost`, the hole left alone
included), or a stop entry, reaches `post`. The closure is the prover's code, whose own steps are
confined (`step1In`); that `Once::call`'s own code accesses only its region and maps and unmaps no
memory is trusted (`TCB-runtime.md`). -/
def OnceCallIn [Kraken.Labels] (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  let m := st.data
  ∃ (S : Nat) (σ : RtState) (f : Int64) (Rc Wc : BitVec 64 → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    st.pc = Kraken.label! onceCallLabel ∧ (rt.pre σ ∧ OncePre rt S σ f m) ∧
    (∀ q, InRange (reg m .rdi) 4 q ∨ InRange (reg m .rdx + 32#64) 8 q ∨
      scratchRet m (S + onceFrame) q ∨ Rc q → Rd q) ∧
    (∀ q, InRange (reg m .rdi) 4 q ∨ scratch m (S + onceFrame) q ∨ Wc q → Wr q) ∧
    (WordAt m.dmem (reg m .rdi) 4 3 → ∀ m1, OnceCallback rt S σ m m1 →
      Eventually (step0In exe rt Rc Wc)
        (fun st₂ ↦ RetOf (fun m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2) m1 st₂ ∨ AtStop st₂) ⟨m1, f⟩) ∧
    ∀ st', RetOf (OncePost rt S σ Q) m st' ∨ AtStop st' → post st'

/-- **An open call of `Once::call`**, whose closure the claim runs: the call's entry `m`, the closure's entry `m1`, and the
stack `S` that the closure has. -/
structure OnceRun where
  S : Nat
  m : MachineData
  m1 : MachineData

/-- The `Once` word at `a` while an initializer runs: RUNNING (`1`), or RUNNING with a waiting caller (`QUEUED`, `5`). -/
def OnceRunning (d : DataMem) (a : BitVec 64) : Prop := WordAt d a 4 1 ∨ WordAt d a 4 5

/-- **`Once::call` begins**: at its entry, with the word INCOMPLETE (`3`), it sets the word RUNNING and enters the closure
at `f`, as `OnceCallback` says. One atomic action, the exchange of the word (`lock cmpxchgl`). The entry of `Once::call` also reads the GOT slots of `syscall` and
`__errno_location`; no `Rd` lists them, because no claim can write them (`Disp.Fixed`: `GotApart` and `ThreadRo`). Its stack, its return address
and the vtable's word are within `Rd`, and the stack within `Wr`. -/
def OnceBeginIn [Kraken.Labels] (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : OnceRun → MachineState → Prop) : Prop :=
  let m := st.data
  ∃ (S : Nat) (σ : RtState) (f : Int64), st.pc = Kraken.label! onceCallLabel ∧ (rt.pre σ ∧ OncePre rt S σ f m) ∧
    WordAt m.dmem (reg m .rdi) 4 3 ∧
    (∀ q, InRange (reg m .rdx + 32#64) 8 q ∨ scratchRet m (S + onceFrame) q → Rd q) ∧
    (∀ q, scratch m (S + onceFrame) q → Wr q) ∧
    ∀ m1, OnceCallback rt S σ m m1 → OnceRunning m1.dmem (reg m .rdi) → post ⟨S, m, m1⟩ ⟨m1, f⟩

/-- **`Once::call` publishes and returns**: at the closure's return, in the call `o` that this claim opened, with the
callee-saved registers and `Once::call`'s frame, up to its return address, as at the closure's entry and the word still RUNNING, it sets the word COMPLETE
(`0`) and returns to its caller, nothing else changed but its stack. One atomic action, the exchange of the word (`xchgl`). -/
def OnceEndIn (Rd Wr : BitVec 64 → Prop) (o : OnceRun) (st : MachineState) (post : MachineState → Prop) : Prop :=
  let m2 := st.data
  st.pc = retOf o.m1 ∧ rspOf m2 = rspOf o.m1 + 8#64 ∧
    (∀ g, calleeSaved g = true → m2.regs.get64 g = o.m1.regs.get64 g) ∧ m2.df = false ∧
    (∀ p, InRange (rspOf o.m1) ((rspOf o.m - rspOf o.m1).toNat + 8) p → m2.dmem.get? p = o.m1.dmem.get? p) ∧
    OnceRunning m2.dmem (reg o.m .rdi) ∧
    (∀ q, scratchRet o.m (o.S + onceFrame) q → Rd q) ∧ (∀ q, scratch o.m (o.S + onceFrame) q → Wr q) ∧
    ∀ st', st'.pc = retOf o.m → rspOf st'.data = rspOf o.m + 8#64 →
      (∀ g, calleeSaved g = true → st'.data.regs.get64 g = o.m.regs.get64 g) → st'.data.df = false →
      Kept m2.dmem st'.data.dmem → HoleKept m2 st'.data → WordAt st'.data.dmem (reg o.m .rdi) 4 0 →
      SameOutside m2.dmem st'.data.dmem (fun p ↦ InRange (reg o.m .rdi) 4 p ∨ scratch o.m (o.S + onceFrame) p) → post st'

/-- **`Once::call` on a COMPLETE word** (`0`): it returns at once, nothing changed but its stack (`OncePost`'s second case). -/
def OnceDoneIn [Kraken.Labels] (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : MachineState → Prop) : Prop :=
  let m := st.data
  ∃ (S : Nat) (σ : RtState) (f : Int64), st.pc = Kraken.label! onceCallLabel ∧ (rt.pre σ ∧ OncePre rt S σ f m) ∧
    WordAt m.dmem (reg m .rdi) 4 0 ∧
    (∀ q, InRange (reg m .rdx + 32#64) 8 q ∨ scratchRet m (S + onceFrame) q → Rd q) ∧
    (∀ q, scratch m (S + onceFrame) q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∀ g, calleeSaved g = true → m'.regs.get64 g = m.regs.get64 g) ∧ m'.df = false ∧
      Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (scratch m (S + onceFrame)) ∧ HoleKept m m') m st' → post st'

/-- **One step of a segment, its accesses confined to `Rd` and `Wr`**: an instruction of the
prover's code (`step1In`: the claim's own code, and the code of every function it calls that has a
machine proof of its own, which runs inline), or a call, taken as one step, of a function with no
machine proof (`LeafCallIn`: `memcpy`, `memmove`, `memset`, `bcmp`, `calloc`; `OnceCallIn`: `Once::call`) whose
contract's region (for `calloc`, only its stack) is within `Rd` and `Wr`. -/
def SegStepIn [Kraken.Labels] (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  step0In exe rt Rd Wr st post ∨ OnceCallIn exe rt Rd Wr st post

/-- **A call of the C library that uses the runtime's memory; it ends a segment**: one step, by a claim that runs on the thread
whose block of thread-local storage is at `tb`. These functions have no machine proof. The deep pass's
trampoline calls them for the worker's scratch line: `__tls_get_addr` (`SCRATCH`'s address; the step starts
at its procedure linkage table entry, `PltJmp`; no footprint holds the GOT slot that this entry reads, `Conf.Good`, so
its code never runs as plain instructions: on a worker the host's code would return the dispatcher's block),
`__cxa_thread_atexit_impl` (the tail call of `std`'s `register`), `posix_memalign` (the new line) and `free`
(`FreeIn`, the old line), both in `finish_grow`. `__tls_get_addr` is here too: its contract (`TlsGetAddrSpec`)
lets it change the runtime's memory, as for a block that the loader makes at the first use. Each is called at its entry as its runtime contract asks, and every
return that the contract allows reaches `post`. Its stack and return address, and the caller's bytes that its
contract names (the 16-byte `tls_index`, the 8-byte `out`, the freed block), are within `Rd` and `Wr`; its
accesses to the runtime's memory and to unmapped memory are the runtime's, as `calloc`'s (`CallocIn`, the last case). That
a call accesses only its region is trusted (`TCB-runtime.md`, the x86-TSO item). -/
def RtCallIn [Kraken.Labels] (rt : Runtime) (tb : BitVec 64) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  let m := st.data
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "__tls_get_addr@PLT" ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧
    NoWrap (reg m .rdi) 16 ∧ m.df = false ∧
    (∀ q, scratchRet m S q ∨ InRange (reg m .rdi) 16 q → Rd q) ∧
    (∀ q, scratchRet m S q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧
      m'.df = false) m st' → post st') ∨
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "__cxa_thread_atexit_impl" ∧ RtPre rt S σ m ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      HoleKept m m') ∧ m'.df = false) m st' → post st') ∨
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "posix_memalign" ∧ PosixMemalignPre rt S σ m ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧ (∀ q, InRange (reg m .rdi) 8 q → Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ PosixMemalignPost rt S σ m m' ∧ m'.df = false) m st' → post st') ∨
  (∃ S σ, rt.Takes S σ ∧ st.pc = Kraken.label! "malloc" ∧ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false ∧
    (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false) m st' → post st') ∨
  CallocIn rt Rd Wr st post

/-- **A call of `free` that ends a segment**: at its entry, as `FreeSpec` asks, its stack and the block within `Rd`
and `Wr`; every return the contract allows reaches `post`, which takes the bytes freed: from the call on they are
not the claim's. -/
def FreeIn [Kraken.Labels] (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : (BitVec 64 → Prop) → MachineState → Prop) : Prop :=
  let m := st.data
  ∃ S σ n, rt.Takes S σ ∧ st.pc = Kraken.label! "free" ∧ FreePre rt S σ n m ∧ m.df = false ∧
    (∀ q, scratchRet m S q ∨ (reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false) m st' →
      post (fun q ↦ reg m .rdi ≠ 0 ∧ InRange (reg m .rdi) n q) st'

/-- **A call of `realloc` that ends a segment**, as `free`: at its entry, as `ReallocSpec` asks, its stack and the old
block within `Rd` and `Wr`; every return the contract allows reaches `post`, which takes the bytes given back: on success
the old block's that are not in the new one. -/
def ReallocIn [Kraken.Labels] (rt : Runtime) (Rd Wr : BitVec 64 → Prop) (st : MachineState)
    (post : (BitVec 64 → Prop) → MachineState → Prop) : Prop :=
  let m := st.data; let p := reg m .rdi; let n := (reg m .rsi).toNat
  ∃ S σ n0, rt.Takes S σ ∧ st.pc = Kraken.label! "realloc" ∧ RtPre rt S σ m ∧ (p, n0) ∈ σ.live ∧ Mapped m.dmem p n0 ∧
    NoWrap p n0 ∧ (∀ i < n0, ¬ scratchRet m S (p + BitVec.ofNat 64 i)) ∧ 0 < n ∧ m.df = false ∧
    (∀ q, scratchRet m S q ∨ InRange p n0 q → Rd q ∧ Wr q) ∧
    ∀ st', RetOf (fun m m' ↦ let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false) m st' →
      post (fun q ↦ reg st'.data .rax ≠ 0 ∧ InRange p n0 q ∧ ¬ InRange (reg st'.data .rax) n q) st'

/-- The dispatch's shared ghost state: the runtime's state; for each worker the live blocks it holds for its
scratch (its line at rest; while it regrows the line, the new block and the old one); and the freed bytes that no
live block holds since. -/
structure Ghost where
  rt : RtState
  tok : Nat → List (BitVec 64 × Nat)
  gone : BitVec 64 → Prop

/-- The block of a scratch's lines, if it has any. -/
def lineTok (line : BitVec 64 × Nat) : List (BitVec 64 × Nat) := if 0 < line.2 then [lineBlock line] else []

/-- `γ` holds on memory `d`: the runtime is in place, each worker's blocks are live, no block is held by two
workers, and no freed byte is in a live block. -/
def GhostOk [Kraken.Labels] (rt : Runtime) (T : Nat) (γ : Ghost) (d : DataMem) : Prop :=
  RtAt rt γ.rt d ∧ (∀ w < T, ∀ b ∈ γ.tok w, b ∈ γ.rt.live) ∧
    (∀ w < T, ∀ w' < T, w ≠ w' → ∀ b ∈ γ.tok w, b ∉ γ.tok w') ∧
    ∀ q, γ.gone q → ¬ InWords γ.rt.live q

/-- What a run of worker `w`'s code from memory `d` to `d'` does to the ghost state. A mapped byte stays mapped unless
the runtime owned it or `w` held it. The other workers' blocks stay as they are. A live block stays live unless `w`
held it. The runtime then owns only what it owned, what was unmapped, or bytes of `w`'s blocks; a block new to the
live ones is made of such bytes; a block new to `w` is new to the live ones. A freed byte stays freed unless a new
live block holds it. -/
def GhostStep (w : Nat) (γ γ' : Ghost) (d d' : DataMem) : Prop :=
  let Src := fun q ↦ γ.rt.own q ∨ (d.get? q).isNone ∨ InWords (γ.tok w) q
  KeptOff (fun q ↦ γ.rt.own q ∨ InWords (γ.tok w) q) d d' ∧ (∀ w', w' ≠ w → γ'.tok w' = γ.tok w') ∧
    (∀ b ∈ γ.rt.live, b ∈ γ'.rt.live ∨ b ∈ γ.tok w) ∧ (∀ q, γ'.rt.own q → Src q) ∧
    (∀ b ∈ γ'.rt.live, b ∉ γ.rt.live → ∀ q, InRange b.1 b.2 q → Src q) ∧
    (∀ b ∈ γ'.tok w, b ∈ γ.tok w ∨ b ∉ γ.rt.live) ∧
    (∀ q, γ.gone q → γ'.gone q ∨ ∃ b ∈ γ'.rt.live, b ∉ γ.rt.live ∧ InRange b.1 b.2 q) ∧ SameThreads γ.rt γ'.rt

/-- Worker `w` is between two claims in memory `d`: its `SCRATCH` is at rest (`ScratchAt`: not borrowed) and
the only block it holds is its line. -/
def AtRest (tbs : Nat → BitVec 64) (off : Nat) (γ : Ghost) (d : DataMem) (w : Nat) : Prop :=
  ∃ line, ScratchAt d (scratchCell (tbs w) off) line ∧ γ.tok w = lineTok line

/-- What may happen to the model's state `s` while claim `c` waits between two of its steps: nothing
(the pool's own writes), or one step of a claim of the dispatch's `n` tasks among `T` workers that
runs concurrently with `c` (another worker's, on a range apart). `SinkCodeSteps` (`Statement/Commit/X64.lean`) uses it. -/
def OtherStep {Loc : Type} (T n : Nat) (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (c : Claim) (s s' : DataMem × (Claim → Loc)) : Prop :=
  s' = s ∨ ∃ c', ClaimOf T n c' ∧ Concurrent c c' ∧ ∃ f ∈ steps c', s' = liftStep c' f s

/-- The offsets of the dispatch lock (a 4-byte futex word and its poison byte), the panic lock,
and the panic payload (`0` for `None`). -/
def poolDispatchLock : Nat := 536
def poolPanicLock : Nat := 544
def poolPanicPayload : Nat := 552

/-- The offsets of the workers' array and its length. -/
def poolWorkers : Nat := 576
def poolWorkersLen : Nat := 584

/-- The byte size of a `Worker`, and the offsets in it of its thread's handle (a pointer, then its
`OnceLock`'s 4-byte `Once` word) and its parked flag. -/
def workerBytes : Nat := 24
def workerThread : Nat := 0
def workerOnce : Nat := 8
def workerParked : Nat := 16

/-- The offset of the 4-byte parker word in a thread's handle. -/
def threadParker : Nat := 40

/-- The byte size of a thread handle's block: `std::thread::Thread` is `Pin<Arc<Inner, System>>`, a pointer to
the `Arc`'s block of 48 bytes from `malloc` (its strong and weak counts at `0` and `8`, then `Inner`, the parker
word at `threadParker`). The pinned assembly's `Thread::new`
(`_RNvMs_NtNtCs8ZKwes1zzDd_3std6thread6threadNtB4_6Thread3new`, `rustc_prover/shim/asm/prover-x86v3clmul.s`,
lines 405704 to 405726) calls `malloc(48)` and writes the counts `1` at `0` and `8` and the parker word `0` at
`40`. -/
def threadBytes : Nat := 48

/-- The pool's memory: the `Pool` at `p`, its workers' array of `T` workers at `wp`, and the
parker word of each started worker's thread, which the dispatcher's wake writes. With one thread there
is none: every dispatch tests for two threads before it reads `POOL`, and otherwise runs its closure in
place, so no code sets the pool up or reads it. -/
def PoolMem (p wp : BitVec 64) (T : Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  2 ≤ T ∧ (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨
    ∃ i < T, WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + workerOnce)) 4 0 ∧
      InRange (BitVec.ofNat 64 (wordOf d (wp + BitVec.ofNat 64 (workerBytes * i)) 8) +
        BitVec.ofNat 64 threadParker) 4 q)

/-- `TOPOLOGY`'s bytes a dispatch reads: the two counts and the `Once` word. -/
def topoBytes : Nat := 20

/-- `POOL`'s bytes a dispatch reads: the pool's address and the `Once` word. -/
def poolStaticBytes : Nat := 12

/-- The statics a dispatch reads and keeps, besides `GLOBAL_PANIC_COUNT`: `TOPOLOGY`'s first 20 bytes
(`topoBytes`), `POOL`'s first 12 (`poolStaticBytes`) and the dispatching thread's `WORKER_ID` at `cell`.
These are exactly the statics' bytes a dispatch reads (in the pinned assembly, function 593, lines
234613–234660: `TOPOLOGY` at `+0` and `+8`, 8 bytes each, and its `Once` state at `+16`, 4 bytes; `POOL`'s
word at `+0`, 8 bytes, and its `Once` state at `+8`, 4 bytes), so the statics' padding is not among them.
The escaping closures write `TOPOLOGY`'s bytes `0..16` and `POOL`'s `0..8`, and a `Once` state is a 4-byte
word. -/
def DispatchStatics [Kraken.Labels] (cell q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange cell 8 q

/-- **The memory a dispatch reads and keeps**, besides `GLOBAL_PANIC_COUNT`: the pool's memory (`PoolMem`) and
the statics (`DispatchStatics`). A call that dispatches leaves it as the next dispatch needs it only if none of
the call's other writes reaches it. -/
def DispatchShared [Kraken.Labels] (p wp : BitVec 64) (T : Nat) (cell : BitVec 64) (d : DataMem)
    (q : BitVec 64) : Prop :=
  PoolMem p wp T d q ∨ DispatchStatics cell q

/-- The label of `std::panicking::panic_count::GLOBAL_PANIC_COUNT`. -/
def globalPanicCountLabel : Label :=
  "_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

/-- **No thread is panicking**: `GLOBAL_PANIC_COUNT` is `0`. A mutex guard (the pool's dispatch
lock, inlined at every dispatch) reads it, its high bit (`ALWAYS_ABORT`) shifted out, and calls
`panic_count::is_zero_slow_path` only when it is not `0`; at `0` the guard is not poisoned. A panic
ends the run at a stop entry (`stopEntries`), so in a run that returns the count stays `0`. -/
def NoPanic [Kraken.Labels] (d : DataMem) : Prop := WordAt d (addrOf globalPanicCountLabel) 8 0

/-- The pool between two dispatches: `POOL` holds `p` and is initialized, the `Pool` at `p` is data
memory that does not wrap around, both locks are free and not poisoned, no panic payload is
pending, the workers' array of `T` workers at `wp` is data memory, each started worker's parker
word too, and no thread is panicking (`NoPanic`). -/
def PoolAt [Kraken.Labels] (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  WordAt d (addrOf poolLabel) 8 p.toNat ∧ WordAt d (addrOf poolLabel + 8#64) 4 0 ∧
    Mapped d p poolBytes ∧ NoWrap p poolBytes ∧
    WordAt d (p + BitVec.ofNat 64 poolDispatchLock) 5 0 ∧
    WordAt d (p + BitVec.ofNat 64 poolPanicLock) 5 0 ∧
    WordAt d (p + BitVec.ofNat 64 poolPanicPayload) 8 0 ∧
    WordAt d (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧
    WordAt d (p + BitVec.ofNat 64 poolWorkersLen) 8 T ∧
    Mapped d wp (workerBytes * T) ∧ NoWrap wp (workerBytes * T) ∧
    (∀ q, PoolMem p wp T d q → (d.get? q).isSome) ∧ NoPanic d

/-- The label of `OnceLock<Topology>::initialize`, which `TOPOLOGY`'s first reader calls. -/
def topologyInitLabel : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockNtNtCsbEINLP2WzYj_8parallel8topology8TopologyE10initializeNCINvB2_11get_or_initNvBV_16default_topologyE0zEBX_"

/-- The label of `OnceLock<&Pool>::initialize`, which `POOL`'s first reader calls. -/
def poolInitLabel : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockRNtCsbEINLP2WzYj_8parallel4PoolE10initializeNCINvB2_11get_or_initNCNvBW_4pool0E0zEBW_"

/-- **The live blocks a call adds come from the runtime**: each block live in `σ'` that was not live in `σ`
holds only bytes that the runtime owned at the call's entry `m` or that were unmapped there. The allocator
hands out nothing else (`Handed`); a contract whose code allocates and keeps blocks states it. -/
def NewFromRt (σ σ' : RtState) (m : MachineData) : Prop :=
  ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone

/-! ## std's private statics

The setups of `TOPOLOGY` and `POOL` run code of std that writes statics of std that the prover's own code never names. They are the
PROGRAM's memory (`.data`, `.bss`, and `.tdata` in the dispatcher's block of thread-local storage), so the contracts name them in what
they write and ask at the entry that the runtime does not own them (`StaticsReady`). -/

/-- `std::thread::spawn_unchecked`'s `MIN`: the default stack size plus one, `0` until the first spawn (8 bytes). -/
def spawnMinLabel : Label := "_RNvNCNvNtNtCs8ZKwes1zzDd_3std6thread9lifecycle15spawn_unchecked03MIN.0"
/-- `min_stack_size`'s `DLSYM`: `1` until `dlsym` is asked for `__pthread_get_minstack`, then its answer (8 bytes). -/
def minStackDlsymLabel : Label :=
  "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix14min_stack_size5DLSYM.1"
/-- `ENV_LOCK`, the lock on the environment (12 bytes: the state word, the writers' word, the poison byte). -/
def envLockLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys3env4unix8ENV_LOCK"
/-- `try_statx`'s `STATX_SAVED_STATE` (1 byte). -/
def statxStateLabel : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys2fs4unix9try_statx17STATX_SAVED_STATE.0"
/-- `SPAWN_HOOKS`' offset in its module's block of thread-local storage (one of `startLocals`). -/
def spawnHooksDtpoffLabel : Label :=
  "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@DTPOFF"
/-- `SPAWN_HOOKS` of the thread whose block of thread-local storage is at `tb` (16 bytes): the list of hooks at `0`, its state byte at
`8` (`1` until its destructor is registered). -/
def spawnHooksCell [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf spawnHooksDtpoffLabel
/-- The C library's `__pthread_get_minstack`, the function whose address `dlsym` gives `min_stack_size`. -/
def minStackFnLabel : Label := "__pthread_get_minstack"

/-- **The statics that the pool's setup writes** besides `POOL`, `tb` the dispatcher's block of thread-local storage: `MIN`, `DLSYM`,
`ENV_LOCK` (taken and given back), the dispatcher's `SPAWN_HOOKS`, and `startStatics`, `ThreadId`'s `COUNTER` among them: each
spawn takes a number from it. -/
def spawnStatics [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf spawnMinLabel, 8), (addrOf minStackDlsymLabel, 8), (addrOf envLockLabel, 12), (spawnHooksCell tb, 16)] ++
    startStatics.map fun l ↦ (addrOf l.1, l.2)

/-- **The statics that `TOPOLOGY`'s setup writes** besides `TOPOLOGY`: `ENV_LOCK`, `STATX_SAVED_STATE`, the dispatcher's `KEYS` (its
hash set takes the keys, and draws them if nobody has), `OS_FUNCTIONS`, and the three statics of `getrandom`. -/
def topoStatics [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf envLockLabel, 12), (addrOf statxStateLabel, 1), (tb + addrOf keysDtpoffLabel, 24),
    (addrOf "_RNvNtNtNtCskADBYZwJmSU_4core2io5error12os_functions12OS_FUNCTIONS", 8),
    (addrOf "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE", 8),
    (addrOf "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0", 1),
    (addrOf "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0", 1)]

/-- **The statics `rs` at a setup's entry `m`**, with `S` bytes of stack and the runtime at `σ`: data memory that does not wrap around,
apart from the runtime's GOT slots, pairwise apart, off the stack and the return address, not the runtime's, and none of the bytes
`R` that the setup reads or writes under another name. -/
def StaticsReady [Kraken.Labels] (S : Nat) (σ : RtState) (rs : List (BitVec 64 × Nat)) (R : BitVec 64 → Prop) (m : MachineData) :
    Prop :=
  (∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2) ∧ rs.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    ∀ r ∈ rs, ∀ p, InRange r.1 r.2 p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ¬ R p

/-- **The statics' values that the setups count on**: `ENV_LOCK` is free (else a reader waits); `DLSYM` is the image's `1`, or `0` (no
such function), or the address of `__pthread_get_minstack` (the code calls any other word); the dispatcher has no spawn hook, and its
`SPAWN_HOOKS`' state byte is `1` (not used yet) or `0`. (`getrandom`'s statics: `RandomStatics`.)
Std's stored stack size `MIN` is `0` (not read yet) or 2 MiB plus one, the default. A setup that finds another value takes the stack size from it and
asks no environment (MinStack, `TCB-runtime.md`).
It speaks of a view in which each lookup of the environment, spawn or draw of random keys by another thread has not begun, or has ended. In the real bytes
`ENV_LOCK` can count other readers, and `DEVICE`'s `Once` word can be `1`, at the entry or at a return (`TCB-runtime.md`: ENV-READERS, STD-RANDOM). -/
def StdUsable [Kraken.Labels] (tb : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (addrOf envLockLabel) 4 0 ∧
    (WordAt d (addrOf minStackDlsymLabel) 8 1 ∨ WordAt d (addrOf minStackDlsymLabel) 8 0 ∨
      WordAt d (addrOf minStackDlsymLabel) 8 (addrOf minStackFnLabel).toNat) ∧
    WordAt d (spawnHooksCell tb) 8 0 ∧ (∃ b ≤ 1, WordAt d (spawnHooksCell tb + 8#64) 1 b) ∧
    (WordAt d (addrOf spawnMinLabel) 8 0 ∨ WordAt d (addrOf spawnMinLabel) 8 (2097152 + 1))

/-- The byte `p` is in one of the regions `rs`. -/
def InStatics (rs : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop := ∃ r ∈ rs, InRange r.1 r.2 p

/-- `POOL` is not initialized: its `Once` word, at offset 8, is the image's `3` (`INCOMPLETE`). The dispatch's fast path calls the setup
when the word is not `0`. (While it is being initialized, a call would wait; after a stopped setup the run is over.) -/
def PoolUninit [Kraken.Labels] (d : DataMem) : Prop := WordAt d (addrOf poolLabel + 8#64) 4 3

/-- **The workers' fresh scratches**: worker `i` of `1` to `T - 1` has its block of thread-local
storage at `tbs i`, whose `SCRATCH` (at `@DTPOFF` `off`) holds the scratch a thread starts with
(`scratchEmpty`), in bytes taken from the runtime's memory or unmapped that the runtime no longer
owns, apart from the scratch stack, the return address, the pool's memory and the other workers'
cells; its thread's words (`ThreadWord`) are mapped, in such bytes, and in no `SCRATCH`; and no byte of the cell or of
the words is in a live block: a thread's block of thread-local storage is its own. -/
def WorkersFresh [Kraken.Labels] (S : Nat) (σ σ' : RtState) (p wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (m m' : MachineData) : Prop :=
  ∀ i, 0 < i → i < T → ScratchAt m'.dmem (scratchCell (tbs i) off) scratchEmpty ∧
    (∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q ∧
        ¬ PoolMem p wp T m'.dmem q ∧
        ∀ j, 0 < j → j < T → j ≠ i → ¬ InRange (scratchCell (tbs j) off) scratchCellBytes q) ∧
    (∀ q, ThreadWord tbs i q →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q ∧
        ¬ PoolMem p wp T m'.dmem q ∧
        ∀ j, 0 < j → j < T → ¬ InRange (scratchCell (tbs j) off) scratchCellBytes q) ∧
    ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q ∨ ThreadWord tbs i q →
      ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q

/-! ## The pool at a dispatch -/

section
variable [Kraken.Labels]

/-- Worker `i`'s `Once` word in the workers' array at `wp`. -/
def onceAddr (wp : BitVec 64) (i : Nat) : BitVec 64 := wp + BitVec.ofNat 64 (workerBytes * i + workerOnce)

/-- Worker `i`'s thread's parker word, in memory `d`: its thread handle (the word at worker `i`)
plus `threadParker`. -/
def parkerOf (d : DataMem) (wp : BitVec 64) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (wp + BitVec.ofNat 64 (workerBytes * i)) 8) + BitVec.ofNat 64 threadParker

/-- Worker `i`'s thread handle, in memory `d`: the word at worker `i` in the workers' array at `wp`, the address
of its thread's block (`threadBytes`). `parkerOf d wp i` is this plus `threadParker`. -/
def threadOf (d : DataMem) (wp : BitVec 64) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (wp + BitVec.ofNat 64 (workerBytes * i)) 8)

/-- **The pool's heap blocks are live**: the `Pool` at `p` (`poolBytes`), the workers' array of `T` workers at
`wp` and each started worker's thread block (`threadOf`, `threadBytes`: the `Once` word at `onceAddr` is `0`, its
handle set) are heap blocks the runtime handed out and has not taken back, a thread's block not the array's. With
`LiveDisjoint` they share no byte (`poolSep_of_ready`).

`parallel`'s pool (`crates/prover/parallel/src/lib.rs`, `fn pool`): `Box::leak(Box::new(Pool { .. }))`
(lib.rs:145), whose alignment of `128` takes `posix_memalign(&p, 128, 640)` (the pinned assembly's
`OnceLock<&Pool>::initialize` closure, `rustc_prover/shim/asm/prover-x86v3clmul.s` lines 238752 to 238754); its
`workers: (0..n).map(..).collect()` (lib.rs:151), a `Vec<Worker>` of exactly `n = num_threads()` workers,
`malloc(24 * n)` (lines 238690 to 238695). Each worker sets its handle once, to `std::thread::current()`
(lib.rs:181), a clone of the `Thread` its spawn made (`Thread::new`'s `malloc(48)`, `threadBytes`), so the block is
the thread's and not the array. None is ever freed: the pool is leaked and the workers never exit
(`worker_main` loops for good), so each `Arc`'s strong count stays positive. `POOL` (`poolLabel`), the static
that holds `p`, is the program's `.bss`, not one of these blocks.

The last clause covers a worker that has not started: its record (`RtState.thr`) is a live block already, because the
spawn, which the setup calls, allocates it before the thread runs; the handle that the worker sets later is this record. -/
def PoolLive (σ : RtState) (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  (p, poolBytes) ∈ σ.live ∧ (wp, workerBytes * T) ∈ σ.live ∧
    (∀ i < T, WordAt d (onceAddr wp i) 4 0 →
      (threadOf d wp i, threadBytes) ∈ σ.live ∧ (threadOf d wp i, threadBytes) ≠ (wp, workerBytes * T)) ∧
    ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ.live ∧ (σ.thr i, threadBytes) ≠ (wp, workerBytes * T) ∧
      (WordAt d (onceAddr wp i) 4 0 → threadOf d wp i = σ.thr i)

/-- **The read-only words of the loaded image that only the threads' code reads**, the byte `q` of them: the GOT slots of `threadSyms`, and the vtables of the
two closures that a worker's start calls. -/
def ThreadGot (q : BitVec 64) : Prop :=
  (∃ l ∈ threadSyms, InRange (gotAddr l) 8 q) ∨ InRange (addrOf startVtableLabel) 32 q ∨ InRange (addrOf handleVtableLabel) 40 q

/-- The `tls_index`es that a worker's start reads. -/
def threadTlsIndexes : List Label := [currentTlsIndexLabel, spawnHooksTlsIndexLabel, workerIdTlsIndexLabel]

/-- `ThreadGot`, and the `tls_index`es that a worker's start reads. They have a name of their own because contracts list `tls_index`es among their own regions, and the linker can make
ONE index for all local-dynamic accesses of the module. No code writes any of these bytes. So `WorkerMem`, which the read-only regions of a contract are off, does not hold them;
the contracts say of them that they are off what the call writes (`SharedApart`, `GrindPre`). -/
def ThreadRo (q : BitVec 64) : Prop := ThreadGot q ∨ ∃ l ∈ threadTlsIndexes, InRange (addrOf l) 16 q

/-- **These words' values**: each slot holds its function (the final link binds eagerly, as for `runtimeSyms`), each vtable the closure's code, and
the offset in each `tls_index` is `0` (a local-dynamic access). -/
def ThreadImage (d : DataMem) : Prop :=
  (∀ l ∈ threadSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) ∧
    WordAt d (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat ∧
    WordAt d (addrOf handleVtableLabel + 32#64) 8 (addrOf handleClosureLabel).toNat ∧
    ∀ l ∈ threadTlsIndexes, WordAt d (addrOf l + 8#64) 8 0

/-- **What a worker's thread writes at its start and while it waits, started or not**: its record (`RtState.thr`), its
thread-local words `startLocals`, and the statics `startStatics`. A worker can start at any time after the setup, so also
during another thread's claim. -/
def StartMem (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  (∃ i, 0 < i ∧ i < T ∧ (InRange (σ.thr i) threadBytes q ∨ ∃ l ∈ startLocals, InRange (tbs i + addrOf l.1) l.2 q)) ∨
    ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q

/-- **What a worker's start writes is off every worker's `WORKER_ID` word**: the words are different thread-local variables, the
threads' blocks are apart, and the records and the statics are no thread-local storage. And no started worker's word wraps around the
address space (the dispatcher's: `PoolReady`). It speaks of addresses only. -/
def StartApart [Kraken.Labels] (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) : Prop :=
  (∀ q, StartMem σ T tbs q → ∀ w < T, ¬ InRange (tbs w + addrOf workerIdDtpoffLabel) 8 q) ∧
    ∀ w, 0 < w → w < T → NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8

/-- **The threads' own memory at a dispatch** with two threads or more: what a worker's start writes and the GOT slots of the threads' code are data
memory, `StartApart`, and these slots', vtables' and indexes' words in place (`ThreadImage`). So a claim, which reads its `WORKER_ID` and allocates from unmapped memory, is off them. -/
def StartReady [Kraken.Labels] (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (d : DataMem) : Prop :=
  2 ≤ T → (∀ q, StartMem σ T tbs q ∨ ThreadRo q → (d.get? q).isSome) ∧ StartApart σ T tbs ∧ ThreadImage d

/-- **The memory that the pool's threads write**: with two threads or more, each started worker's whole thread block (`threadBytes` at its handle; worker `0` is the dispatcher, whose handle is never set);
each of the `T` workers' `WORKER_ID` word, in its block of thread-local storage at `tbs i`, and what a worker's start writes
(`StartMem`). The pool's threads use it at any time, also during another thread's claim. What their code only reads is `ThreadRo`. -/
def WorkerMem (σ : RtState) (wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64) (d : DataMem) (q : BitVec 64) : Prop :=
  (∃ i < T, (2 ≤ T ∧ 0 < i ∧ WordAt d (onceAddr wp i) 4 0 ∧ InRange (threadOf d wp i) threadBytes q) ∨
    InRange (tbs i + addrOf workerIdDtpoffLabel) 8 q) ∨ (2 ≤ T ∧ StartMem σ T tbs q)

/-- **What the pool's threads may write at any time**, also between a job's last claim and the end of the dispatch: what a worker's
start writes (`StartMem`; a worker that waits writes its record's parker word and counts too), and the `WORKER_ID` of each worker
but the dispatcher. -/
def LateMem (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  StartMem σ T tbs q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (tbs i + addrOf workerIdDtpoffLabel) 8 q

/-- **All bytes of the prover's memory that the pool's threads may write when no claim runs**: `LateMem`, and the entries of the
workers' array at `wp` but the dispatcher's (the handle, its `Once` word, the parked flag). -/
def LateFree (σ : RtState) (wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  LateMem σ T tbs q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q

/-- **The entries of the workers' array from `d` to `d'`**: a worker that had started keeps its handle and its `Once` word; a worker that
started since has the handle `thr i`, its record. (A worker in the middle of its start has another `Once` word, of which nothing is said.) -/
def Woken (T : Nat) (wp : BitVec 64) (thr : Nat → BitVec 64) (d d' : DataMem) : Prop :=
  ∀ i, 0 < i → i < T →
    (WordAt d (onceAddr wp i) 4 0 → WordAt d' (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∧
    (¬ WordAt d (onceAddr wp i) 4 0 → WordAt d' (onceAddr wp i) 4 0 → threadOf d' wp i = thr i)

/-- **What the pool's threads may do while no claim runs**, from the runtime at `σ` in `d` to `σ'` in `d'`: workers start, or go to sleep
and wake up. A block that such a thread frees may be unmapped (`free`), and other memory of the runtime's. They write only `LateFree` (which stays data memory, the array as `Woken` says), the runtime's memory and memory that was
unmapped. The runtime's memory holds what such a thread uses besides: its stack, its descriptor, and the blocks of its spawn that
it frees or keeps. So the live blocks stay the same, and the runtime gains only what was unmapped.
`d'` is the memory of a linearized view (LibraryView, `TCB-runtime.md`): a thread can be inside a call of the C library when the site's wait ends, and then the real bytes
of the runtime need not meet its invariant. View and real memory agree on every byte that the runtime does not own. Nothing says that the threads are quiet.
It holds when nothing happens (`Late.refl`), and one such change after another is one (`Late.trans`). -/
structure Late (rt : Runtime) (T : Nat) (wp : BitVec 64) (tbs : Nat → BitVec 64) (σ : RtState) (d : DataMem) (σ' : RtState)
    (d' : DataMem) : Prop where
  rt : RtAt rt σ' d'
  live : σ'.live = σ.live
  threads : SameThreads σ σ'
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone
  kept : KeptOff σ.own d d'
  same : SameOutside d d' fun q ↦ LateFree σ wp T tbs q ∨ σ.own q ∨ (d.get? q).isNone
  hole : ∀ q, InHole q → (d.get? q).isNone → (d'.get? q).isNone
  woken : Woken T wp σ.thr d d'

/-- **What the pool's threads may write is off what a dispatch reads**, with two threads or more: the `Pool` at `p`, the workers' array at
`wp`, `TOPOLOGY`, `POOL`, the dispatcher's `WORKER_ID` at `cell`, and `GLOBAL_PANIC_COUNT`. It speaks of addresses only. -/
def LateOff (σ : RtState) (p wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64) (cell : BitVec 64) : Prop :=
  2 ≤ T → ∀ q, LateMem σ T tbs q → ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q ∧ ¬ DispatchStatics cell q ∧
    ¬ InRange (addrOf globalPanicCountLabel) 8 q

/-- **The pool at a dispatch with `T ≥ 2` threads**: at an address divisible by 128 (`Box::new` of an `align(128)` struct,
`posix_memalign(128, 640)`), so its counts are aligned words; `Pool::entry` closed, so no worker joins between two dispatches; between two dispatches (`PoolAt`); the `Pool`
apart from the workers' array; the pool's memory apart from the statics (`DispatchStatics`) and
`GLOBAL_PANIC_COUNT`, from `it` and the cell, and neither the runtime's nor a GOT slot's; each
started worker's parker word does not wrap around and is apart from the `Pool` and the workers'
array. -/
structure PoolPre (p wp : BitVec 64) (T : Nat) (it cell : BitVec 64) (σ : RtState) (d : DataMem) :
    Prop where
  align : p.toNat % 128 = 0
  closed : ∃ v, entryClosed ≤ v ∧ WordAt d (p + BitVec.ofNat 64 poolEntry) 8 v
  pool : PoolAt p wp T d
  workers : Apart p poolBytes wp (workerBytes * T)
  statics : ∀ q, PoolMem p wp T d q →
    ¬ DispatchStatics cell q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q
  itApart : ¬ PoolMem p wp T d it
  cellApart : ∀ i < 8, ¬ PoolMem p wp T d (cell + BitVec.ofNat 64 i)
  own : ∀ q, PoolMem p wp T d q → ¬ σ.own q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ PoolMem p wp T d (gotAddr l + BitVec.ofNat 64 i)
  parker : ∀ i < T, WordAt d (onceAddr wp i) 4 0 → NoWrap (parkerOf d wp i) 4 ∧
    ∀ j < 4, ¬ InRange p poolBytes (parkerOf d wp i + BitVec.ofNat 64 j) ∧
      ¬ InRange wp (workerBytes * T) (parkerOf d wp i + BitVec.ofNat 64 j)

end

/-- **The bytes a dispatch reads**: the pool's memory (`PoolMem`), `TOPOLOGY`'s 20 bytes (`topoBytes`), the
12 of `POOL` (`poolStaticBytes`: its word and its `Once` state), the dispatcher's `WORKER_ID` at `cell`
(8 bytes) and `GLOBAL_PANIC_COUNT` (8 bytes): the pool's memory, the statics (`DispatchStatics`) and
`GLOBAL_PANIC_COUNT`. -/
def DispatchReads [Kraken.Labels] (p wp : BitVec 64) (T : Nat) (cell : BitVec 64) (d : DataMem)
    (q : BitVec 64) : Prop :=
  PoolMem p wp T d q ∨ InRange (addrOf topologyLabel) topoBytes q ∨
    InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨
    InRange (addrOf globalPanicCountLabel) 8 q

/-- **The bytes `PoolReady` reads**: the bytes a dispatch reads (`DispatchReads`) and the `SCRATCH` cells of the
`T` workers (worker `i`'s block of thread-local storage at `tbs i`, `SCRATCH` at its `@DTPOFF` `off`). -/
def PoolReads [Kraken.Labels] (p wp : BitVec 64) (T : Nat) (cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat)
    (d : DataMem) (q : BitVec 64) : Prop :=
  DispatchReads p wp T cell d q ∨ ∃ i < T, InRange (scratchCell (tbs i) off) scratchCellBytes q

end

end ProverAsm.Runtime
