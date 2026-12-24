module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverAsm.Statement.Runtime.Claims
public import Bridge.ProverAsm.Statement.Runtime.Tls

/-!
# The thread pool's contract

The prover runs its data-parallel loops on one fixed pool of threads (`crates/prover/parallel`).
Each call of `for_each_chunk`, inlined at its call site, publishes a type-erased job in the pool
(the closure's environment `data`, its vtable, and the task count `n`), opens the dispatch, and calls
`parallel::drain`, as every joined worker does: each claims ranges of `[0, n)` from the pool's
counter, by an atomic add, and calls the closure's `call` method (the trampoline) on each range.
The dispatcher then waits for the joined workers.

The contract is stated at `drain`, the one out-of-line function of a dispatch. It describes the
whole concurrent run as a sequential one (`DrainSpec`): the ranges are a tiling of the counter's
value to `n` (`Tiles`), each claimed by one of the `T` workers (`T` is the pool's thread count,
`TopologyAt`), and the memory after the dispatch is the trampoline's effect (`eff`) on the claims
run one after the other, in an order that keeps each worker's claims in index order (`Reorder`).
The trampoline's machine contract (`JobSpec`) gives `eff`, for the claims a dispatch makes
(`ClaimOf`: nonempty, inside the tasks, run by one of the `T` workers), from a memory in which the
job's invariant `Inv` holds (the environment that the trampoline reads and the buffers it writes,
which the dispatcher sets up before `drain`) and with a scratch stack and a return address apart
from the job's bytes `J` (those words and buffers, `scratchRet`). `Inv` holds when `drain` is
entered, and it reads no byte that a claim writes (`InvFrame`), so it holds at the start of every
claim; the dispatcher's stack below `drain` is apart from `J`, and a worker's stack is its own
mapping, apart from it too. A claim may also need what is particular to it (`Ready`, as a block not
yet done that the claim alone marks done): `Ready` holds for each claim when `drain` is entered,
and the other claims keep it, by their writes (`ReadyFrame`) or by each of their steps
(`ReadySteps`), so it holds at the claim's start. The contract requires the claims of different
workers to be free of data races, but for words in `A` that only atomic instructions access
(`RaceFree`), and to commute (`CommuteUpTo`) (`DrainSpecRaceFree`). A job whose claims synchronize
through atomic read-modify-writes of named words (one claim reads what another wrote,
ordered by the atomics) takes the second route (`DrainSpecLinearizable`): its claims, cut into steps
at those atomics, each step on memory and the claim's own local state (what the claim holds in
registers across a step, as a read-modify-write's result), are linearizable (`Linearizable`), and the
memory after the dispatch is the run of whole claims in some order (`DrainPostAnyOrder`).

A claim that allocates gets its blocks from the allocator, which all the workers call. The blocks
it hands out depend on the order of the calls, so two orders of such claims end in states that
differ in where the new blocks are, and in the pointers to them. So memory is stated up to `Same`,
a renaming of the blocks that the allocator hands out during the dispatch (`UpToBlocks`): the
trampoline's run is `eff` up to `Same`, concurrent claims commute up to `Same`, and the memory after
the dispatch is the claims' run up to `Same`. For claims that do not allocate, `Same` is equality.
A job whose claims allocate and keep blocks (`map_collect` of values that own heap blocks) takes
the third route (`DrainSpecAllocating`) instead: its effect `eff c bs` takes the blocks `bs` the
claim is handed as an argument and is exact given them, and the contract states the blocks each
claim was handed existentially, since they are the allocator's choice.

The proofs show (`ProverAsm.Runtime`) that such an order yields the run in index order up to `Same`,
and per kind of call site (`fill`, `map_collect`, `chunks_mut`, `for_each*`, the reductions,
`find_first`) that the result does not depend on the tiling, the workers or the order. A call site's
meaning of memory (its model) must not depend on where the allocator put the blocks: it is the same
on states that `Same` relates (`DrainPost.inOrder_model`).

Under Kraken's sequential semantics `drain` itself meets the contract: it claims every range on the
dispatcher, as worker `0`. The contract is a hypothesis so that the proofs read only the contract,
never `drain`'s code: what they prove then holds for every tiling, assignment of workers and order,
which is what the concurrent run produces (`formal/Proofs/lean_prover_asm/TCB-runtime.md`).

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
allocates and keeps); the callee-saved registers are kept, and the direction flag is clear. -/
def ClaimPost (S : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat) (c : Claim)
    (m m' : MachineData) : Prop :=
  (∃ d, Same d (eff c m.dmem) ∧ SameOutside d m'.dmem (RtFrame S σ σ' T lines lines' m)) ∧
    Saved m m' ∧ m'.df = false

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
that was not in `σ` comes from that memory too (as `Handed` gives a block). -/
def RtStep [Kraken.Labels] (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  RtAt rt σ' m'.dmem ∧ TlsScratch σ' T tbs off lines' m'.dmem ∧
    (∀ i < T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      RtMem σ T lines m.dmem p) ∧
    (∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (lines i)) → b ∈ σ'.live) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨
      ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
    ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ T lines m.dmem p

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

/-- The job's heap at a call from `m` whose stack has `S` bytes: `JobHeap`, and no byte of its
blocks is on the stack or the return address. -/
def HeapPre [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) :
    Prop :=
  JobHeap σ T tbs off lines H m.dmem ∧ ∀ b ∈ H m.dmem, ∀ p, InRange b.1 b.2 p → ¬ scratchRet m S p

/-- `RtStep` to some `σ'` and `lines'`. -/
def DrainRt [Kraken.Labels] (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m'

/-- **The trampoline's contract**, on every claim that a dispatch among `T` workers makes, from a
memory that meets `Inv` and the claim's `Ready` and a stack apart from `J`, with the effect `eff`
up to `Same`; from any runtime state `σ` and workers' scratches `lines` in place, with the job's
bytes, the job's heap `H` (`HeapPre`) and the stack off them (`OffRt`), it either reaches a stop
entry (a failed allocation's `handle_error`) or returns keeping them, to some `σ'` and `lines'`
(`RtStep`), with the job's heap in place there (`JobHeap`) and its effect outside `RtFrame` of
those. -/
def JobSpec [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (fun m ↦ ClaimPre S job cell Inv J Ready c m ∧ HeapPre S σ T tbs off lines H m ∧
      RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
      ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem)

/-- **A job whose claims keep the live blocks**: the trampoline's contract (`JobSpec`) with, on
every claim, the live heap blocks after it those before it (`σ'.live = σ.live`): the claim frees no
block, and every block it allocates it frees before it returns; and each block live after it that
was a scratch line before it is a scratch line after it (`NewLiveIn` with no `extra`): the claim
hands no scratch line to the job. -/
def KeepsLiveJob [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (fun m ↦ ClaimPre S job cell Inv J Ready c m ∧ HeapPre S σ T tbs off lines H m ∧
      RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
      ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      σ'.live = σ.live ∧ NewLiveIn σ σ' T lines lines' [])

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

/-- No data race between concurrent claims: a byte that one writes and the other reads or writes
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

/-- The label of `IN_TASK`'s offset in its module's block of thread-local storage in the pinned prover:
the shim's `…IN_TASK…@DTPOFF` operand, which the code adds to `__tls_get_addr`'s result. -/
def inTaskDtpoffLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The label of the `tls_index` (a module id and an offset, 8 bytes each) of the local-dynamic access to the
thread-local `parallel::WORKER_ID` in the pinned prover: the shim's `…WORKER_ID…@TLSLD` operand, RDI at each
`callq __tls_get_addr@PLT` that reaches `WORKER_ID` (`worker_main`'s, which sets it, and each `drain_into_slots`
trampoline's, `mle_eval_par`'s among them, which reads it). -/
def workerIdTlsIndexLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The label of `WORKER_ID`'s offset in its module's block of thread-local storage in the pinned prover:
the shim's `…WORKER_ID…@DTPOFF` operand, which the code adds to `__tls_get_addr`'s result. -/
def workerIdDtpoffLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- A label's address. -/
def addrOf [Kraken.Labels] (l : Label) : BitVec 64 := (Kraken.label! l).toBitVec

/-- `TOPOLOGY` is initialized (its `Once` word, at offset 16, is `0`, complete), and its
performance and efficiency workers (offsets 0 and 8) are `T ≥ 1` workers in all: `num_threads()`
is `T`. -/
def TopologyAt [Kraken.Labels] (T : Nat) (d : DataMem) : Prop :=
  ∃ perf eff, WordAt d (addrOf topologyLabel) 8 perf ∧
    WordAt d (addrOf topologyLabel + 8#64) 8 eff ∧ WordAt d (addrOf topologyLabel + 16#64) 4 0 ∧
    T = perf + eff ∧ 1 ≤ T

/-- The offset of `Pool::counter`, the next task to claim. -/
def poolCounter : Nat := 128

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
change to `Free` that keeps mapped memory mapped, and what a claim writes outside `Free` does not
depend on `Free`. -/
structure FreeFrame (eff : Claim → DataMem → DataMem) (Inv : DataMem → Prop)
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) : Prop where
  inv : ∀ d d', Inv d → Kept d d' → SameOutside d d' Free → Inv d'
  ready : ∀ c d d', Ready c d → Kept d d' → SameOutside d d' Free → Ready c d'
  eff : ∀ c d d', SameOutside d d' Free → ∀ p, ¬ Free p → (eff c d).get? p = (eff c d').get? p

/-- `drain`'s postcondition: for some tiling of `c` to the job's task count among `T` workers and
some order of its claims that keeps each worker's claims in index order, memory is the claims'
effects in that order up to `Same`, but for the scratch stack, the pool's counter, `Free` and the
memory the runtime may change (`RtMem` of `σ` and `lines`) outside the blocks handed out during the
dispatch and still live (`NewLive`, whose contents are the claims'); the runtime goes from `σ` and
`lines` to the `σ'` and `lines'` of that frame (`RtStep`), with the job's heap `H` in place there
(`JobHeap`); if `Keep` holds (the job's claims keep the live blocks, `KeepsLiveJob`), each block
live in `σ'` that was not live in `σ` or was a scratch line in `lines` is a worker's scratch line in
`lines'` (`NewLiveIn`); the callee-saved registers are kept and the direction flag is clear. -/
def DrainPost [Kraken.Labels] (S T : Nat) (job : Job) (c : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (Free : BitVec 64 → Prop) (rt : Runtime) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (Keep : Prop) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  (∃ cs π d σ' lines', Tiles T c job.tasks cs ∧ Reorder cs π ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
    (Keep → NewLiveIn σ σ' T lines lines' [])) ∧
    Saved m m' ∧ m'.df = false

/-- **The pool's dispatch contract for race-free jobs**: for every job whose trampoline meets its
contract from the job's invariant, the claim's readiness and a stack apart from the job's bytes,
with a heap that reads only the job's bytes and its own blocks (`HeapReads`), with an effect up to a
renaming of the blocks it allocates, confined to footprints that the invariant does not read and
that keep each other claim's readiness, with an invariant and a readiness that the renaming keeps,
free of data races between concurrent claims but for atomic words, whose concurrent claims commute
up to that renaming, and whose thread-local memory `Free` neither the invariant, the readiness nor
the claims' other writes depend on, `drain`, entered with memory meeting the invariant and every
claim's readiness, the job's heap `H` in place and off its stack (`HeapPre`), the runtime's state
(`RtAt`), the workers' scratches in place, the job's bytes and its stack off them (`OffRt`), and its
own stack and return address apart from the job's bytes, meets `DrainPre` and either returns with
`DrainPost` or reaches a stop entry (`SpecOrStop`); for a job whose claims keep the live blocks
(`KeepsLiveJob`), `drain` hands out no block of its own and moves no scratch line, so each block
live after it that was not live before or was a scratch line is a worker's scratch line. `off` is
the `@DTPOFF` of the NTT's `SCRATCH`. -/
def DrainSpecRaceFree [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
    (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)),
    UpToBlocks eff Same B P → JobSpec rt S T tbs off job cell Inv J Ready eff Same H →
      HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadyFrame Ready W → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free → RaceFree W R A → AtomicWords A →
      CommuteUpTo Same eff →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
          HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
        (DrainPost S T job c eff Same Free rt σ tbs off lines H
          (KeepsLiveJob rt S T tbs off job cell Inv J Ready eff Same H))

/-- `drain`'s postcondition for a linearizable job: for some tiling of `c` to the job's task count
among `T` workers and some order of its claims, memory is the claims' effects in that order up to
`Same`, but for the scratch stack, the pool's counter, `Free` and `RtMem` outside `NewLive`; the
runtime goes to that frame's `σ'` and `lines'` (`RtStep`), with the job's heap in place there
(`JobHeap`); the callee-saved registers are kept and the direction flag is clear. -/
def DrainPostAnyOrder [Kraken.Labels] (S T : Nat) (job : Job) (c : Nat)
    (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop) (Free : BitVec 64 → Prop)
    (rt : Runtime) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m m' : MachineData) :
    Prop :=
  let p := reg m .rdi
  (∃ cs π d σ' lines', Tiles T c job.tasks cs ∧ π.Perm cs ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem) ∧
    Saved m m' ∧ m'.df = false

/-- **The pool's dispatch contract for linearizable jobs**: for every job whose trampoline meets its
contract from the job's invariant, the claim's readiness and a stack apart from the job's bytes,
with a heap that reads only the job's bytes and its own blocks (`HeapReads`), with an effect up to a
renaming of the blocks it allocates, confined to footprints that the invariant does not read, whose
steps keep each other claim's readiness and the invariant in the states a run invariant from `Pre`
covers, with an invariant and a readiness that the renaming keeps,
whose claims interleave only at their atomic accesses to the aligned 8-byte words `L`, and whose
interleavings from the states `Pre` are linearizable (`Linearizable`: each is, up to the renaming,
the run of whole claims in some order), whose thread-local memory `Free` neither the invariant, the
readiness nor the claims' other writes depend on, `drain`, entered with memory in `Pre`, meeting the
invariant and every claim's readiness, the job's heap in place and off its stack, the runtime's
state, the workers' scratches in place, the job's bytes and its stack off them, and its own stack
and return address apart from the job's bytes, meets `DrainPre` and either returns with
`DrainPostAnyOrder` or reaches a stop entry.

An atomic access is a `lock`-prefixed read-modify-write (`lock xadd` for `fetch_add`, one
`lock cmpxchg` of the compare-and-swap loop of `fetch_min`) or an aligned 8-byte load, and each
step of `steps` ends at one. The Rust memory ordering does not matter (`Relaxed` is enough, as
`find_first`'s loads and `fetch_min` use): x86-64 orders the `lock`-prefixed read-modify-writes
totally, each a full barrier, and an aligned 8-byte load reads one write whole, so the machine's
run is an interleaving of the steps. What the route requires beyond `Linearizable` is that every
non-atomic access of a claim to a byte that another claim also accesses, one of the two writing,
is ordered with it through those atomics (`formal/Proofs/lean_prover_asm/TCB-runtime.md`); a job
whose claims share no byte but the words `L` meets it outright. -/
def DrainSpecLinearizable [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (L : List (BitVec 64))
    (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (Free : BitVec 64 → Prop) (σ : RtState) (tbs : Nat → BitVec 64)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)),
    UpToBlocks eff Same B P → JobSpec rt S T tbs off job cell Inv J Ready eff Same H →
      HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadySteps Pre Inv l0 Ready steps job.tasks → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free →
      (∀ w ∈ L, w.toNat % 8 = 0) → Linearizable Pre Same steps l0 eff T →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Pre m.dmem ∧ Inv m.dmem ∧
          AllReady T job c Ready m.dmem ∧ HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
        (DrainPostAnyOrder S T job c eff Same Free rt σ tbs off lines H)

/-- The block `b` is handed out from `σ` to `σ'` and kept: live in `σ'`, not live in `σ` or a
worker's scratch line there (`lines`), and no worker's scratch line in `lines'`. -/
def NewBlock (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat)
    (b : BitVec 64 × Nat) : Prop :=
  b ∈ σ'.live ∧ (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) ∧ ∀ i < T, b ≠ lineBlock (lines' i)

/-- **The trampoline's contract for a job whose claims allocate and keep blocks**: `JobSpec`'s
precondition; on return, for some blocks `bs` (the blocks the claim was handed and keeps, in the
order its allocator calls returned them: the allocator's choice, so the contract states them
existentially), memory is exactly the claim's effect `eff c bs` outside `RtFrame`, the blocks are in
place (`JobHeap`), pairwise apart, and each handed out by the claim (`NewBlock`: live after it, and
not live or an old scratch line at its start), so `bs` is pinned down by the run, not chosen
freely. The effect is exact given the blocks: what it writes into them and the pointers to them it
stores are `eff c bs`'s. -/
def AllocJobSpec [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop)
    (eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem)
    (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (fun m ↦ ClaimPre S job cell Inv J Ready c m ∧ HeapPre S σ T tbs off lines H m ∧
      RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
      ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
    (fun m m' ↦ ∃ σ' lines' bs, ClaimPost S (fun c ↦ eff c bs) Eq σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      JobHeap σ' T tbs off lines' (fun _ ↦ bs) m'.dmem ∧
      bs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧ ∀ b ∈ bs, NewBlock σ σ' T lines lines' b)

/-- The claims' footprints, given the blocks each is handed: a claim `c` handed `bs` writes only
`W c` and `bs`'s bytes, and what it writes there depends only on `R c` and `W c`. Neither `W c` nor
`R c` holds a byte of the thread-local word at `cell`. -/
def ConfinedG (eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem)
    (W R : Claim → BitVec 64 → Prop) (cell : BitVec 64) : Prop :=
  (∀ c bs d, SameOutside d (eff c bs d) (fun p ↦ W c p ∨ ∃ b ∈ bs, InRange b.1 b.2 p)) ∧
    (∀ c bs d d', (∀ p, R c p ∨ W c p → d.get? p = d'.get? p) →
      ∀ p, (W c p ∨ ∃ b ∈ bs, InRange b.1 b.2 p) → (eff c bs d).get? p = (eff c bs d').get? p) ∧
    ∀ c i, i < 8 → ¬ W c (cell + BitVec.ofNat 64 i) ∧ ¬ R c (cell + BitVec.ofNat 64 i)

/-- The job's invariant reads no byte that a claim writes: it survives a change of memory confined
to the footprints `W` and to bytes `bl` off the job's bytes `J` (the blocks the claims are handed,
which the allocator takes from memory that holds none of the job's bytes), that keeps mapped memory
mapped. -/
def InvFrameG (Inv : DataMem → Prop) (W : Claim → BitVec 64 → Prop) (J : BitVec 64 → Prop) : Prop :=
  ∀ d d' (bl : BitVec 64 → Prop), (∀ p, bl p → ¬ J p) → Inv d → Kept d d' →
    SameOutside d d' (fun p ↦ (∃ c, W c p) ∨ bl p) → Inv d'

/-- A claim's readiness survives the other claims' writes: a change of memory confined to the
footprints `W` of claims on ranges disjoint from it and to bytes off the job's bytes `J`, that
keeps mapped memory mapped, keeps it. -/
def ReadyFrameG (Ready : Claim → DataMem → Prop) (W : Claim → BitVec 64 → Prop)
    (J : BitVec 64 → Prop) : Prop :=
  ∀ c d d' (bl : BitVec 64 → Prop), (∀ p, bl p → ¬ J p) → Ready c d → Kept d d' →
    SameOutside d d' (fun p ↦ (∃ c', RangesApart c c' ∧ W c' p) ∨ bl p) → Ready c d'

/-- Concurrent claims commute, each with the blocks it is handed, when those are pairwise apart and
off the job's bytes `J`. -/
def CommuteG (eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem) (J : BitVec 64 → Prop) :
    Prop :=
  ∀ c c', Concurrent c c' → ∀ bs bs', (bs ++ bs').Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) →
    (∀ b ∈ bs ++ bs', ∀ p, InRange b.1 b.2 p → ¬ J p) →
      ∀ d, eff c' bs' (eff c bs d) = eff c bs (eff c' bs' d)

/-- **The pool's dispatch contract for race-free jobs whose claims allocate and keep blocks**
(`map_collect` of a value that owns heap blocks, `step_sums`' `BitFold`s). The allocator chooses
each claim's blocks, and which blocks a claim gets depends on the order of the workers' calls, so
the effect `eff c bs` takes them as an argument, and the run is stated with the blocks each claim
was actually handed (`gs`), existentially: for some tiling, some order that keeps each worker's
claims in index order and some blocks `gs c` for each claim (claim `c`'s blocks in the order its
allocator calls returned them), memory is exactly the claims' effects with their blocks, run in
that order, outside `DrainPost`'s frame; the blocks are in place after the dispatch, pairwise apart,
each handed out during it (`NewBlock`: live after the dispatch, and not live or an old scratch line
at its start), so the blocks are fresh and the `∃` is not vacuous. The hypotheses are
`DrainSpecRaceFree`'s with the blocks: the trampoline's contract `AllocJobSpec`, the footprints
`ConfinedG`, the invariant and the readiness framed by them and by the blocks (`InvFrameG`,
`ReadyFrameG`), `RaceFree` on the footprints `W` alone (two concurrent claims' blocks are apart
because the allocator hands out distinct blocks, and new, so off the job's bytes), and concurrent
claims that commute with blocks apart (`CommuteG`). -/
def DrainSpecAllocating [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem)
    (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
    (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)),
    AllocJobSpec rt S T tbs off job cell Inv J Ready eff H → HeapReads J H →
      ConfinedG eff W R cell → InvFrameG Inv W J → ReadyFrameG Ready W J →
      (∀ bs, FreeFrame (fun c ↦ eff c bs) Inv Ready Free) → RaceFree W R A → AtomicWords A →
      CommuteG eff J →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
          HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
        (fun m m' ↦ let p := reg m .rdi
          (∃ cs π, ∃ gs : Claim → List (BitVec 64 × Nat), ∃ σ' lines', Tiles T c job.tasks cs ∧
            Reorder cs π ∧
            SameOutside (runClaims (fun c ↦ eff c (gs c)) π m.dmem) m'.dmem
              (fun q ↦ scratch m (S + drainFrame) q ∨
                InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
                (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
            RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
            JobHeap σ' T tbs off lines' (fun _ ↦ π.flatMap gs) m'.dmem ∧
            (π.flatMap gs).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
            ∀ b ∈ π.flatMap gs, NewBlock σ σ' T lines lines' b) ∧
          Saved m m' ∧ m'.df = false)

/-- **The pool's dispatch contract**: the admissible kinds of job, race-free jobs whose concurrent
claims commute (`DrainSpecRaceFree`), linearizable jobs (`DrainSpecLinearizable`) and race-free jobs
whose claims allocate and keep blocks (`DrainSpecAllocating`). -/
def DrainSpec [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  DrainSpecRaceFree rt S cell off ∧ DrainSpecLinearizable rt S cell off ∧
    DrainSpecAllocating rt S cell off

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
parker word of each started worker's thread, which the dispatcher's wake writes. -/
def PoolMem (p wp : BitVec 64) (T : Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨
    ∃ i < T, WordAt d (wp + BitVec.ofNat 64 (workerBytes * i + workerOnce)) 4 0 ∧
      InRange (BitVec.ofNat 64 (wordOf d (wp + BitVec.ofNat 64 (workerBytes * i)) 8) +
        BitVec.ofNat 64 threadParker) 4 q

/-- The statics a dispatch reads and keeps, besides `GLOBAL_PANIC_COUNT`: `TOPOLOGY`'s 24 bytes, `POOL`'s 16
and the dispatching thread's `WORKER_ID` at `cell`. -/
def DispatchStatics [Kraken.Labels] (cell q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) 24 q ∨ InRange (addrOf poolLabel) 16 q ∨ InRange cell 8 q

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

/-- **`TOPOLOGY`'s setup**: called with `TOPOLOGY` data memory that does not wrap around, off the
scratch stack and the return address and apart from the runtime's GOT slots, it reads the C
library, the files and the environment (all in the runtime's memory) and writes the 24 bytes of
`TOPOLOGY`, a static it does not take (`NoGift`); then `num_threads()` is some `T ≥ 1`. These
facts about `TOPOLOGY` are hypotheses: it is the program's `.bss`, not the runtime's memory, so the
runtime's invariant cannot state them. -/
def TopologyInitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! topologyInitLabel)
    (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (addrOf topologyLabel) 24 ∧
      NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p) ∧
      GotApart (addrOf topologyLabel) 24)
    (fun m m' ↦ ∃ σ' T, RtPost rt S σ σ' (InRange (addrOf topologyLabel) 24) m m' ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ TopologyAt T m'.dmem)

/-- `POOL` is not initialized: its `Once` word, at offset 8, is data memory and not `0`
(`COMPLETE`), which the dispatch's fast path tests before it calls the setup. -/
def PoolUninit [Kraken.Labels] (d : DataMem) : Prop :=
  ∃ s, WordAt d (addrOf poolLabel + 8#64) 4 s ∧ s ≠ 0

/-- **The workers' fresh scratches**: worker `i` of `1` to `T - 1` has its block of thread-local
storage at `tbs i`, whose `SCRATCH` (at `@DTPOFF` `off`) holds the scratch a thread starts with
(`scratchEmpty`), in bytes taken from the runtime's memory or unmapped that the runtime no longer
owns, apart from the scratch stack, the return address, the pool's memory and the other workers'
cells. -/
def WorkersFresh (S : Nat) (σ σ' : RtState) (p wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (m m' : MachineData) : Prop :=
  ∀ i, 0 < i → i < T → ScratchAt m'.dmem (scratchCell (tbs i) off) scratchEmpty ∧
    ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q ∧
        ¬ PoolMem p wp T m'.dmem q ∧
        ∀ j, 0 < j → j < T → j ≠ i → ¬ InRange (scratchCell (tbs j) off) scratchCellBytes q

/-! ## The pool at a dispatch -/

/-- `TOPOLOGY`'s bytes a dispatch reads: the two counts and the `Once` word. -/
def topoBytes : Nat := 20

/-- `POOL`'s bytes a dispatch reads: the pool's address and the `Once` word. -/
def poolStaticBytes : Nat := 12

/-- **The bytes a dispatch reads**: the pool's memory (`PoolMem`), `TOPOLOGY`'s 20 bytes (`topoBytes`), the
12 of `POOL` (`poolStaticBytes`: its word and its `Once` state), the dispatcher's `WORKER_ID` at `cell`
(8 bytes) and `GLOBAL_PANIC_COUNT` (8 bytes). The statics' padding (`DispatchStatics` takes `TOPOLOGY`'s
and `POOL`'s whole 24 and 16 bytes) is not among them. -/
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
that holds `p`, is the program's `.bss`, not one of these blocks. -/
def PoolLive (σ : RtState) (p wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  (p, poolBytes) ∈ σ.live ∧ (wp, workerBytes * T) ∈ σ.live ∧
    ∀ i < T, WordAt d (onceAddr wp i) 4 0 →
      (threadOf d wp i, threadBytes) ∈ σ.live ∧ (threadOf d wp i, threadBytes) ≠ (wp, workerBytes * T)

/-- **The pool at a dispatch with `T ≥ 2` threads**: between two dispatches (`PoolAt`); the `Pool`
apart from the workers' array; the pool's memory apart from the statics (`DispatchStatics`) and
`GLOBAL_PANIC_COUNT`, from `it` and the cell, and neither the runtime's nor a GOT slot's; each
started worker's parker word does not wrap around and is apart from the `Pool` and the workers'
array. -/
structure PoolPre (p wp : BitVec 64) (T : Nat) (it cell : BitVec 64) (σ : RtState) (d : DataMem) :
    Prop where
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

/-- **The pool's setup**: called while `POOL` is data memory and not initialized, with
`num_threads()` `T`, it creates the pool and its `T - 1` worker threads, in memory taken from the
runtime's or unmapped, which the runtime no longer owns, which is apart from the scratch stack
and the return address, and writes the 16 bytes of `POOL`, a static it does not take (`NoGift`);
then the pool is at some `p`, between two dispatches, its blocks live heap blocks the runtime handed
out (`PoolLive`: the `Pool`, the workers' array and each started worker's thread block), and each
worker's thread has its block of thread-local storage with its `SCRATCH` (at `@DTPOFF` `off`) as
`.tdata` holds it (`WorkersFresh`:
the C library copies `.tdata` into a thread's block when it creates the thread).

Or it stops (`SpecOrStop`): the pool's allocations can fail (`Vec::with_capacity` of `T` workers
goes to `handle_alloc_error`), and since `TOPOLOGY` and `POOL` are the program's, not the runtime's
memory, nothing bounds `T` or keeps `POOL` from being reset. For the same reason the facts about
`POOL` are hypotheses: data memory that does not wrap around, off the scratch stack and the return
address, apart from the GOT slots. -/
def PoolInitSpec [Host] (rt : Runtime) (S off : Nat) : Prop :=
  ∀ σ T, SpecOrStop (Kraken.label! poolInitLabel)
    (fun m ↦ RtPre rt S σ m ∧ TopologyAt T m.dmem ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧
      Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
      (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p) ∧
      GotApart (addrOf poolLabel) 16)
    (fun m m' ↦ ∃ σ' p wp tbs, RtPost rt S σ σ' (InRange (addrOf poolLabel) 16) m m' ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ PoolAt p wp T m'.dmem ∧
      (∀ q, PoolMem p wp T m'.dmem q →
        (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
      PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T tbs off m m')

end

end ProverAsm.Runtime
