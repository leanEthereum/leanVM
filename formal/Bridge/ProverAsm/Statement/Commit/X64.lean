module

public import Bridge.ProverAsm.Statement.Commit.Spec
public import Bridge.ProverAsm.Statement.Transcript.X64
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverAsm.Statement.Tables
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Spec.Prover.Prove

/-!
# The machine-code contracts of the NTT and the commitment, x86-64 `x86v3clmul`

Statement-only module: the contract of each entry symbol of `pcs::ntt` (C4) and of the commitment's two inlined
steps (C5) in the pinned tier (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`), with its System V
arguments, the layout of what they point to (`Commit/Layout.lean`), its footprint, the runtime's contracts it
calls (`ProverAsm.Runtime.Contracts`), and the state it returns as the specification's function
(`Commit/Spec.lean`). A run may end at a panic or abort entry (`SpecOrStop`).

- `AdditiveNttF64::twiddle(&self, layer, block) -> F64` (RDI, RSI, RDX; RAX): `twiddleOf`. No callee.
- `AdditiveNttF64::standard(dim) -> Self` (RDI the result's 48 bytes, RSI): the table of `standard(dim)` in two
  new heap blocks (`NttAt`).
- `AdditiveNttF64::run_layers(&self, buf, src, log_d, num_ntts, first_layer, outer_log, sub_idx, live)` (RDI;
  RSI, RDX; RCX, R8; R9; then the stack): the layers from `first_layer` on of one sub-block (`runLayersAt`), on
  the rows `live` holds or on all, with the twiddles of the table's own dimension (`log_d` at most it sets only the
  geometry: a gathered pass's group is `2^(layer + g)` rows of a table of `standard(D)`). Calls `memcpy`.
- `AdditiveNttF64::transform(&self, win, start, src, on_rows, defer_deep) -> (Plan, bool)` (RDI the result;
  RSI, RDX, RCX, R8, R9 and the first stack word; `defer_deep` is constant-folded to `true`), for a lane-major
  message (`Source::Lanes`) and a sink: the plan, the window's codeword rows (`codewordAt`) or, deferred, their
  state before the deep layers (`beforeDeepAt`), and the sink called once on each block of finished rows, in
  some order. Dispatches on the thread pool (`DrainSpec`); the sink's calls are admissible for it
  (`SinkAdmissible`: race-free, or linearizable with claim-local state).
- `AdditiveNttF64::rows(&self, codeword, msg, positions) -> Vec<F64>` (RDI the result; RSI, RDX, RCX, R8, R9,
  then the stack): the codeword's rows at the positions, in a new heap block, from what the encode kept
  (`CodewordAt`). Dispatches on the thread pool.
- `whir::commit_keeping` (inlined into `cpu::prove_execution` and `whir::recursive_prover_with_prepared_basis`):
  a fragment, from `start` to `stop`, whose arguments and result are where `CommitLoc` says. It leaves the root
  of `buildTreeM`'s tree of `stackWordFast` (`Spec/Prover/Ntt.lean`), the NTT's table, the codeword and the
  tree cut at its cut: the commitment of the honest script's `commitS (stackWordFast ..)`.
- `pcs::ood::ood_sample` (inlined into `cpu::prove_execution`): a fragment that leaves the sponge having drawn
  `log_n` challenges and absorbed the stack's multilinear at them, that value appended to the proof, and the
  claim: `oodFast` (`Spec/Prover/Prove.lean`).

`AdditiveNttF64::{forward_transform, inverse_transform}` have no symbol in the pinned tier: the prover never
calls them (`lean_da` does), so they have no contract. The Merkle builder's contracts (`MerkleBuilder::{new,
absorb, complete, finish}`) state the builder's state, which the Rust-shaped model holds
(`ProverAsm.Model.Merkle.Builder`): they are the package's (`ProverAsm.Contract.Commit.Merkle`), and
`commit_keeping`'s contract here is what they compose to.

The placement of the pinned functions on the host (`placed`) and the stack each entry uses are parameters, as
in `ProverAsm.Statement.ProveCorrect`'s draft, until the entry points are ingested and a proof bounds the stack.

The calls that dispatch also write the workers' scratches (`ntt::scratch::SCRATCH`, lane B's `TlsScratch`, part
of `PoolReady`): every worker's `SCRATCH` at `tbs i + Frames.scratchOff`, the dispatcher's block of thread-local
storage `tbs 0` the contracts' `tb` (`Scratches`). A dispatch may rewrite them (lane B's `ScratchFree`, among
`DispatchMem`) and leaves them holding some lines (`DispatchRt`'s `PoolReady`). A thread's first use of its
`SCRATCH` (state byte `1`) registers the thread's destructor through std's
`thread_local::destructors::linux_like::register`, which tail-calls `__cxa_thread_atexit_impl` and meets the
runtime's `CxaThreadAtexitSpec` (`Register.register_spec`, `ProverX64V3Clmul/Code/Runtime/Register.lean`, lane B's
`d03f8d2d55`).

**Open trust gap.** The parameters of `Theorems` (`placed`, `Frames`, `commitAt`, `oodAt`, `commitLoc`,
`oodLoc`) are free: `commitLoc.logN := fun _ ↦ 0` or `Frames.standard := 2^64` makes a field vacuous (its
precondition false, or its stack unmapped). They stay free until the end theorem fixes them from the ingested
code; until then the fields mean something only at the values the end theorem supplies.

**At the H2 rebase.** `Commit/Layout.lean`'s `VecAt`, `UsizeAt`, `KsAt`, `VecKAt` and `off` duplicate lane B's
`Statement/Layout.lean` (`VecAt R size align elem`, `NatAt`, `WordAt`, `at'`, `VecKAt`) and clash with them
under `open`: switch to lane B's then.

The layouts' evidence, from the pinned assembly and from `offset_of!` built with the pinned toolchain (`1.99.1`):

- `AdditiveNttF64`: `twiddle` reads the tables' buffer at `32` and their count at `40`, the evaluations' buffer at
  `8` and length at `16`.
- `Window`: `transform` reads the length at `8` and `num_ntts` at `16` of the window at RDX.
- `Source::Lanes`: `transform` compares the tag at `0` of the source at R8 with `3` and reads the message's length
  at `16` and `n_lanes` at `24`.
- `Plan`: `offset_of!` gives `log_d`, `num_ntts`, `start`, `deep_start`, `max_g` at `0`, `8`, `16`, `24`, `32`, 40
  bytes in all; `(Plan, bool)` is 48 bytes, the `bool` at `40`. `rows` reads the plan of the codeword at RDX from
  `8` (`log_d` compared with the table's dimension, `num_ntts` at `16`, `deep_start` at `32`), its tag at `0`
  (`0`, `1`, `2`) and its buffer at `48`; `Codeword` is 72 bytes.
- `run_layers`: the stack words `num_ntts`, `first_layer`, `outer_log`, `sub_idx`, then `live`, read at entry RSP
  plus `8`, `16`, `24`, `32`, `40`.
-/

namespace ProverAsm.Statement.Commit.X64

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit

@[expose] public section

/-! ## Labels -/

/-- `AdditiveNttF64::twiddle`. -/
def twiddleLabel : Label :=
  "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8twiddlesNtB2_14AdditiveNttF647twiddle"

/-- `AdditiveNttF64::standard`. -/
def standardLabel : Label :=
  "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8twiddlesNtB2_14AdditiveNttF648standard"

/-- `AdditiveNttF64::run_layers`. -/
def runLayersLabel : Label :=
  "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB4_8twiddles14AdditiveNttF6410run_layers"

/-- `AdditiveNttF64::transform`. -/
def transformLabel : Label :=
  "_RNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB6_8twiddles14AdditiveNttF649transform"

/-- `AdditiveNttF64::rows`. -/
def rowsLabel : Label :=
  "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openingsNtNtB4_8twiddles14AdditiveNttF644rows"

/-! ## What the contracts share -/

/-- The `n` bytes from `a` do not wrap around and are apart from the `S` bytes below RSP and the return
address. -/
def OffStack (m : MachineData) (S : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8)

/-- The regions `rs` are pairwise apart, each off the stack, none of the runtime's and apart from its GOT slots
(`GotApart`). -/
def Regions [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  (∀ r ∈ rs, OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2) ∧
    rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- The regions `rs` off the stack, those of no byte aside: a region of `0` bytes (an empty slice or line, whose
address is any) holds no byte the stack could share, while `OffStack` would constrain its address. -/
def RegionsOffStack (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, 0 < r.2 → OffStack m S r.1 r.2

/-- **`Regions` of the regions of `rs` that hold a byte**: a region of `0` bytes (an empty slice, whose address is
any) is dropped, as `RegionsOffStack` drops it. -/
def RegionsNonempty [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) :
    Prop :=
  Regions σ m S (rs.filter (0 < ·.2))

/-- The address `p` is in one of the regions `rs`. -/
def InRegions (rs : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop := ∃ r ∈ rs, InRange r.1 r.2 p

/-- No byte of the regions `rs` is one of the regions `rs'`. -/
def RegionsApart (rs rs' : List (BitVec 64 × Nat)) : Prop := ∀ p, InRegions rs p → ¬ InRegions rs' p

/-- The regions of the table of `standard(dim)` at `p`, its buffers at `ev` and `tb`. -/
def nttRegions (p ev tb : BitVec 64) (dim : Nat) : List (BitVec 64 × Nat) :=
  [(p, nttBytes), (ev, 8 * (nttEvals dim).length), (tb, tableBytes * dim)]

/-- The 8-byte stack word `k` words above the return address at entry RSP: the `k`th argument passed on the
stack. -/
def stackArg (m : MachineData) (k : Nat) : Nat := wordOf m.dmem (off (rspOf m) (8 * k)) 8

/-- The `n` bytes from `p` were handed out during the call and are live after it: fresh memory the result
owns. -/
def Fresh (S : Nat) (σ σ' : RtState) (m m' : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  Handed S σ σ' (fun _ ↦ False) m m' p n ∧ (p, n) ∈ σ'.live ∧ (p, n) ∉ σ.live

/-- **A block handed out after a dispatch**: the `n` bytes from `p` were handed out during code that dispatches
and are live after it. A dispatch may give the runtime the workers' old scratch lines (`DispatchRt`), so each byte
was the memory the runtime could change at the start `m` (`RtMem`: its memory, unmapped memory or an old line of
`lines`); the block was not live then, or was an old line handed out again (as `NewLive`). -/
def FreshD (S : Nat) (σ σ' : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData)
    (p : BitVec 64) (n : Nat) : Prop :=
  Handed S σ σ' (RtMem σ T lines m.dmem) m m' p n ∧ (p, n) ∈ σ'.live ∧
    ((p, n) ∉ σ.live ∨ ∃ i < T, (p, n) = lineBlock (lines i))

/-- The live block `old` became `new` during code that dispatches: unchanged, or grown by `realloc`, which may
reuse `old`'s bytes (`ReallocSpec`): `new` is live and handed out from `old` or the memory the runtime could change
at the start, the workers' old scratch lines (`lines`) included (`TranscriptTier.MovedD`). -/
def Regrown (S : Nat) (σ σ' : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (m m' : MachineData)
    (old new : BitVec 64 × Nat) : Prop :=
  TranscriptTier.MovedD S σ σ' T lines m m' [old] [new] ∧ (new ≠ old → new ∈ σ'.live)

/-! ### The workers' scratches -/

/-- The workers' scratches: worker `i`'s block of thread-local storage at `tbs i` (the dispatcher's, worker `0`,
the contracts' `tb`), `SCRATCH` at its `@DTPOFF` `off`, holding the lines `lines i`. -/
structure Scratches where
  tbs : Nat → BitVec 64
  off : Nat
  lines : Nat → BitVec 64 × Nat

/-- The bytes the scratches of `T` workers occupy: their cells and lines. -/
def Scratches.regions (sc : Scratches) (T : Nat) : List (BitVec 64 × Nat) :=
  (List.range T).flatMap fun i ↦ [(scratchCell (sc.tbs i) sc.off, scratchCellBytes), lineBlock (sc.lines i)]

/-- The heap blocks of the scratches' lines of `T` workers. -/
def Scratches.blocks (sc : Scratches) (T : Nat) : List (BitVec 64 × Nat) :=
  (List.range T).map fun i ↦ lineBlock (sc.lines i)

/-- The pool is set up, with `num_threads()` `T`, at `pool` and its workers at `wp`, no thread panicking, its
memory apart from the statics, the dispatcher's `IN_TASK` (at its `@DTPOFF`, `inTaskDtpoffLabel`, in its block
`sc.tbs 0`) and `WORKER_ID` (at `cell`), none of the runtime's and of its GOT slots, the started workers' parker
words apart from it (`PoolPre`); the dispatcher's `WORKER_ID` holds its worker index, one of the `T` workers
(`drain`'s `w0 < T`); the `T` workers' scratches hold their lines (`TlsScratch`); and `cell` is `sc.tbs 0` plus
`WORKER_ID`'s `@DTPOFF` (`workerIdDtpoffLabel`), where the code reads `WORKER_ID`: `__tls_get_addr`'s result
(`TlsGetAddrSpec`: the block plus the `tls_index`'s offset, `0` for a local-dynamic `…@TLSLD`) plus `@DTPOFF`;
its 8 bytes do not wrap around. `cell` is `WORKER_ID`'s 8-byte `.tbss` word
(`_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL`, `.zero 8`: pinned asm
`rustc_prover/shim/asm/prover-x86v3clmul.s`, lines 456849 to 456854), not the `SCRATCH` cell (`scratchCell`).
The `Pool`, the workers' array and each started worker's thread block are live heap blocks of `σ` (`PoolLive`), so
the runtime's `LiveDisjoint` keeps them apart (`poolSep_of_ready`), and no other live block holds a byte of the
pool's memory. The pool's setup gives `PoolLive` (`PoolInitSpec`).

`WORKER_ID` is `parallel`'s `thread_local!` `Cell<usize>` with the const initializer `0`
(`crates/prover/parallel/src/lib.rs:50`, `const { Cell::new(0) }`; the `.tbss` word above), so every thread
starts with `0` from the static TLS image, and only a pool worker's entry, `worker_main`, sets it
(lib.rs:178), to the worker's index `1 ≤ id < num_threads()`. A dispatcher is never a pool worker:
`worker_main` sets `IN_TASK` for good and `for_each_chunk` asserts `IN_TASK` clear, so the dispatcher (the
main thread or another thread outside the pool) holds `0`, below `T ≥ 1` (`TopologyAt`); after the pool's
setup this is `ProverAsm.Runtime.workerId_of_poolInit`. -/
def PoolReady [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (d : DataMem) : Prop :=
  TopologyAt T d ∧ PoolPre pool wp T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell σ d ∧
    (∃ w0, ProverAsm.Runtime.WordAt d cell 8 w0 ∧ w0 < T) ∧ TlsScratch σ T sc.tbs sc.off sc.lines d ∧
    cell = sc.tbs 0 + addrOf workerIdDtpoffLabel ∧ NoWrap cell 8 ∧ PoolLive σ pool wp T d

/-- The regions a dispatch inlined in the call's own code reads besides the pool's: the dispatcher's `IN_TASK`
byte (`sc.tbs 0 + IN_TASK@DTPOFF`), the vtables `vts` of the jobs it publishes and the `tls_index` of
`IN_TASK@TLSLD` it hands `__tls_get_addr`. A precondition puts them among its regions (`Regions`,
`ScratchPre`, `PanicFree`, `SharedApart`). -/
def inlineDispatchRegions [Kraken.Labels] (sc : Scratches) (vts : List (Label × Label)) : List (BitVec 64 × Nat) :=
  (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) :: vtableRegions (dispatchVtables vts) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- **What a dispatch inlined in the call's own code needs** besides `PoolReady`, with `S` bytes of stack:
the vtables `vts` and the `tls_index` of `IN_TASK@TLSLD` none of the runtime's or the pool's (`RodataSafe`),
no byte of the workers' scratches on the stack or the return address (the callees write them, and a dispatch
reads the scratches; stated by byte, as a line of capacity `0` holds none and its pointer is not stated), the
`tls_index` mapped with its offset word `0` (a local-dynamic access: the block's base, then
`IN_TASK@DTPOFF`), and the dispatcher's `IN_TASK` clear. `transform` reaches `__tls_get_addr` at its directives
290, 438, 1021 and 1230 (the transpose's, the gathered passes', the deep pass's and the hand-over's dispatch),
`mle_eval_par` on its dispatch path. -/
def InlineDispatchPre [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (vts : List (Label × Label)) (m : MachineData) : Prop :=
  RodataSafe σ pool wp T m.dmem (vtableRegions (dispatchVtables vts) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
    (∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p) ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0

/-- **The memory a dispatch reads, safe from the call's other writes** (`DispatchReads`): the pool's memory
(`PoolMem`), `TOPOLOGY`'s first 20 bytes (`topoBytes`), `POOL`'s first 12 (`poolStaticBytes`), the
dispatcher's `WORKER_ID` (8 bytes at `cell`) and `GLOBAL_PANIC_COUNT` (8 bytes). The pool's memory is none
of the other four; `TOPOLOGY`'s 20 bytes and `POOL`'s 12 do not wrap around; and no byte read is on the `S`
bytes of stack or the return address (a callee's frame), the runtime's or a byte of its GOT slots (which
`malloc`, `free` and the pool's `drain` may write, `RtPost`, `DispatchMem`), in a worker's scratch (which a
claim may regrow), or in one of the regions `rs` the call writes. Without it a call could overwrite
`TOPOLOGY`, `POOL`, the pool or the dispatcher's `WORKER_ID`, and the next dispatch read another pool
(`DispatchRt`). The statics' padding (`TOPOLOGY`'s last 4 bytes, `POOL`'s last 4) is not covered: in the
whole pinned assembly every reference to `TOPOLOGY` and `POOL` is at a fixed offset within `[0, 20)` and
`[0, 12)`; the only sites that take their address are the cold `OnceLock::initialize` paths, which run only
when the `Once` word is not `0`, and `PoolReady` keeps it `0`; so no code reads or writes the padding. -/
def SharedApart [Kraken.Labels] (σ : RtState) (S : Nat) (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64)
    (sc : Scratches) (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  (∀ q, PoolMem pool wp T m.dmem q →
      ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
        InRange cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q)) ∧
    NoWrap (addrOf topologyLabel) topoBytes ∧ NoWrap (addrOf poolLabel) poolStaticBytes ∧
    ∀ q, DispatchReads pool wp T cell m.dmem q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T ++ rs) q

/-- `GLOBAL_PANIC_COUNT`, which the inlined mutex guards read (a nonzero count takes
`panic_count::is_zero_slow_path`; `PoolAt` holds it at `0`), is apart from the stack and from the regions `rs` the
call writes. -/
def PanicFree [Kraken.Labels] (S : Nat) (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  OffStack m S TranscriptTier.panicCountAddr 8 ∧ RegionsApart [(TranscriptTier.panicCountAddr, 8)] rs

/-- **The scratches before a call that dispatches**: none of the `T` workers' cells and lines is one of the
arguments' regions `rs`. -/
def ScratchPre (T : Nat) (sc : Scratches) (rs : List (BitVec 64 × Nat)) : Prop :=
  RegionsApart (sc.regions T) rs

/-- What code that dispatches may write besides its arguments: the `S` bytes below the entry RSP, the runtime's
memory, what was unmapped, the pool's memory, and the workers' scratches with what they regrow into
(`ScratchFree`). -/
def DispatchMem (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m : MachineData)
    (p : BitVec 64) : Prop :=
  scratch m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ PoolMem pool wp T m.dmem p ∨
    ScratchFree σ T sc.tbs sc.off sc.lines m.dmem p

/-- **The runtime and the pool after a call that dispatches**, from `m` to `m'`, the workers' scratches going from
`sc`'s lines to `lines'`: the runtime's invariant holds for `σ'`, the live blocks are apart from its memory and
from each other and mapped, its GOT slots hold its functions (`RtAt`); every live block but the scratches' old
lines and the blocks `freed` the call may hand back is still live; the pool is ready for the next dispatch with
the scratches holding `lines'` (`PoolReady`: `TOPOLOGY`, the pool between two dispatches, `NoPanic` in it, which
the join re-establishes, lane B's `PoolAt.of_join`, the dispatcher's `WORKER_ID` word at `cell`, kept:
`PubPre.of_join`, and `TlsScratch`, which the pool's dispatch gives back); no pool memory that was not the pool's
before (the workers' array and the parkers' words unchanged), so what was apart from the pool's memory still is;
the scratches' new lines, and the blocks live after the call that were not before it, in the memory the runtime
could change (`RtMem`: the runtime's, the unmapped, an old line) or the blocks `freed` (as the pool's `RtStep`),
so what was apart from those stays apart from them (`ScratchPre`, `SharedApart` at the next dispatch); and the
runtime owns only what it owned, what was unmapped, the blocks `freed` and the scratches' old lines: the call
gives it no other byte, so a caller's slot it wrote stays the caller's. -/
def DispatchRt [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (pool wp cell : BitVec 64) (T : Nat)
    (sc : Scratches) (freed : List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) :
    Prop :=
  RtAt rt σ' m'.dmem ∧ (∀ b ∈ σ.live, b ∉ sc.blocks T → b ∉ freed → b ∈ σ'.live) ∧
    PoolReady σ' T pool wp cell { sc with lines := lines' } m'.dmem ∧
    (∀ q, PoolMem pool wp T m'.dmem q → PoolMem pool wp T m.dmem q) ∧
    (∀ i < T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      RtMem σ T sc.lines m.dmem p ∨ InRegions freed p) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ T sc.lines m.dmem p ∨ InRegions freed p) ∧
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (freed ++ sc.blocks T) p

/-- **The return of a call into code that dispatches, the workers' scratches holding `lines'`**, its memory stated
against `d`: the runtime and the pool after it (`DispatchRt`, no block freed), the callee-saved registers and the mapped
memory kept, the direction flag clear (the caller's next callees, `free` and `memcpy` after `transform`, ask it),
and memory `d` up to `DispatchMem` and `W`, but for the heap blocks handed out during the call and still live, no
scratch line (`NewLive`, as the pool's `DrainPost`): their bytes are `d`'s, so that the blocks a claim allocates
and keeps hold what `d` (its effect) says. -/
def DispatchPostAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp cell : BitVec 64) (T : Nat)
    (sc : Scratches) (W : BitVec 64 → Prop) (d : DataMem) (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) :
    Prop :=
  DispatchRt rt σ σ' pool wp cell T sc [] lines' m m' ∧ Saved m m' ∧ m'.df = false ∧
    SameOutside d m'.dmem (fun p ↦ (DispatchMem S σ pool wp T sc m p ∧ ¬ NewLive σ σ' T sc.lines lines' p) ∨ W p)

/-- **The return of a call into code that dispatches** (`DispatchPostAt`, the workers' scratches holding some
`lines'`). -/
def DispatchPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp cell : BitVec 64) (T : Nat)
    (sc : Scratches) (W : BitVec 64 → Prop) (d : DataMem) (m m' : MachineData) : Prop :=
  ∃ lines', DispatchPostAt rt S σ σ' pool wp cell T sc W d lines' m m'

/-! ## `AdditiveNttF64::twiddle` -/

/-- The stack `twiddle` uses: three pushes. -/
abbrev twiddleStack : Nat := 24

/-- `twiddle`'s read-only data, which its path for blocks of `2^24` or more reads: the lane indices
`[0, 1, 2, 3]` (`.LCPI638_0`, 32 bytes, read with `vmovdqa`, so 32-byte aligned) and the words `4`, `8`, `12`,
`63`, `16` (`.LCPI638_1` to `.LCPI638_5`, broadcast with `vpbroadcastq`); pinned assembly lines 256733 to
256751. -/
def twiddleTables : List (Label × List UInt8) :=
  [(".LCPI638_0", [0, 1, 2, 3].flatMap wordBytes), (".LCPI638_1", wordBytes 4), (".LCPI638_2", wordBytes 8),
    (".LCPI638_3", wordBytes 12), (".LCPI638_4", wordBytes 63), (".LCPI638_5", wordBytes 16)]

/-- The sixteen bytes `standard` and `F64::inv` read with an aligned 16-byte move (`vmovdqa`): the carry-less
products of the nibbles `0` to `15` by `0x1b`, the reduction of `x^64 + x^4 + x^3 + x + 1`. -/
def nibbleReduceBytes : List UInt8 := [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]

/-- A byte shuffle table of the same reduction, sixteen bytes: one lane of the tables `run_layers`' closures and the
multilinear evaluations read. -/
def reduceShuffleBytes : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- The 32 bytes the closures of `run_layers` read with `vmovdqa`: `reduceShuffleBytes` in both lanes. -/
def layersShuffleBytes : List UInt8 := reduceShuffleBytes ++ reduceShuffleBytes

/-- The label of `gf2_64::FROBENIUS`, the static `F64::inv` passes to `gf2_64::frobenius`. -/
def frobeniusLabel : Label := "_RNvNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_649FROBENIUS"

/-- The square in `GF(2^64)` modulo `x^64 + x^4 + x^3 + x + 1` of the word `a < 2^64`: bit `i` of `a` at bit `2i`,
then each bit `64 + i` from the top folded down by `x^64 = x^4 + x^3 + x + 1`. -/
def gf64Square (a : Nat) : Nat :=
  let sq := (List.range 64).foldl (fun acc i ↦ if a.testBit i then acc ||| 2 ^ (2 * i) else acc) 0
  (List.range 64).reverse.foldl
    (fun acc i ↦ if acc.testBit (64 + i) then acc ^^^ (0x1000000000000001b <<< i) else acc) sq

/-- `frobenius_table(k)`'s basis, as `gf2_64.rs` builds it: word `j < 64` is `x^j` squared `k` times. -/
def frobeniusBasis (k : Nat) : List Nat :=
  (List.range 64).map fun j ↦ (List.range k).foldl (fun v _ ↦ gf64Square v) (2 ^ j)

/-- `frobenius_table(k)` flattened, `table[p][n]` at `16 p + n`: the `xor` of the basis words `4p + b` for the
bits `b < 4` of `n`, the `k`-th Frobenius power of nibble `n` at nibble position `p`. -/
def frobeniusTable (k : Nat) : List Nat :=
  let basis := frobeniusBasis k
  (List.range 256).map fun idx ↦
    (List.range 4).foldl (fun acc b ↦ if (idx % 16).testBit b then acc ^^^ basis.getD (4 * (idx / 16) + b) 0 else acc) 0

/-- `FROBENIUS`'s 6144 bytes: `frobenius_table(6)`, `(12)` and `(24)`, 256 little-endian words each, as the
compiler evaluates the `const fn` (`rodata.sh` compares them with the pinned assembly's data). -/
def frobeniusBytes : List UInt8 :=
  [6, 12, 24].flatMap fun k ↦ (frobeniusTable k).flatMap fun v ↦ wordBytes v.toUInt64

/-- The tables `F64::inv`, which `standard` calls, reads beside `.LCPI747_0`: `FROBENIUS` (`frobeniusBytes`), whose
three tables' addresses it passes to `gf2_64::frobenius`; 8-byte aligned in the assembly, read with unaligned moves. -/
def frobeniusTables : List (Label × List UInt8) := [(frobeniusLabel, frobeniusBytes)]

/-- `standard(dim)`'s constant pools, assembly lines 243153 to 243258 and 310878: the powers `2^0` to `2^47` four
a table (`.LCPI615_0` to `.LCPI615_11`) and the lane indices `[0, 1, 2, 3]` (`.LCPI615_12`), 32-byte aligned
(`vmovaps`, `vmovdqa`); the words `1`, `4`, `8`, `12`, `63`, `16` (`.LCPI615_13`, `.LCPI615_14`, `.LCPI615_16` to
`.LCPI615_19`, `vpbroadcastq`); `nibbleReduceBytes` at `.LCPI615_15` and at `F64::inv`'s product lookup
`.LCPI747_0` (lane B's `spillBytes`), 16-byte aligned. -/
def standardPools : List (Label × List UInt8) :=
  [(".LCPI615_0", [1, 2, 4, 8].flatMap wordBytes), (".LCPI615_1", [16, 32, 64, 128].flatMap wordBytes),
    (".LCPI615_2", [256, 512, 1024, 2048].flatMap wordBytes),
    (".LCPI615_3", [4096, 8192, 16384, 32768].flatMap wordBytes),
    (".LCPI615_4", [65536, 131072, 262144, 524288].flatMap wordBytes),
    (".LCPI615_5", [1048576, 2097152, 4194304, 8388608].flatMap wordBytes),
    (".LCPI615_6", [16777216, 33554432, 67108864, 134217728].flatMap wordBytes),
    (".LCPI615_7", [268435456, 536870912, 1073741824, 2147483648].flatMap wordBytes),
    (".LCPI615_8", [4294967296, 8589934592, 17179869184, 34359738368].flatMap wordBytes),
    (".LCPI615_9", [68719476736, 137438953472, 274877906944, 549755813888].flatMap wordBytes),
    (".LCPI615_10", [1099511627776, 2199023255552, 4398046511104, 8796093022208].flatMap wordBytes),
    (".LCPI615_11", [17592186044416, 35184372088832, 70368744177664, 140737488355328].flatMap wordBytes),
    (".LCPI615_12", [0, 1, 2, 3].flatMap wordBytes), (".LCPI615_13", wordBytes 1), (".LCPI615_14", wordBytes 4),
    (".LCPI615_16", wordBytes 8), (".LCPI615_17", wordBytes 12), (".LCPI615_18", wordBytes 63),
    (".LCPI615_19", wordBytes 16), (".LCPI615_15", nibbleReduceBytes), (".LCPI747_0", nibbleReduceBytes)]

/-- `standard(dim)`'s read-only data: its constant pools and `F64::inv`'s (`standardPools`), and `FROBENIUS`
(`frobeniusTables`). -/
def standardTables : List (Label × List UInt8) := standardPools ++ frobeniusTables

/-- The read-only data of `run_layers` and the code that calls it: `twiddle`'s, and the shuffle table each of
`run_layers`' three closures reads (`.LCPI635_0`, `.LCPI636_0`, `.LCPI637_0`, 32-byte aligned; assembly lines
251663, 254753, 256316). -/
def runLayersTables : List (Label × List UInt8) :=
  twiddleTables ++ [(".LCPI635_0", layersShuffleBytes), (".LCPI636_0", layersShuffleBytes),
    (".LCPI637_0", layersShuffleBytes)]

/-- `transform`'s read-only data: `run_layers`', and the eight zero bytes whose address it takes
(`.Lanon.8452a034753561ef8dfe2924a1481160.106`, assembly line 454101). -/
def transformTables : List (Label × List UInt8) :=
  runLayersTables ++ [(".Lanon.8452a034753561ef8dfe2924a1481160.106", List.replicate 8 0)]

/-- `ZERO_STATE`, the zero Keccak state whose address `MerkleBuilder::absorb` hands `hash_many_from_state_uninit`
for the climb to the cut: 200 zero bytes (`.zero 200` in `.rodata..Lanon.8452a034753561ef8dfe2924a1481160.226`,
the pinned assembly's line 455000). -/
def zeroStateTable : Label × List UInt8 := (".Lanon.8452a034753561ef8dfe2924a1481160.226", List.replicate 200 0)

/-- The read-only data `MerkleBuilder::absorb` and its callees read: `ZERO_STATE` and
`hash_many_from_state_uninit`'s tables. -/
def absorbTables : List (Label × List UInt8) := zeroStateTable :: Keccak.hashManyTables

/-- `commit_keeping`'s read-only data: `standard`'s, `transform`'s and `absorb`'s but the round constants
(`Keccak.rcLabel`), which `CommitPre` states apart (`RcAt`). -/
def commitTables : List (Label × List UInt8) :=
  standardTables ++ transformTables ++ absorbTables.filter (·.1 ≠ Keccak.rcLabel)

/-! ## The vtables -/

/-- The vtables `vs` of the pinned `.data.rel.ro`, each a vtable's label and the function its `call` slot holds:
the slot holds the function (`VtableSlotAt`). A job's vtable is the one `parallel::drain` calls through
(`JobAt`), a closure's the one its callee calls through; the rodata gate's `labels` name each vtable a
contract's code reads. -/
def VtablesAt [Kraken.Labels] (d : DataMem) (vs : List (Label × Label)) : Prop :=
  ∀ v ∈ vs, VtableSlotAt d (addrOf v.1) vtableCall (Kraken.label! v.2)

/-- The vtable of `ntt::stage::transpose_lane_major`'s `for_each_chunks_mut` job. -/
def transposeLaneMajorVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.21"

/-- The vtable of `DeepPass::in_place`'s `for_each_chunks_mut` job. -/
def deepInPlaceVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.28"

/-- The vtable of `AdditiveNttF64::hand_over`'s `for_each_chunks_mut` job. -/
def handOverVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.29"

/-- The vtable of `GatheredPass::run`'s job. -/
def gatheredRunVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.35"

/-- The vtable of `ntt::source::replicate`'s `for_each` job. -/
def replicateVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.33"

/-- The vtable of `DeepPass::with_message`'s job. -/
def withMessageVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.34"

/-- The vtables of the jobs `transform` and its callees publish, with their trampolines. -/
def transformVtables : List (Label × Label) :=
  [(transposeLaneMajorVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB4_10chunks_mutB13_NCNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt5stage20transpose_lane_major0E0E0E0B3x_"),
   (deepInPlaceVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB2y_8DeepPass8in_place0E0E0E0B2C_"),
   (handOverVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB2C_8twiddles14AdditiveNttF649hand_over0E0E0E0B2E_"),
   (gatheredRunVtableLabel,
    "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_"),
   (replicateVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicates_0E0BI_"),
   (withMessageVtableLabel,
    "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB4_8DeepPass12with_messages_0B8_")]

/-- The vtable of `openings::built_rows`' `for_each_chunks_mut` job from `rows`' first closure. -/
def builtRowsAVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.31"

/-- The vtable of `openings::built_rows`' `for_each_chunks_mut` job from `rows`' second closure. -/
def builtRowsBVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.32"

/-- The vtable of `openings::Rebuild::run`'s job. -/
def rebuildRunVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.36"

/-- The vtables of the jobs `rows` and its callees publish, with their trampolines. -/
def rowsVtables : List (Label × Label) :=
  [(builtRowsAVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutTQSINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64ERSjB30_EKj1_NCINvB4_10chunks_mutB13_NCNCINvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openings10built_rowsNCINvMB3H_NtNtB3J_8twiddles14AdditiveNttF6413finished_rowsNCNvB4J_4rows0E0Es_0s0_0E0E0E0B3L_"),
   (builtRowsBVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutTQSINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64ERSjB30_EKj1_NCINvB4_10chunks_mutB13_NCNCINvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openings10built_rowsNCINvMB3H_NtNtB3J_8twiddles14AdditiveNttF6413finished_rowsNCNvB4J_4rowss0_0E0Es_0s0_0E0E0E0B3L_"),
   (rebuildRunVtableLabel,
    "_RNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openingsNtB6_7Rebuild3run0Ba_")]

/-- The vtable of `multilinear::fill_eq_table`'s `for_each_chunks_mut` job. -/
def fillEqVtableLabel : Label := ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.8"

/-- The vtable of the job `fill_eq_table` publishes, with its trampoline. -/
def fillEqVtables : List (Label × Label) :=
  [(fillEqVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNvNtB24_11multilinear13fill_eq_tables_0E0E0E0B24_")]

/-- The vtable of `multilinear::mle_eval_par`'s `map_reduce` job. -/
def mleEvalVtableLabel : Label := ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.2"

/-- The vtable of the job `mle_eval_par` publishes, with its trampoline. -/
def mleEvalVtables : List (Label × Label) :=
  [(mleEvalVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCINvB4_10map_reduceBJ_NCNvNtBP_11multilinear12mle_eval_pars_0NCB29_0NCB29_s0_0E0Es_0BP_")]

/-- The vtable of `commit_keeping`'s sink, the closure `prove_execution`'s commit fragment hands to `transform`. -/
def commitSinkVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.188"

/-- `commit_keeping`'s sink's vtable, with the closure its `call` slot holds. -/
def commitVtables : List (Label × Label) :=
  [(commitSinkVtableLabel,
    "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_")]

/-- The `dyn FnMut` vtable of the closure `OnceLock::initialize` hands to `Once::call` when
`MerkleBuilder::absorb` first claims a block (`Progress::claim`'s `get_or_init`): drop, size `8`, align `8`, the
`FnOnce` shim, and at `32` (`vtableCallMut`) `call_mut`, which `Once::call` calls (`OnceCallSpec`). -/
def claimOnceVtableLabel : Label := ".Lanon.8452a034753561ef8dfe2924a1481160.54"

/-- The closure the `call_mut` slot of `claimOnceVtableLabel` holds: `call_once_force`'s closure, which
allocates the flags. -/
def claimOnceClosureLabel : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtCsgFX3jaOk65H_5alloc5boxed3BoxSINtNtNtCskADBYZwJmSU_4core4sync6atomic6AtomicbEEE10initializeNCINvB1a_11get_or_initNCNvMs0_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB3J_8Progress5claim0E0zE0E0B3L_"

/-- The offset of a `dyn FnMut` vtable's `call_mut` slot. -/
def vtableCallMut : Nat := 32

/-- The `call_mut` slot of `claimOnceVtableLabel`, 8 bytes, in `.data.rel.ro` (the pinned assembly's line 453811):
a relocated word the loader fills with `claimOnceClosureLabel`'s address. -/
def claimOnceSlot [Kraken.Labels] : BitVec 64 × Nat :=
  (addrOf claimOnceVtableLabel + BitVec.ofNat 64 vtableCallMut, 8)

/-- `claimOnceVtableLabel`'s `call_mut` slot holds the closure (`VtableSlotAt`). -/
def ClaimOnceVtableAt [Kraken.Labels] (d : DataMem) : Prop :=
  VtableSlotAt d (addrOf claimOnceVtableLabel) vtableCallMut (Kraken.label! claimOnceClosureLabel)

/-- `twiddle(&self, layer, block)`'s entry state: the table of `standard(dim)`, `dim ≤ 63`, at RDI, off the
stack; `layer < dim` in RSI; `block < 2^layer` in RDX; its read-only data at its labels (`twiddleTables`). -/
def TwiddlePre [Kraken.Labels] (dim layer block : Nat) (m : MachineData) : Prop :=
  StackOk m twiddleStack ∧ TablesAt m twiddleStack twiddleTables ∧
    (∃ ev tb, NttAt m.dmem (reg m .rdi) ev tb dim ∧
      ∀ r ∈ nttRegions (reg m .rdi) ev tb dim, OffStack m twiddleStack r.1 r.2) ∧
    dim ≤ 63 ∧ (reg m .rsi).toNat = layer ∧ layer < dim ∧ (reg m .rdx).toNat = block ∧ block < 2 ^ layer

/-- `twiddle`'s return: RAX the twiddle's word; memory as it was but for the stack below the entry RSP; the
direction flag as it was. -/
def TwiddlePost (dim layer block : Nat) (m m' : MachineData) : Prop :=
  reg m' .rax = (twiddleOf dim layer block).lane.toBitVec ∧
    SameOutside m.dmem m'.dmem (scratch m twiddleStack) ∧ Saved m m' ∧ m'.df = m.df

/-- **`twiddle`'s contract.** -/
def TwiddleSpec [Host] : Prop :=
  ∀ dim layer block, Spec (Kraken.label! twiddleLabel) (TwiddlePre dim layer block) (TwiddlePost dim layer block)

/-! ## `AdditiveNttF64::standard` -/

/-- `standard(dim)`'s entry state, with `S` bytes of stack, the direction flag clear and RSP `8` modulo `16` (the
System V ABI's entry, which `malloc`, `memcpy` and `F64::inv` need): the runtime at `σ`, the result's 48 bytes at RDI
mapped, `1 ≤ dim ≤ 63` in RSI; its read-only data at its labels (`standardTables`). The result and the tables are
apart, off the stack and not the runtime's. -/
def StandardPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) nttBytes ∧ TablesAt m S standardTables ∧
    Regions σ m S ((reg m .rdi, nttBytes) :: tableRegions standardTables) ∧
    (reg m .rsi).toNat = dim ∧ 1 ≤ dim ∧ dim ≤ 63

/-- `standard`'s return: the table of `standard(dim)` at the result, its two buffers fresh heap blocks;
memory changed only in the result, the runtime's memory, what was unmapped and the stack; the call gives the
runtime nothing (`NoGift`: `RtPost` alone would let it own the result, which `standard` only writes, and an
inlining fragment's frame holds the result, which must stay none of the runtime's); the direction flag clear (the
caller's next callee, `malloc` in `commit_keeping`, asks it); every block live after the call that was not
before it is fresh (`Fresh`: a caller that tracks where the live blocks come from, `DispatchRt`, needs it); the
hole left alone (`HoleKept`: `standard` writes only mapped bytes, and its runtime calls map none of the hole). -/
def StandardPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' ev tb, RtPost rt S σ σ' (InRange (reg m .rdi) nttBytes) m m' ∧ NoGift σ σ' m ∧ m'.df = false ∧
    KeepsLive σ σ' ∧ (∀ b ∈ σ'.live, b ∉ σ.live → Fresh S σ σ' m m' b.1 b.2) ∧
    NttAt m'.dmem (reg m .rdi) ev tb dim ∧ Fresh S σ σ' m m' ev (8 * (nttEvals dim).length) ∧
    Fresh S σ σ' m m' tb (tableBytes * dim) ∧ HoleKept m m'

/-- **`standard`'s contract.** -/
def StandardSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ dim, SpecOrStop (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim)

/-! ## `AdditiveNttF64::run_layers` -/

/-- `run_layers`'s arguments: the table's dimension `dim`; `log_d`, `N`; the buffer's words `buf` at `bufPtr`; the source's
words at `srcPtr`, if any; `num_ntts`, `first_layer`, `outer_log`, `sub_idx`; the live rows at `livePtr`, if
any. -/
structure RunLayersArgs where
  dim : Nat
  N : Nat
  bufPtr : BitVec 64
  buf : List K
  src : Option (BitVec 64 × List K)
  numNtts : Nat
  first : Nat
  outer : Nat
  sub : Nat
  live : Option (BitVec 64 × List Nat)

/-- The rows the call must leave right: the live rows, or all the sub-block's `2^(N - outer)`. -/
def RunLayersArgs.rowsOut (a : RunLayersArgs) : List Nat :=
  a.live.elim (List.range (2 ^ (a.N - a.outer))) (·.2)

/-- `run_layers`' stack arguments: the six words above the return address (`num_ntts`, `first_layer`,
`outer_log`, `sub_idx`, the live rows' address and length). -/
def runLayersArgs (m : MachineData) : BitVec 64 × Nat := (off (rspOf m) 8, 48)

/-- `run_layers`'s entry state, with `S` bytes of stack: the table of `standard(dim)` at RDI; the buffer, a slice
of `2^(N - outer)` rows of `num_ntts` words, at RSI, RDX; the source, a slice as long, at RCX, R8 (a null
address for `None`); `N` in R9; `num_ntts`, `first_layer`, `outer_log`, `sub_idx` and the live rows (a slice
of rows of the sub-block in order, repeats allowed as `finished_rows` passes them, null for `None`) on the
stack; `outer ≤ first ≤ N ≤ dim ≤ 63`, `sub < 2^outer`; `twiddle`'s tables (its closures call `twiddle`); `memcpy`'s
GOT slot, apart from the buffer and the source (it and its closures call `memcpy`); the direction flag clear and
RSP `8` modulo `16` (the System V ABI's entry).
The table, the buffer, the source and the live rows are apart and off the stack; the tables and the stack
arguments (`runLayersArgs`, not wrapping from the return address on, which the driver re-reads each layer and the
closures through their captures) apart from the buffer, the only memory the call writes outside its stack. -/
def RunLayersPre [Kraken.Labels] (S : Nat) (a : RunLayersArgs) (m : MachineData) : Prop :=
  let rows := 2 ^ (a.N - a.outer)
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  StackOk m S ∧ TablesAt m S runLayersTables ∧ ApartTables a.bufPtr (8 * a.buf.length) runLayersTables ∧
  GotAt m S ((a.bufPtr, 8 * a.buf.length) :: (a.src.map fun s ↦ (s.1, 8 * s.2.length)).toList) ["memcpy"] ∧
  (∃ ev tb, NttAt m.dmem (reg m .rdi) ev tb a.dim ∧
    (∀ r ∈ nttRegions (reg m .rdi) ev tb a.dim, OffStack m S r.1 r.2) ∧
    ∀ r ∈ nttRegions (reg m .rdi) ev tb a.dim, Apart r.1 r.2 a.bufPtr (8 * a.buf.length)) ∧
  reg m .rsi = a.bufPtr ∧ (reg m .rdx).toNat = a.buf.length ∧ KsAt m.dmem a.bufPtr a.buf ∧
  OffStack m S a.bufPtr (8 * a.buf.length) ∧ a.buf.length = rows * a.numNtts ∧ 0 < a.numNtts ∧
  (match a.src with
    | none => reg m .rcx = 0
    | some (p, xs) => reg m .rcx = p ∧ p ≠ 0 ∧ (reg m .r8).toNat = xs.length ∧ xs.length = a.buf.length ∧
        KsAt m.dmem p xs ∧ OffStack m S p (8 * xs.length) ∧ Apart p (8 * xs.length) a.bufPtr (8 * a.buf.length)) ∧
  (reg m .r9).toNat = a.N ∧ stackArg m 1 = a.numNtts ∧ stackArg m 2 = a.first ∧ stackArg m 3 = a.outer ∧
  stackArg m 4 = a.sub ∧
  (match a.live with
    | none => stackArg m 5 = 0
    | some (p, rs) => stackArg m 5 = p.toNat ∧ p ≠ 0 ∧ stackArg m 6 = rs.length ∧
        (∀ i (h : i < rs.length), UsizeAt m.dmem (off p (8 * i)) rs[i]) ∧ rs.Pairwise (· ≤ ·) ∧
        (∀ r ∈ rs, r < rows) ∧ OffStack m S p (8 * rs.length) ∧
        Apart p (8 * rs.length) a.bufPtr (8 * a.buf.length)) ∧
  Mapped m.dmem (runLayersArgs m).1 (runLayersArgs m).2 ∧ NoWrap (rspOf m) (8 + (runLayersArgs m).2) ∧
  Apart (runLayersArgs m).1 (runLayersArgs m).2 a.bufPtr (8 * a.buf.length) ∧
  a.outer ≤ a.first ∧ a.first ≤ a.N ∧ a.N ≤ a.dim ∧ a.dim ≤ 63 ∧ a.sub < 2 ^ a.outer

/-- `run_layers`'s return: each row the call must leave right holds, in each lane, the layers from
`first_layer` on of the source (the buffer if none), with `standard(dim)`'s twiddles; memory changed only in the buffer and the stack below the
entry RSP. -/
def RunLayersPost (S : Nat) (a : RunLayersArgs) (m m' : MachineData) : Prop :=
  let input := a.src.elim a.buf (·.2)
  (∀ r ∈ a.rowsOut, ∀ l < a.numNtts,
    BytesAt m'.dmem (off a.bufPtr (8 * (r * a.numNtts + l)))
      (runLayersAt a.dim a.N a.numNtts a.first a.outer a.sub input r l).toBytes) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange a.bufPtr (8 * a.buf.length) p ∨ scratch m S p) ∧
    Saved m m'

/-- **`run_layers`'s contract.** -/
def RunLayersSpec [Host] (S : Nat) : Prop :=
  ∀ a, SpecOrStop (Kraken.label! runLayersLabel) (RunLayersPre S a) (RunLayersPost S a)

/-! ## The codeword an encode keeps -/

/-- Bytes of a `Codeword`. -/
abbrev codewordBytes : Nat := 72

/-- **The `Codeword` at `p`** of an encode on `2^N` positions from layer `start`, `numNtts` lanes a row, of the
lanes' messages `lane`: its tag at `0`, its plan at `8` (`log_d`, `num_ntts`, `start`, `deep_start`, `max_g` at `8`,
`16`, `24`, `32`, `40`),
then at `48`

- `Whole` (`0`): a `Vec<F64>` of the codeword's rows;
- `BeforeDeep` (`1`): a `Vec<F64>` whose words, repeated, are the codeword's rows before the layers from
  `deep_start` on (the whole buffer, or one replica of the message when every layer is deep);
- `Nothing` (`2`): the lane count `nLanes` of the lane-major message `msg`, whose lanes are `lane`. -/
def CodewordAt (d : DataMem) (p : BitVec 64) (N start numNtts : Nat) (lane : Nat → Array K)
    (msg : List K) : Prop :=
  UsizeAt d (off p 8) N ∧ UsizeAt d (off p 16) numNtts ∧ UsizeAt d (off p 24) start ∧
  ∃ deep maxG, UsizeAt d (off p 32) deep ∧ UsizeAt d (off p 40) maxG ∧ start ≤ deep ∧ deep ≤ N ∧
    ((UsizeAt d p 0 ∧ ∃ w, VecKAt d (off p 48) w
        (List.ofFn (n := 2 ^ N * numNtts) fun i ↦ codewordAt N start lane (i.val / numNtts) (i.val % numNtts))) ∨
      (UsizeAt d p 1 ∧ ∃ w xs, VecKAt d (off p 48) w xs ∧ 0 < xs.length ∧
        ∀ r < 2 ^ N, ∀ l < numNtts,
          xs.getD ((r * numNtts + l) % xs.length) 0 = beforeDeepAt N start deep lane r l) ∨
      (UsizeAt d p 2 ∧ ∃ nLanes, UsizeAt d (off p 48) nLanes ∧
        ∀ t, lane t = laneMsg msg nLanes numNtts (2 ^ (N - start)) t))

/-- The heap blocks a `Codeword` at `p` owns, if it holds a buffer: the buffer's address and bytes. -/
def CodewordBuf (d : DataMem) (p : BitVec 64) : Option (BitVec 64 × Nat) :=
  if wordOf d p 8 = 2 then none
  else some (BitVec.ofNat 64 (wordOf d (off p 56) 8), 8 * wordOf d (off p 64) 8)

/-! ## The sink's job -/

/-- The sink's call `call(data, first_row, rows)` (RDI, RSI, RDX, RCX: the closure's environment, the first
row's index in the domain, the rows' address and word count): its environment, its vtable and the trampoline
the vtable's `call` slot holds. -/
structure Sink where
  data : BitVec 64
  vtable : BitVec 64
  entry : Int64

/-- **What the sink does**, as a function of memory: `eff first xs` its effect on the rows `xs` from row
`first`, up to `Same` (a renaming of the blocks it allocates, as `UpToBlocks`); `Inv` what it needs of
memory; `Done d first` that the block from `first` was handed to it already (the Merkle builder's claim
flags); `Fits k first words d` that it takes a block of `2^k` rows from `first`, `words` words in all, in
memory `d` (the Merkle builder: aligned, inside the tree, of the size of the blocks before, whole leaf groups
of a cut tree). Its calls outside `Fits`, or on a block done, are the ones it panics on. `Pre first xs d` is
what a call on the block from `first`, handed the rows `xs`, needs of memory beyond `Inv`, which the other
blocks' calls keep (the Merkle builder: the block's own finished rows, and memory representing the dispatch's
progress, other claims possibly mid-block, this block not begun). It restricts the calls the contract covers
to the ones the dispatch makes, which the pool's readiness (`claimReady`, kept by the other claims' steps) and
the window's (`SinkJob.Ready`) carry. The sink is still specified on every call it gets only because the
dispatch hands each block exactly its finished rows `blockRows` (the transform's calls, `TransformSpec`) and
`claimReady` states `Pre` of exactly those rows: a `Pre` that pins `xs` to other rows would leave the real calls
unspecified. `Fresh` holds the bytes where the model places the blocks a call allocates and where `Same`
may rename them (the Merkle builder's flags' block). The memory the runtime could hand out at a call is among
them (`SinkSpec`), and the caller's memory that the effect must keep is not (`TransformSpec`: the window's
words). -/
structure SinkJob where
  Inv : DataMem → Prop
  Done : DataMem → Nat → Prop
  Fits : Nat → Nat → Nat → DataMem → Prop
  eff : Nat → List K → DataMem → DataMem
  Same : DataMem → DataMem → Prop
  Pre : Nat → List K → DataMem → Prop
  Fresh : BitVec 64 → Prop

/-- The job ready for a window of `rows` rows from `first`, cut into blocks of `2^k` rows each handed `blk` of its
first row: `Inv`, none of the window's rows done (rows of another window may be: `encode_lane_major`'s second
half of the cosets runs on a builder the first half filled), and each block's `Pre`. -/
def SinkJob.Ready (j : SinkJob) (first rows k : Nat) (blk : Nat → List K) (d : DataMem) : Prop :=
  j.Inv d ∧ (∀ f, first ≤ f → f < first + rows → ¬ j.Done d f) ∧
    ∀ i < rows / 2 ^ k, j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) d

/-- A call on an aligned block of `2^k` rows that it takes (`Inv`, `Pre`, not done, fitting) keeps `Inv`, keeps
every block done, and keeps every other aligned block not done, fitting and with its `Pre` (a row of the call's
own block may become done with it). -/
def SinkJob.Steps (j : SinkJob) : Prop :=
  ∀ k f xs d, 2 ^ k ∣ f → j.Inv d → j.Pre f xs d → ¬ j.Done d f → j.Fits k f xs.length d →
    j.Inv (j.eff f xs d) ∧ (∀ g, j.Done d g → j.Done (j.eff f xs d) g) ∧
      ∀ g ys, 2 ^ k ∣ g → g ≠ f →
        (¬ j.Done d g → ¬ j.Done (j.eff f xs d) g) ∧ (∀ n, j.Fits k g n d → j.Fits k g n (j.eff f xs d)) ∧
          (j.Pre g ys d → j.Pre g ys (j.eff f xs d))

/-- `x` is `e` up to the sink's `Same`, but for the bytes `G`: the memory a run of the sink's calls
leaves, against their effects, `G` the bytes their frames left unstated. -/
def SinkRel (j : SinkJob) (G : BitVec 64 → Prop) (x e : DataMem) : Prop :=
  ∃ d, j.Same d e ∧ SameOutside d x G

/-- The bytes of the blocks of the job's heap `H` in `m'` that are not in `m`'s: the blocks a call of
the sink from `m` to `m'` allocated and keeps. -/
def NewHeap (H : DataMem → List (BitVec 64 × Nat)) (m m' : DataMem) (p : BitVec 64) : Prop :=
  ∃ b ∈ H m', b ∉ H m ∧ InRange b.1 b.2 p

/-- The byte `p` is in a block of the job's heap `H` in `d`. -/
def HeapAt (H : DataMem → List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) : Prop :=
  ∃ b ∈ H d, InRange b.1 b.2 p

/-- `d` and `d'` agree on the sink's bytes `J` and on the blocks of the heap `H` in `d`. -/
def AgreeJH (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (d d' : DataMem) : Prop :=
  ∀ p, J p ∨ HeapAt H d p → d.get? p = d'.get? p

/-- **`Same` survives one write of both sides**: from `d` and `e` the same up to `Same`, memories `d'` and `e'`
that differ from them only in the bytes `R`, and agree there, are the same up to `Same`, for `R` off `J` and off
the heap's blocks in `d` and `e`. `DeepPass::in_place` writes the window (`run_layers`, unless deferred) before
each sink call, so a claim's memory and the sink's effects so far differ by `Same` and that write. -/
def SinkJob.SameWrite (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ (R : BitVec 64 → Prop) d e d' e', j.Same d e → SameOutside d d' R → SameOutside e e' R →
    (∀ p, R p → d'.get? p = e'.get? p) → (∀ p, R p → ¬ J p ∧ ¬ HeapAt H d p ∧ ¬ HeapAt H e p) →
    j.Same d' e'

/-- **The sink's job composes**: the laws of its model that let one claim call the sink on several blocks in a
row (`SinkSeq.of_composes`), for its bytes `J` and its heap `H`. The footprints are `J` and the heap's blocks, as `ConfinedB`'s, `InvFrame`'s and
`InvSame`'s:
- `refl`, `symm`: `Same` is reflexive and symmetric (`UpToBlocks`);
- `writes`: a call's effect writes only `J` and its result's heap blocks (`ConfinedB`'s first clause), and
  `heap`: those blocks' bytes are the old heap's or `Fresh` (where the model places the blocks it allocates);
- `mapped`: `J` is mapped wherever `Inv` holds;
- `inv`, `notDone`, `fits`, `pre`: `Inv`, a block not done, its fit and its `Pre` read only `J` and the heap's
  blocks (`InvFrame`, without the change of mapping, which a call's frame does not keep); `invSame`,
  `notDoneSame`, `fitsSame`, `preSame`: `Same` keeps them (`InvSame`, `ReadySame`);
- `sameWrite`: `Same` survives one write of both sides off `J` and the heaps (`SinkJob.SameWrite`), which
  `UpToBlocks`'s `agree` does not give: only the model knows that its renaming ignores those bytes;
- `step`: `Same`'s renaming composes with a call's frame (`UpToBlocks`'s `congr` and `agree`, the call's frame
  `F` and the bytes `G` off `J` and the heaps' blocks), from a call memory with the call's `Pre` (the Merkle
  builder's `Pre` places its flags' block in the region its `Same` renames). From `m`, which is the effects `e`
  but for `G`, a call that leaves `m'` as its effect on `m` but for `F` leaves `m'` as its effect on `e`, but for
  `F` and the bytes of `G` outside the heap blocks it allocated (`NewHeap`, whose contents are the call's). It is
  a law of the model, not a consequence of the others: `Same` renames the blocks a call allocates, and only
  the model knows which bytes the renaming leaves free. -/
structure SinkJob.Composes (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) :
    Prop where
  refl : ∀ d, j.Same d d
  symm : ∀ d d', j.Same d d' → j.Same d' d
  writes : ∀ f xs d, SameOutside d (j.eff f xs d) fun p ↦ J p ∨ HeapAt H (j.eff f xs d) p
  heap : ∀ f xs d p, HeapAt H (j.eff f xs d) p → HeapAt H d p ∨ j.Fresh p
  mapped : ∀ d p, j.Inv d → J p → (d.get? p).isSome
  inv : ∀ d d', AgreeJH J H d d' → j.Inv d → j.Inv d'
  invSame : InvSame j.Same j.Inv
  notDone : ∀ d d', AgreeJH J H d d' → ∀ f, ¬ j.Done d f → ¬ j.Done d' f
  notDoneSame : ∀ d d', j.Same d d' → ∀ f, ¬ j.Done d f → ¬ j.Done d' f
  fits : ∀ d d', AgreeJH J H d d' → ∀ k f n, j.Fits k f n d → j.Fits k f n d'
  fitsSame : ∀ d d', j.Same d d' → ∀ k f n, j.Fits k f n d → j.Fits k f n d'
  pre : ∀ d d', AgreeJH J H d d' → ∀ f xs, j.Pre f xs d → j.Pre f xs d'
  preSame : ∀ d d', j.Same d d' → ∀ f xs, j.Pre f xs d → j.Pre f xs d'
  sameWrite : j.SameWrite J H
  step : ∀ (G F : BitVec 64 → Prop) f xs m e m', j.Pre f xs m →
    (∀ p, G p → ¬ J p ∧ ¬ HeapAt H m p) → (∀ p, F p → ¬ J p ∧ ¬ HeapAt H m' p) →
    SinkRel j G m e → SinkRel j F m' (j.eff f xs m) →
    SinkRel j (fun p ↦ (G p ∧ ¬ NewHeap H m m' p) ∨ F p) m' (j.eff f xs e)

/-- No scratch lines: the sink neither reads nor regrows a worker's scratch. -/
def noLines : Nat → BitVec 64 × Nat := fun _ ↦ scratchEmpty

/-- The memory the runtime at `σ` could hand out in `d` (`RtMem` with no scratch lines: the runtime's or
unmapped) is among the bytes `Fresh` where the job's model places the blocks a call allocates. -/
abbrev RtFresh (j : SinkJob) (σ : RtState) (d : DataMem) : Prop :=
  RtFreshAt j.Fresh σ 0 noLines d

/-- The rows `xs` at RDX are off every block of the job's heap `H` (in `m`'s memory): a call writes a block of
its heap (the Merkle builder's flags) before it reads its rows. -/
def RowsOffHeap (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) (xs : List K) : Prop :=
  ∀ i < 8 * xs.length, ∀ b ∈ H m.dmem, ¬ InRange b.1 b.2 (off (reg m .rdx) i)

/-- **The sink's contract**, with `S` bytes of stack, for every state `σ` of the runtime `rt`: called on the
rows `xs` from row `first`, a block of `2^k` rows that fits and is not done, with `Inv` and `Pre`, the direction
flag clear and RSP `8` modulo `16`; with the job's bytes `J` and heap `H` (the ones `transform` hands the pool:
`TransformPre`, `JobSpec`) off its stack, none of the runtime's and apart from its GOT slots, the heap's blocks
live, and the rows off its stack, none of the runtime's, apart from its GOT slots, from `J` and from the heap's
blocks (`RowsOffHeap`; as `ClaimPre`, `OffRt` and `JobHeap` give the trampoline); and the memory the runtime
could hand out (`RtMem` with no scratch lines: the runtime's or unmapped) among the bytes `Fresh` where the
model places the blocks a call allocates; and the heap's blocks off its stack (`HeapOffStack`, as `HeapPre`
gives the trampoline); it either reaches a stop entry (a failed allocation's `handle_error`)
or returns to the runtime at some `σ'` (`RtAt`) that keeps every live block, has the job's heap there live, and
owns only what `σ` owned or was unmapped (it may allocate: the Merkle builder's `OnceLock`), with memory
`eff first xs` up to `Same` but for the pool's frame of a claim that calls the runtime (`RtFrame`: its stack, and
the runtime's and unmapped memory but for the blocks it allocated and keeps), and the callee-saved registers kept;
as the pool's `JobSpec` asks of a claim. The blocks it allocates and keeps are tracked: each block live after the
call and not before is made of memory the runtime owned or that was unmapped (`RtMem` with no scratch lines, as
`RtStep`'s last clause asks of a claim) and is in the job's heap after the call; and each block of the heap
after the call was in the heap before it or was not live before it: one the trampoline's `HeapPre` placed off
the runtime's state, or one the call allocated (as `JobHeap`'s `OffRt` after the claim needs); this is
`HeapOld` with no scratch lines, as the sink regrows no worker's scratch line; a sink that does needs HeapOld
at its own lines. The call drops no block from the heap (`HeapMono`). The call writes only the job's bytes
`J`, the blocks of the job's heap before or after it (the Merkle builder's flags' block, allocated by an
earlier call, gets each later flag) and its frame (`RtFrame`): the claim that calls the sink several times
in a row keeps every other byte. The hole is left alone (`HoleKept`: the sink's code writes only
mapped bytes, and its runtime calls map none of the hole), as the trampoline's post (`ClaimPost`) asks of the
claim that calls it. -/
def SinkSpec [Host] (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ σ k first xs, SpecOrStop sink.entry
    (fun m ↦ RtPre rt S σ m ∧ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧
      (reg m .rcx).toNat = xs.length ∧ KsAt m.dmem (reg m .rdx) xs ∧ j.Inv m.dmem ∧ j.Pre first xs m.dmem ∧
      ¬ j.Done m.dmem first ∧ j.Fits k first xs.length m.dmem ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ.own p ∧ GotApart p 1) ∧
      (∀ b ∈ H m.dmem, b ∈ σ.live) ∧
      OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
      GotApart (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ J (off (reg m .rdx) i)) ∧
      RowsOffHeap H m xs ∧ (∀ p, RtMem σ 0 noLines m.dmem p → j.Fresh p) ∧ HeapOffStack S H m)
    (fun m m' ↦ (∃ σ', (∃ d, j.Same d (j.eff first xs m.dmem) ∧
        SameOutside d m'.dmem (RtFrame S σ σ' 0 noLines noLines m)) ∧
      RtAt rt σ' m'.dmem ∧ KeepsLive σ σ' ∧ (∀ b ∈ H m'.dmem, b ∈ σ'.live) ∧
      (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
      (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ 0 noLines m.dmem p) ∧
      HeapOld H σ 0 noLines noLines m m' ∧ HeapMono H m m' ∧
      (∀ b ∈ σ'.live, b ∉ σ.live → b ∈ H m'.dmem) ∧
      SameOutside m.dmem m'.dmem (fun p ↦ J p ∨ (∃ b ∈ H m.dmem, InRange b.1 b.2 p) ∨
        (∃ b ∈ H m'.dmem, InRange b.1 b.2 p) ∨ RtFrame S σ σ' 0 noLines noLines m p)) ∧
        Saved m m' ∧ m'.df = false ∧ HoleKept m m')

/-! ### Admissible over blocks -/

/-- A claim of the dispatch that calls the sink: the blocks `start, …, stop - 1`, one after the other. -/
def claimEff (be : Nat → DataMem → DataMem) (c : Claim) (d : DataMem) : DataMem :=
  (List.range' c.start (c.stop - c.start)).foldl (fun d i ↦ be i d) d

/-- The machine's part of `SinkSpec`'s precondition at a call of the sink `sink` on the rows `xs` from row
`first`, with `S` bytes of stack, the runtime at `σ`, the job's bytes `J` and heap `H`: the arguments, the
stack and the runtime, without the job's model clauses (`Inv`, `Pre`, `Done`, `Fits`), which a call in a
concurrent dispatch meets in the model's state (`SinkCodeSteps.start`). -/
def SinkCallAt [Kraken.Labels] (rt : Runtime) (S : Nat) (sink : Sink) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (first : Nat) (xs : List K) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧
    (reg m .rcx).toNat = xs.length ∧ KsAt m.dmem (reg m .rdx) xs ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ.own p ∧ GotApart p 1) ∧
    (∀ b ∈ H m.dmem, b ∈ σ.live) ∧
    OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
    GotApart (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ J (off (reg m .rdx) i)) ∧
    RowsOffHeap H m xs ∧ HeapOffStack S H m

/-- The byte `q` is the job's: one of its bytes `J` or a byte of a block of its heap `H` read from `d`. -/
def JobByte (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (d : DataMem) (q : BitVec 64) :
    Prop :=
  J q ∨ ∃ b ∈ H d, InRange b.1 b.2 q

/-- **The sink's code realizes its claims' steps, call by call**: the sink-level form of the pool's
`CodeSteps`, from which the proof of the dispatching function (`transform`) builds `StepsRealized` for its
own trampoline, a claim's run being its blocks' sink calls between its own code on its rows. A claim `c`
of the dispatch's `n` tasks among `T` workers runs the steps `steps c`, which are its blocks' steps
`bsteps c i` one after the other; block `i`'s call hands the sink the rows `blk f` from row
`f = first + i * 2^k`. The job relates the machine's memory to the model's state by `Rep`, which reads only
the job's bytes (`JobByte`); `Bl c i` is the claim's local state at the start of block `i`; the sink's
call for block `i` from `m0` with the runtime at `σ` is cut into segments (`segs c i`), with boundaries
`At c i σ m0` and access sets `Rd`, `Wr`.

- `init`, `reads`, `final`: `Rep` holds of every memory in `Pre` with the first local states, survives
  any change outside the job's bytes that keeps mapped memory mapped (the dispatching function's own
  writes, the pool's), and gives the model's memory up to `Same` on the job's bytes;
- `split`, `bl0`, `flat`: the claim's steps are its blocks', its first block starts at `l0 c`, and the
  segments of a block's call run one after the other are the block's steps;
- `start`: a call of the sink for block `i` of claim `c` (`SinkCallAt`, the memory the runtime could
  hand out among the job's `Fresh` as `SinkSpec` has it, `RtFresh`), from memory that `Rep` relates to a state
  where the claim is at the start of block `i` and the model meets the sink's invariant and the
  block's `Pre`, not done and fitting, is at its boundary `0`;
- `rep`, `seg`, `stable`: as `CodeSteps`', the segment's accesses before its last atomic confined to
  `Rd` and `Wr` (`SegStepIn`: the prover's own code instruction by instruction, `step1In`, the
  functions with machine proofs it calls among it; `memcpy`, `memset`, `calloc` and `Once::call` one
  step each, within their contracts' regions), and the call's stack and rows unchanged by the others
  and the runtime in some state with the job's heap live that owns none of the call's stack, its rows
  or the job's bytes that it did not own before and could hand out only `Fresh` memory (`RtFresh`),
  every block the heap gained off the call's stack and rows;
- `wrIn`: the call writes only the job's bytes, its stack and return slot (`scratchRet`), and bytes of the
  job's `Fresh` that are not in a block of its heap in the model's state (`HeapAt`): the memory the runtime gives
  to the call. Three facts make this runtime part safe: `Fresh` holds no byte of `J`; `Fresh` is apart from the
  blocks that are live at the dispatch, so no other caller has them; and the condition excludes the live heap
  of the job, whose bytes `JobByte` holds. The confined walks' write sets grant the call's frame region, return slot included, though
  no walk stores there; absorb's edges write within `limF`. A walk whose write set is each edge's
  `writesWithin` limit, not its regions' writability, would narrow this to `scratch`;
- `excl`, `keep`: no data race on the job's bytes: two calls of concurrent claims at boundaries of one
  model state, a byte of the job's one may write the other may neither read nor write, but for the
  `Once` words `O`, and the access sets survive the others' steps;
- `atomicOnly`: no access set holds a byte of a word of `L` (in the boundary's memory): the call
  accesses those words only by the atomic instruction that ends a segment;
- `done`: at the last boundary the call returns to `m0`'s return address with RSP `8` above, the
  callee-saved registers kept and the direction flag clear, the runtime in some state with the job's heap
  live (`stable`'s notion: other claims' steps between the call's entry and its return may regrow their
  scratch lines and take the runtime's memory, so no relation to the entry's runtime state holds in a
  concurrent run), the claim's local state at the start of block `i + 1`. -/
structure SinkCodeSteps [Kraken.Labels] (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type} (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre : DataMem → Prop) (Same : DataMem → DataMem → Prop)
    (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop)
    (Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop) :
    Prop where
  init : ∀ d, Pre d → Rep d (d, l0)
  reads : ∀ M M' s, Rep M s → Kept M M' → (∀ q, JobByte J H M q → M'.get? q = M.get? q) → Rep M' s
  final : ∀ M s, Rep M s → ∃ d, Same d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q
  split : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bsteps c)
  bl0 : ∀ c, Bl c c.start (l0 c)
  flat : ∀ c i, (segs c i).flatten = bsteps c i
  start : ∀ c i σ m0 s, ClaimOf T n c → c.start ≤ i → i < c.stop →
    SinkCallAt rt S sink J H σ (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 →
    RtFresh j σ m0.dmem →
    Rep m0.dmem s → Bl c i (s.2 c) → j.Inv s.1 → j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 →
    ¬ j.Done s.1 (first + i * 2 ^ k) → j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1 →
    At c i σ m0 0 ⟨m0, sink.entry⟩ s
  rep : ∀ c i σ m0 b st s, At c i σ m0 b st s → Rep st.data.dmem s
  seg : ∀ c i σ m0 b st s, b < (segs c i).length → At c i σ m0 b st s →
    let s' := runSteps (((segs c i).getD b []).map (liftStep c)) s
    Eventually (SegStepIn exe rt (Rd c i σ m0 b s) (Wr c i σ m0 b s))
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < (segs c i).length ∧ AtomicAt exe (L st₁.data.dmem) st₁ ∧ step1 exe st₁ (At c i σ m0 (b + 1) · s')) ∨
        At c i σ m0 (b + 1) st₁ s') st
  wrIn : ∀ c i σ m0 b s q, Wr c i σ m0 b s q →
    JobByte J H s.1 q ∨ scratchRet m0 S q ∨ (j.Fresh q ∧ ¬ HeapAt H s.1 q)
  excl : ∀ c c' i i' σ σ' m0 m0' b b' st st' s q, Concurrent c c' →
    At c i σ m0 b st s → At c' i' σ' m0' b' st' s → Wr c i σ m0 b s q → JobByte J H s.1 q →
    ¬ InWords O q → ¬ Rd c' i' σ' m0' b' s q ∧ ¬ Wr c' i' σ' m0' b' s q
  atomicOnly : ∀ c i σ m0 b st s q, At c i σ m0 b st s → Rd c i σ m0 b s q ∨ Wr c i σ m0 b s q →
    ¬ InWords (L st.data.dmem) q
  keep : ∀ c i σ m0 b st s s' q, At c i σ m0 b st s → OtherStep T n steps c s s' →
    (Rd c i σ m0 b s q → Rd c i σ m0 b s' q) ∧ (Wr c i σ m0 b s q → Wr c i σ m0 b s' q)
  stable : ∀ c i σ m0 b st s s' M', At c i σ m0 b st s → OtherStep T n steps c s s' → Rep M' s' →
    Kept st.data.dmem M' →
    (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ JobByte J H st.data.dmem q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H st.data.dmem ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q)) →
    At c i σ m0 b ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ c i σ m0 st s, At c i σ m0 (segs c i).length st s →
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧ st.data.df = false ∧
    Bl c (i + 1) (s.2 c) ∧ ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ H st.data.dmem, b ∈ σ'.live

/-- **The sink's code, in the laid out program `exe`, realizes its claims' steps** (`SinkCodeSteps`, for some
representation, block starts, access sets, segments and boundaries). -/
def SinkStepsRealized [Kraken.Labels] (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type} (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (l0 : Claim → Loc) (Pre : DataMem → Prop) (Same : DataMem → DataMem → Prop) : Prop :=
  ∃ bsteps Rep Bl Rd Wr segs At, SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre
    Same Rep Bl Rd Wr segs At

/-- **The sink's calls are admissible for the pool's contract** (`DrainSpec`'s inputs), with claims of blocks
`be i`: up to `Same` a renaming of the blocks they allocate (`UpToBlocks`, those blocks `B` in the job's heap
`H`), confined to footprints (`ConfinedB`) within the job's bytes `J` that write none of the regions `rs` and to
the blocks they allocate, the sink's invariant `Inv`
framed by them (`InvFrame`), `Inv` and each claim's readiness `Ready` kept by `Same` (`InvSame`, `ReadySame`) and by
any change to the memory the dispatch leaves unstated, `Free` (`FreeFrame`: the workers' scratches the transform's
dispatch passes the pool; the Merkle sink's `Same`, `MerkleSame`, is taken with that same `Free`), the job's
bytes `J` off the runtime's memory, its GOT slots and the `T` workers' scratches `sc` (`OffRt`, as `drain`'s
precondition asks), and
either race-free with commuting concurrent claims, each claim's readiness
`Ready` framed by the others (`ReadyFrame`), or linearizable from `Pre` with claim-local state
(`ProverAsm.Runtime.Linearizable`), each claim's readiness and `Inv` kept by the steps of the dispatch's `n`
tasks' claims in the states a run invariant covers (`ReadySteps`), its claims synchronizing through atomic
accesses to the aligned words `L` (and `Once` words `O`), and the sink's code realizing those steps call by
call (`SinkStepsRealized`: in the laid out program `exe`, the sink `sink` of job `j`, with `Ss` bytes of
stack, on block `i` handed the rows `blk (first + i * 2^k)`), from which the dispatching function's proof
builds `drain`'s `StepsRealized`, and `Inv` framed by the footprints and the blocks the claims allocate
(`InvFrameB`). The race-free route allocates no block (`B` empty): `drain`'s race-free
contract takes `Confined`. -/
def SinkAdmissible [Kraken.Labels] (exe : Executable) (rt : Runtime) (Ss : Nat) (sink : Sink) (j : SinkJob)
    (first k : Nat)
    (blk : Nat → List K) (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64)
    (be : Nat → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) (rs : List (BitVec 64 × Nat)) (n : Nat) :
    Prop :=
  ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop),
    UpToBlocks (claimEff be) Same B P ∧ ConfinedB (claimEff be) W R B cell ∧
    (∀ d p, B d p → ∃ b ∈ H d, InRange b.1 b.2 p) ∧ InvFrame Inv W ∧
    InvSame Same Inv ∧ ReadySame Same Ready ∧ FreeFrame (claimEff be) Inv Ready Free ∧
    (∀ p, J p → OffRt σ T sc.tbs sc.off sc.lines p) ∧
    (∀ c p, W c p → J p ∧ ¬ InRegions rs p) ∧
    ((∃ A, (∀ d p, ¬ B d p) ∧ RaceFree W R A ∧ AtomicWords A ∧ CommuteUpTo Same (claimEff be) ∧
        ReadyFrame Ready W) ∨
      ∃ (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
        (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)),
        Linearizable Pre Same steps l0 (claimEff be) T ∧ ReadySteps Pre Inv l0 Ready steps n ∧ InvFrameB Inv W B ∧
          (∀ d, AlignedWords (L d)) ∧ AlignedWords O ∧
          SinkStepsRealized exe rt Ss sink j J H T n first k blk L O steps l0 Pre Same)

/-! ## `AdditiveNttF64::transform` -/

/-- `rows` rows from `first`, cut into blocks of `2^k` rows, in some order: aligned blocks that cover each row
once. -/
def Blocks (first rows k : Nat) (bs : List Nat) : Prop :=
  bs.Perm ((List.range (rows / 2 ^ k)).map fun i ↦ first + i * 2 ^ k) ∧ rows % 2 ^ k = 0

/-- The finished rows of the block from row `b` of `2^k` rows, `numNtts` words a row. -/
def blockRows (N start numNtts k : Nat) (lane : Nat → Array K) (b : Nat) : List K :=
  (List.range (2 ^ k * numNtts)).map fun i ↦ codewordAt N start lane (b + i / numNtts) (i % numNtts)

/-- The sink's calls on the blocks `bs` of `2^k` rows, each handed its finished rows, in order. -/
def sinkRun (eff : Nat → List K → DataMem → DataMem) (N start numNtts k : Nat) (lane : Nat → Array K) :
    List Nat → DataMem → DataMem
  | [], d => d
  | b :: bs, d => sinkRun eff N start numNtts k lane bs (eff b (blockRows N start numNtts k lane b) d)

/-- `transform`'s arguments for a lane-major message: the table's dimension `N`; the window at `win` over its
words at `w`, `numNtts` a row from row `firstRow`, `windowRows` rows; `start`; the source at `src`, the message
`msg` at `msgPtr`, `nLanes` lanes; the sink. -/
structure TransformArgs where
  N : Nat
  win : BitVec 64
  w : BitVec 64
  numNtts : Nat
  firstRow : Nat
  windowRows : Nat
  start : Nat
  src : BitVec 64
  msgPtr : BitVec 64
  msg : List K
  nLanes : Nat
  sink : Sink

/-- The lanes' messages of the encode: `laneMsg` of the message. -/
def TransformArgs.lane (a : TransformArgs) : Nat → Array K :=
  laneMsg a.msg a.nLanes a.numNtts (2 ^ (a.N - a.start))

/-- The regions of `transform`'s arguments: the result, the window, its words, the source, the message, and the
table at `ntt` with its buffers. -/
def TransformArgs.regions (a : TransformArgs) (res ntt ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(res, 48), (a.win, windowBytes), (a.w, 8 * (a.windowRows * a.numNtts)), (a.src, 32),
    (a.msgPtr, 8 * a.msg.length)] ++ nttRegions ntt ev tb a.N

/-- The block size, as a log, `transform` hands the sink on a pool of `T` threads: the plan's (`chosenLog`). -/
def TransformArgs.blockLog (a : TransformArgs) (T : Nat) : Nat := chosenLog T a.N a.numNtts a.start

/-- A claim on blocks `start, …, stop - 1` of `2^k` rows of the window is ready for the sink: each block is not
done, fits and has its `Pre` for its finished rows (the pool's per-claim `Ready`). -/
def TransformArgs.claimReady (a : TransformArgs) (j : SinkJob) (k : Nat) (c : Claim) (d : DataMem) : Prop :=
  ∀ i, c.start ≤ i → i < c.stop →
    ¬ j.Done d (a.firstRow + i * 2 ^ k) ∧ j.Fits k (a.firstRow + i * 2 ^ k) (2 ^ k * a.numNtts) d ∧
      j.Pre (a.firstRow + i * 2 ^ k) (blockRows a.N a.start a.numNtts k a.lane (a.firstRow + i * 2 ^ k)) d

/-- The sink's effect on block `i` of `2^k` rows of the window, handed its finished rows. -/
def TransformArgs.blockEff (a : TransformArgs) (j : SinkJob) (k i : Nat) : DataMem → DataMem :=
  j.eff (a.firstRow + i * 2 ^ k) (blockRows a.N a.start a.numNtts k a.lane (a.firstRow + i * 2 ^ k))

/-- **What `transform` writes outside its frame and the runtime's memory**, called from `m` on the arguments `a`
with the workers' scratches `sc`: the result's 48 bytes at RDI, the window's words, the source's 32 bytes, and
the dispatcher's `IN_TASK` byte (in its thread-local block `sc.tbs 0`), which the dispatches set and clear. -/
def transformWrites [Kraken.Labels] (m : MachineData) (a : TransformArgs) (sc : Scratches) :
    List (BitVec 64 × Nat) :=
  [(reg m .rdi, 48), (a.w, 8 * (a.windowRows * a.numNtts)), (a.src, 32), (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]

/-- `transform`'s entry state, with `S` bytes of stack, the direction flag clear and RSP `8` modulo `16` (the
System V ABI's entry, which `drain` needs): the runtime at `σ`, the pool set up with the workers'
scratches `sc` (`PoolReady`); the result's 48 bytes at RDI; the table of `standard(N)` at RSI; the window at RDX over
`windowRows` rows, aligned, inside the domain: the whole domain, `2^N` rows, or half of it when the plan
rebuilds from the lanes (`RebuildsFromLanes`, with the pool's `T` threads), as the callers pass it
(`encode_interleaved_with` the whole domain; `encode_lane_major` the whole domain, or its halves when it keeps
nothing and the plan rebuilds from the lanes); `start ≥ 1` in RCX; at R8
the source `Lanes` (tag `3`) of the message, `0 < nLanes ≤ numNtts`, `2^(N - start)` words a lane; the sink's
environment in R9 and its vtable in the first stack word, its `call` slot the trampoline (`VtableSlotAt`);
`twiddle`'s tables (`run_layers`' closures call it); the vtables of the jobs it publishes (`transformVtables`).
The sink's job is ready for the window (`SinkJob.Ready`, each block handed its finished rows), takes each block
of the plan's size `blockLog T` (`Fits`), its bytes `J` are apart from the stack (`scratchRet`, which holds
`transform`'s frame: the epilogue's and the plan's writes there) and from what `transform` writes outside its frame
(`transformWrites`): the result, the window's words (the rows `transform` hands the sink there), the source and
the dispatcher's `IN_TASK` byte; `J` is mapped (the sink's calls read and write it), and its calls on blocks of that
size are admissible (`SinkAdmissible`, its writes apart from the arguments, the tables and the scratch, its
thread-local memory `Free` the workers' scratch cells alone, not their lines: an old line is the runtime's
memory, and a line a claim regrows, or a block a claim allocates and keeps (even at an old line's address),
is framed by the dispatch's `NewLive`, so it is the sink's effect's).
`defer_deep`, the second stack word in the Rust, is constant-folded to `true` (both callers, `encode_lane_major`
and `encode_interleaved_with`, pass `true` where `REBUILD_OVER_STORE`; the call sites store only `(%rsp)` and
the code reads only entry RSP `+ 8`). No thread has panicked, and the counter is apart from what the call and
the sink write and from the tables, which `run_layers`' closures read during the dispatch (`PanicFree`); the
tables and the counter are none of the runtime's or the pool's (`RodataSafe`).
The dispatches `transform` inlines (the transpose's, the gathered passes', the deep pass's, the hand-over's)
need `InlineDispatchPre` of the vtables `transformVtables`, and their bytes (`inlineDispatchRegions`) are among
the regions. The transpose's closure reaches the workers' `SCRATCH` through `__tls_get_addr` on `SCRATCH`'s
`tls_index` (`TlsIndexAt`, among the regions and none of the runtime's or the pool's) and adds `SCRATCH@DTPOFF`,
which is `sc.off` (`ScratchDtpoff`); it registers `SCRATCH`'s destructor through `__cxa_thread_atexit_impl`,
which is linked (`CxaThreadAtexitLinked`).
The stack argument's word at entry RSP `+ 8` is among the regions too (the list's head): directive 843
(`movq 624(%rsp), %r13`) reads the sink's vtable there after the source's writes (directives 428, 467 and
857), the passes' writes to the window and the dispatches' and `replicate`'s writes to the runtime's, the
pool's and the scratches' memory. No other stack word is read: the code addresses no other offset at or
above `624(%rsp)` and takes no address there.
The bytes a dispatch reads (`DispatchReads`, `GLOBAL_PANIC_COUNT` among them) are apart from what the call and
the sink write (`SharedApart`, the sink's bytes `J`). `J` may hold the statics' padding, `TOPOLOGY + 20` to `+ 23`
and `POOL + 12` to `+ 15` (the pinned assembly's `.size … TOPOLOGY, 24` and `.size … POOL, 16`): no dispatch
reads those bytes. The regions, the tables among them, are apart, off the
stack and none of the runtime's. The job's heap `H` (the blocks the sink's claims keep, read from memory) reads
only `J` and its blocks (`HeapReads`), and is live and off the runtime's state and the stack (`HeapPre`), as the
pool's `JobSpec` takes them; which blocks it lists does not depend on what `transform` writes (`HeapIgnores`,
`transformWrites`). The stack's `S` bytes and the return address are off every live heap block
(`StackOffLive`): the sink's calls in the dispatches run on stacks inside them, so the heap's blocks, which are
live, are off those calls' stacks. The heap's blocks hold no byte of the pool's memory (`PoolMem`): the pool's own
blocks are live (`PoolLive`), and a dispatch writes them, so a heap block must be none of them. The memory the
runtime could hand out at the entry, the workers' scratch lines
among it (`RtMem`), is among the sink's `Fresh`: every runtime state of the dispatch hands out only memory
the runtime owned at the entry, memory unmapped there, or a scratch line, so each sink call gets
`SinkSpec`'s `Fresh` clause from this one. A row is at most `4096` words, the transpose's tile
(`transpose_lane_major`'s `assert!(row_words <= TILE_WORDS)`, which the transpose reaches when the plan does not
read the lanes); `commit` passes at most `2^INITIAL_FOLDING_FACTOR = 64`. -/
def TransformPre [Kraken.Labels] (exe : Executable) (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) :
    Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ j.Ready a.firstRow a.windowRows k blk m.dmem ∧
  (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, InRegions (transformWrites m a sc) p → ¬ J p) ∧
  (∀ i < a.windowRows / 2 ^ k, j.Fits k (a.firstRow + i * 2 ^ k) (2 ^ k * a.numNtts) m.dmem) ∧
  TablesAt m S transformTables ∧ VtablesAt m.dmem transformVtables ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N ∧
    reg m .rdx = a.win ∧ WindowAt m.dmem a.win a.w (a.windowRows * a.numNtts) a.numNtts a.firstRow ∧
    (reg m .rcx).toNat = a.start ∧ 1 ≤ a.start ∧ a.start ≤ a.N ∧ a.N ≤ 63 ∧
    (a.windowRows = 2 ^ a.N ∨ a.windowRows = 2 ^ (a.N - 1) ∧ RebuildsFromLanes T a.N a.numNtts a.start) ∧
    a.firstRow % a.windowRows = 0 ∧
    a.firstRow + a.windowRows ≤ 2 ^ a.N ∧
    reg m .r8 = a.src ∧ UsizeAt m.dmem a.src 3 ∧ UsizeAt m.dmem (off a.src 8) a.msgPtr.toNat ∧
    UsizeAt m.dmem (off a.src 16) a.msg.length ∧ UsizeAt m.dmem (off a.src 24) a.nLanes ∧
    KsAt m.dmem a.msgPtr a.msg ∧ a.msg.length = a.nLanes * 2 ^ (a.N - a.start) ∧ 0 < a.nLanes ∧
    a.nLanes ≤ a.numNtts ∧
    reg m .r9 = a.sink.data ∧ a.sink.data ≠ 0 ∧ Mapped m.dmem (off (rspOf m) 8) 8 ∧
    stackArg m 1 = a.sink.vtable.toNat ∧
    VtableSlotAt m.dmem a.sink.vtable vtableCall a.sink.entry ∧
    Mapped m.dmem (reg m .rdi) 48 ∧
    Regions σ m S ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      tableRegions transformTables ++ (inlineDispatchRegions sc transformVtables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]))) ∧
    ScratchPre T sc ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      tableRegions transformTables ++ (inlineDispatchRegions sc transformVtables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]))) ∧
    PanicFree S ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      tableRegions transformTables ++ (inlineDispatchRegions sc transformVtables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel])) ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions transformTables ++ [(TranscriptTier.panicCountAddr, 8)] ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]) ∧
    InlineDispatchPre S σ T pool wp sc transformVtables m ∧ TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧
    ScratchDtpoff sc.off ∧ CxaThreadAtexitLinked ∧
    SharedApart σ S pool wp T cell sc ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      tableRegions transformTables ++ (inlineDispatchRegions sc transformVtables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]))) m ∧
    (∀ p, DispatchReads pool wp T cell m.dmem p → ¬ J p) ∧
    SinkAdmissible exe rt Ss a.sink j a.firstRow k blk σ T sc cell (a.blockEff j k) j.Same
      (j.Ready a.firstRow a.windowRows k blk) j.Inv J H (a.claimReady j k)
      (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)
      (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T)
      (a.windowRows / 2 ^ k) ∧
    HeapReads J H ∧ HeapPre S σ T sc.tbs sc.off sc.lines H m ∧
    HeapIgnores H (InRegions (transformWrites m a sc)) ∧ StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ p, J p → (m.dmem.get? p).isSome) ∧
    (∀ i < 8 * (a.windowRows * a.numNtts), ∀ b ∈ H m.dmem, ¬ InRange b.1 b.2 (off a.w i)) ∧
    (∀ b ∈ H m.dmem, ∀ p, InRange b.1 b.2 p → ¬ PoolMem pool wp T m.dmem p) ∧
    (∀ p, RtMem σ T sc.lines m.dmem p → j.Fresh p) ∧ a.numNtts ≤ 4096

/-- `transform`'s return, its result `(Plan, bool)` at RDI: the plan's `log_d`, `num_ntts`, `start`,
`deep_start`, `max_g` at `0` to `32`, with `start ≤ deep_start ≤ N` (the thread count chooses `deep_start` and
`max_g`); the defer flag at `40`, set only if the deep pass runs and is deferred (`0 < deep_start < N`), and
always set on a window of half the domain (`windowRows < 2^N`); the
window holding the codeword's rows, or, deferred, their state before the layers from `deep_start`
(`beforeDeepAt`); the sink called once on each block of `2^k` finished rows of the codeword (`k` the plan's
`blockLog T`), in some order, and memory those calls' effects up to `Same`, but for what code that dispatches
may write (`DispatchPostAt`, the workers' scratches ending with `lines'`) and what `transform` writes outside its
frame (`transformWrites`, the list `TransformPre` keeps `J` off): the result, the window, the source's 32 bytes
at R8 (`a.src`: `Source` is moved into `transform` by value, a copy the caller makes and
passes by address, and the code writes it: directive 428 its tag `1`, `InPlace`, after the transpose,
directive 469 its tag `0`, `Replicas`, as the first gathered pass takes it, and directives 857 to 859 the
source `replicate` leaves, the tag and the words from `8`) and the dispatcher's `IN_TASK` byte, which the last
dispatch leaves clear (`0`, as `for_each_chunk` asserts at the next); the
job's heap `H` in place there (`JobHeap` at `lines'`, as the drain's post states it: live, none of the runtime's
and no byte of a worker's scratch, so no block the sink's calls allocated and keep is a new scratch line, whose
bytes the dispatch's frame does not keep); the pool, `TOPOLOGY` and the `WORKER_ID` word at `cell` ready for
the next dispatch (`DispatchRt`: `commit_keeping` calls `transform` once a window).

On a window of half the domain, `commit_keeping` keeps nothing, and it needs the flag set there: a `transform`
that did not defer would leave it keeping `Codeword::Whole` over half a domain. The Rust always defers on such a
window. The window rebuilds from the lanes (`TransformPre`), so the plan fuses rows; a lane-major source is
`Replicas` once the gathered passes (`take`) or the transpose and `replicate` have run; and `defer_deep` is
`true`. -/
def TransformPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : TransformArgs) (j : SinkJob) (H : DataMem → List (BitVec 64 × Nat)) (m m' : MachineData) :
    Prop :=
  let res := reg m .rdi
  let k := a.blockLog T
  ∃ σ' lines', ∃ deferred : Bool, ∃ deep maxG bs d, Blocks a.firstRow a.windowRows k bs ∧
    j.Same d (sinkRun j.eff a.N a.start a.numNtts k a.lane bs m.dmem) ∧
    DispatchPostAt rt S σ σ' pool wp cell T sc
      (InRegions (transformWrites m a sc)) d lines' m m' ∧
    WordAt m'.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧
    JobHeap σ' T sc.tbs sc.off lines' H m'.dmem ∧ UsizeAt m'.dmem res a.N ∧ UsizeAt m'.dmem (off res 8) a.numNtts ∧ UsizeAt m'.dmem (off res 16) a.start ∧
    UsizeAt m'.dmem (off res 24) deep ∧ UsizeAt m'.dmem (off res 32) maxG ∧ a.start ≤ deep ∧ deep ≤ a.N ∧
    BytesAt m'.dmem (off res 40) [if deferred = true then 1 else 0] ∧
    (deferred = true → 0 < deep ∧ deep < a.N) ∧ (a.windowRows < 2 ^ a.N → deferred = true) ∧
    ∀ r < a.windowRows, ∀ l < a.numNtts,
      BytesAt m'.dmem (off a.w (8 * (r * a.numNtts + l)))
        (if deferred = true then beforeDeepAt a.N a.start deep a.lane (a.firstRow + r) l
          else codewordAt a.N a.start a.lane (a.firstRow + r) l).toBytes

/-- **`transform`'s stack fits its sink's**, `S` bytes for `transform` and `Ss` for the sink: below `transform`'s
entry RSP, the dispatch kit's frame (`624` bytes of `transform`'s frame and the `16` below them where the kit's
frame starts, `Ntt.Transform.Sites.kfsz = 640`); the return address of `drain`'s call and `drain`'s frame
(`8 + drainFrame`, `DispKit`'s `KitAt.sd`); then a claim's trampoline, whose sink call takes `160` bytes above the
sink's stack in `DeepPass::in_place`'s closure (`DeepInPlaceSpec`, the most of the three jobs that call the sink:
`hand_over`'s closure takes `32`, `HandOverSpec`). -/
def TransformFits (S Ss : Nat) : Prop := Ss + 160 + (8 + drainFrame) + 640 ≤ S

/-- **`transform`'s contract**, for a lane-major message and a sink, on a pool of `T` threads whose dispatcher's
`WORKER_ID` is at `cell`, its block of thread-local storage at `tb` and `SCRATCH` at its `@DTPOFF` `off`: for a sink
that meets its contract (with `Ss` bytes of stack, the job's bytes `J` and heap `H`) and whose calls keep its
invariant, its done blocks and the other aligned blocks' fit and `Pre` (`SinkJob.Steps`), and whose calls compose
(`SinkJob.Composes`), the bytes `Fresh` where its model places the blocks it allocates apart from the window's
words, which a claim hands the sink and its effect must keep, and with a stack that fits the sink's
(`TransformFits`). The window's words are a live block of the
caller's (`commit_keeping`'s window buffer, one of the blocks it holds), never memory the runtime could hand
out, so a `Fresh` of that memory alone (`TransformPre`) can avoid them. Among `transform`'s
obligations toward the sink's contract: each call hands the sink its block's finished rows (its `Pre`), in the
window or the calling worker's scratch line, off the calling worker's stack, none of the runtime's, apart from
its GOT slots and from `J` (`SinkSpec`'s rows clauses); the pool's trampoline gives the stack, `J` and `H`
clauses from its own (`ClaimPre`, `OffRt`, `JobHeap`). -/
def TransformSpec [Host] (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off →
    SinkSpec rt Ss a.sink j J H →
    j.Steps → j.Composes J H → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
    TransformFits S Ss →
    SpecOrStop (Kraken.label! transformLabel) (TransformPre Host.exe rt S Ss σ T pool wp cell sc a j J H)
      (TransformPost rt S σ T pool wp cell sc a j H)

/-! ## `AdditiveNttF64::rows` -/

/-- The regions of `rows`'s arguments: the result, the codeword and its buffer, the message, the positions, the
table. -/
def rowsRegions (m : MachineData) (msgLen nPos : Nat) (ev tb : BitVec 64) (N : Nat) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 24), (reg m .rdx, codewordBytes), (reg m .rcx, 8 * msgLen), (reg m .r9, 8 * nPos)] ++
    (CodewordBuf m.dmem (reg m .rdx)).toList ++ nttRegions (reg m .rsi) ev tb N

/-- `rows`'s entry state, with `S` bytes of stack, the direction flag clear and RSP `8` modulo `16` (the System V
ABI's entry, which `drain` needs): the runtime at `σ`, the pool set up with the workers' scratches
`sc`; the result's 24 bytes at RDI; the table of `standard(N)` at RSI; at RDX the codeword of an encode on `2^N` positions
from `start`, `numNtts` lanes a row, of the lanes' messages `lane`; the lane-major message `msg` at RCX, R8; the
sorted positions, below `2^N` and at least one, at R9 and the first stack word; `twiddle`'s tables, apart from
the regions; the vtables of the jobs it publishes (`rowsVtables`). No thread has panicked, and the counter is
apart from what the call writes and from the tables, which `run_layers`' closures read during the dispatch
(`PanicFree`); the tables and the counter are none of the runtime's or the
pool's (`RodataSafe`); the pool's memory and the statics a dispatch reads are apart from what the call writes
(`SharedApart`). -/
def RowsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (N start numNtts : Nat) (lane : Nat → Array K) (msg : List K)
    (positions : List Nat) (m : MachineData) : Prop :=
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb N ∧
    CodewordAt m.dmem (reg m .rdx) N start numNtts lane msg ∧
    (reg m .r8).toNat = msg.length ∧ KsAt m.dmem (reg m .rcx) msg ∧
    stackArg m 1 = positions.length ∧ 0 < positions.length ∧
    (∀ i (h : i < positions.length), UsizeAt m.dmem (off (reg m .r9) (8 * i)) positions[i]) ∧
    positions.Pairwise (· ≤ ·) ∧ (∀ q ∈ positions, q < 2 ^ N) ∧ 0 < numNtts ∧ N ≤ 63 ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ Mapped m.dmem (off (rspOf m) 8) 8 ∧ TablesAt m S runLayersTables ∧
    VtablesAt m.dmem rowsVtables ∧
    RodataSafe σ pool wp T m.dmem (tableRegions runLayersTables ++ [(TranscriptTier.panicCountAddr, 8)]) ∧
    Regions σ m S (rowsRegions m msg.length positions.length ev tb N ++ tableRegions runLayersTables) ∧
    ScratchPre T sc (rowsRegions m msg.length positions.length ev tb N ++ tableRegions runLayersTables) ∧
    PanicFree S (rowsRegions m msg.length positions.length ev tb N ++ tableRegions runLayersTables ++
      sc.regions T) m ∧
    SharedApart σ S pool wp T cell sc (rowsRegions m msg.length positions.length ev tb N ++
      tableRegions runLayersTables) m

/-- `rows`'s return: at the result a `Vec<F64>` in a fresh heap block holding, for each position in order, its
row's `numNtts` lanes of the codeword (`FreshD`: a codeword kept as nothing is rebuilt by a dispatch before the
result is allocated); memory changed only in the result and what code that dispatches may write; the pool ready
for the next dispatch (`DispatchRt`). -/
def RowsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (N start numNtts : Nat) (lane : Nat → Array K) (positions : List Nat) (m m' : MachineData) : Prop :=
  let out := positions.flatMap fun q ↦ (List.range numNtts).map fun l ↦ codewordAt N start lane q l
  ∃ σ' ptr cap, DispatchPost rt S σ σ' pool wp cell T sc (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange ptr (8 * cap) p)
      m.dmem m m' ∧
    VecKAt m'.dmem (reg m .rdi) ptr out ∧ UsizeAt m'.dmem (reg m .rdi) cap ∧
    FreshD S σ σ' T sc.lines m m' ptr (8 * cap)

/-- **`rows`'s contract**, on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its block of thread-local
storage at `tb` and `SCRATCH` at its `@DTPOFF` `off`. -/
def RowsSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) N start numNtts lane msg positions, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! rowsLabel) (RowsPre rt S σ T pool wp cell sc N start numNtts lane msg positions)
      (RowsPost rt S σ T pool wp cell sc N start numNtts lane positions)

/-! ## The inlined steps: `whir::commit_keeping` and `pcs::ood::ood_sample` -/

/-- **A fragment's contract**: from `start`, in any state `m` satisfying `P`, the machine inevitably reaches
`stop` in a state `m'` with `Q m m'`, or a stop entry. -/
def FragmentOrStop [Host] (start stop : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = stop ∧ Q m st.data) ∨ AtStop st) ⟨m, start⟩

/-- The registers live at a fragment's `stop`, each with its value as a function of the state at `start`. -/
abbrev LiveRegs := List (Reg64 × (MachineData → BitVec 64))

/-- The live registers hold their values at `stop`. -/
def RegsAt (regs : LiveRegs) (m m' : MachineData) : Prop := ∀ r ∈ regs, reg m' r.1 = r.2 m

/-- The live-out slots of a fragment's frame: each an address, a byte count and the number it holds at `stop`,
little-endian, as a function of the state at `start`. -/
abbrev LiveSlots := MachineData → List (BitVec 64 × Nat × Nat)

/-- The live-out slots hold their numbers at `stop`: the memory analogue of `RegsAt`. -/
def SlotsAt (slots : List (BitVec 64 × Nat × Nat)) (d : DataMem) : Prop :=
  ∀ s ∈ slots, ProverAsm.Runtime.WordAt d s.1 s.2.1 s.2.2

/-- **The enclosing function's frame at a fragment's start**: the `size` bytes from RSP (the frame the
function's prologue allocated, its slots the fragment reads and writes) are data memory, do not wrap, and
with the 8 bytes below RSP (where each callee's return address goes) are none of the runtime's and in no
worker's scratch; the pool's memory and the statics a dispatch reads are off the `S` bytes of stack its callees
may write and the return address, none of the runtime's, and apart from the frame and the regions `rs` the
fragment writes, and `TOPOLOGY`'s 20 bytes (which `num_threads()` reads, after the fragment's first calls) do
not wrap (`SharedApart`); the frame holds no byte of the runtime's GOT slots (`GotApart`, which the callees'
`Regions` ask of the frame's slots they are given); the `S` bytes of stack below RSP and the return address are
in no worker's scratch (a callee writes them, and the pool's next dispatch reads the scratches, `PoolReady`; stated
by byte, as a line of capacity `0` holds none and its pointer is not stated); the frame with the return slot is off every live heap block (`StackOffLive`: a block the fragment
writes, such as a `Vec`'s buffer it appends to, does not alias the frame's slots). -/
def FragmentFrame [Kraken.Labels] (σ : RtState) (pool wp cell : BitVec 64) (T : Nat) (sc : Scratches)
    (S size : Nat) (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let f := rspOf m - BitVec.ofNat 64 8
  8 ≤ (rspOf m).toNat ∧ NoWrap (rspOf m) size ∧ Mapped m.dmem (rspOf m) size ∧
    (∀ i < size + 8, ¬ σ.own (off f i) ∧ ¬ InRegions (sc.regions T) (off f i)) ∧
    SharedApart σ S pool wp T cell sc ((f, size + 8) :: rs) m ∧
    GotApart f (size + 8) ∧ (∀ p, scratchRet m S p → ¬ InRegions (sc.regions T) p) ∧ StackOffLive σ f (size + 8)

/-- Where `commit_keeping`'s arguments and result are in the inlining function's state at the fragment's start:
the message's address and word count, `log_n`, `log_inv_rate`, and the result's fields, the commitment's root
and `ProverData`'s table, codeword, `row_words` and tree; the enclosing frame's slots the fragment clobbers
(`frame`); the registers live at `stop` with their values (`regs`); the frame's slots the fragment writes
that the code after it reads, with their values (`slots`); what the fragment reads of the state before it
beyond its arguments (`liveIn`: registers and frame words the enclosing function set); and the enclosing frame's
size from RSP (`frameBytes`). `proveCommitLoc` is `prove_execution`'s. -/
structure CommitLoc where
  msg : MachineData → BitVec 64
  msgLen : MachineData → Nat
  logN : MachineData → Nat
  rate : MachineData → Nat
  root : MachineData → BitVec 64
  ntt : MachineData → BitVec 64
  codeword : MachineData → BitVec 64
  rowWords : MachineData → BitVec 64
  tree : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs
  slots : LiveSlots
  liveIn : MachineData → Prop
  frameBytes : Nat

/-- The leaves' row width of a commitment of `nLanes` lanes: whole groups of eight lanes, at most `64`. -/
def rowWordsOf (nLanes : Nat) : Nat := min ((nLanes + 7) / 8 * 8) 64

/-- The committed word of the stack `msg` of `2^logN` words, at the rate `2^-ρ`: `stackWordFast`. -/
def committedWord (logN ρ : Nat) (msg : List K) : Word := stackWordFast logN ρ msg.toArray

/-- The result fields of `commit_keeping`. -/
def CommitLoc.results (loc : CommitLoc) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(loc.root m, 32), (loc.ntt m, nttBytes), (loc.codeword m, codewordBytes), (loc.rowWords m, 8),
    (loc.tree m, cutTreeBytes)]

/-- `commit_keeping`'s entry state, inlined: with `S` bytes of stack, the direction flag clear and RSP `0` modulo
`16` (the inlining function's body, which calls its callees at that RSP, so each enters at `8` modulo `16` as
`drain` needs); the enclosing frame (`FragmentFrame`, of `loc.frameBytes` bytes, apart from the runtime's GOT
slots, with the pool's memory and the statics a dispatch reads apart from it, the message, the result's fields,
the tables, the vtables, the round constants and the frame's slots); the runtime at `σ`, the pool set up with the workers' scratches `sc`; the message `msg` of
`nLanes` whole lane blocks of `2^(logN - 6)` words, `1 ≤ nLanes ≤ 64`, `6 < logN`, `1 ≤ ρ`,
`logN - 6 + ρ ≤ 57`; the result's fields mapped; the frame's slots mapped and apart from the message
and the result's fields; the live-ins; `twiddle`'s tables; the vtables of the sink it hands to `transform` and of
the jobs `transform` publishes (`commitVtables`, `transformVtables`); the `call_mut` slot of the vtable of the closure
that initializes the Merkle builder's flags, which `absorb` hands to `Once::call` (`ClaimOnceVtableAt`); the round
constants, which `keccak_f` reads when the fragment hashes the tree (`RcAt`); no thread has panicked
(`PanicFree`); the tables, the vtables
(`vtableRegions`, read after the fragment's first allocations), the round constants, the `call_mut` slot
(`claimOnceSlot`, in `.data.rel.ro`) and the counter none of the runtime's or the pool's (`RodataSafe`); what the
dispatches `transform` inlines need (`InlineDispatchPre` of `transformVtables`: `transform` is called inline,
`TransformPre` asks it); `SCRATCH`'s `tls_index` (`TlsIndexAt`, none of the runtime's or the pool's) and `@DTPOFF`
(`ScratchDtpoff`), which `transform`'s transpose reaches, and
`__cxa_thread_atexit_impl` linked (`CxaThreadAtexitLinked`). The message, the fields, the tables, the vtables, the
round constants, the `call_mut` slot, `IN_TASK`'s byte and the `tls_index`es are apart, off the stack, none of the
runtime's.
The stack's `S` bytes below RSP and the return address are off every live heap block (`StackOffLive`, as
`FragmentFrame` states it of the frame): `transform`, called inline, asks it of its own stack. No byte of the hole `[2^62, 2^63)` is data memory (`HoleUnmapped`: the Merkle sink
keeps its model's flags there, user decision 11).

The bound `57` keeps the window's word count `2^(N - b) · row_words` (`N = logN - 6 + ρ`, `row_words ≤ 64`, `b` the
by-halves flag) below `2^64`. The code computes it with a wrapping `imulq`, as the Rust's
`(held · msg_rows) · num_ntts` does, and only a count above `2^61 - 1` stops (`handle_error`). With `63`,
`logN = 7`, `ρ = 57` and `row_words = 64` give `2^58 · 64 = 2^64`. The count wraps to `0`, no `malloc` runs, and
`transform` is called on a 0-word window with no stop. -/
def CommitPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : CommitLoc) (msg : List K) (m : MachineData) : Prop :=
  let logN := loc.logN m; let ρ := loc.rate m
  let rs := (loc.msg m, 8 * msg.length) :: loc.results m ++ tableRegions commitTables ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧
  FragmentFrame σ pool wp cell T sc S loc.frameBytes (rs ++ loc.frame m) m ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧ TablesAt m S commitTables ∧
    VtablesAt m.dmem (commitVtables ++ transformVtables) ∧ ClaimOnceVtableAt m.dmem ∧ TranscriptTier.RcAt m.dmem ∧
    KsAt m.dmem (loc.msg m) msg ∧ loc.msgLen m = msg.length ∧ 6 < logN ∧ 1 ≤ ρ ∧ logN - 6 + ρ ≤ 57 ∧
    (∃ nLanes, msg.length = nLanes * 2 ^ (logN - 6) ∧ 1 ≤ nLanes ∧ nLanes ≤ 64) ∧
    Regions σ m S rs ∧ (∀ r ∈ loc.results m, Mapped m.dmem r.1 r.2) ∧
    (∀ r ∈ loc.frame m, Mapped m.dmem r.1 r.2) ∧ RegionsApart (loc.frame m) rs ∧
    ScratchPre T sc (rs ++ loc.frame m) ∧ PanicFree S (rs ++ loc.frame m ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions commitTables ++
      vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]) ∧
    InlineDispatchPre S σ T pool wp sc transformVtables m ∧ TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧
    ScratchDtpoff sc.off ∧ CxaThreadAtexitLinked ∧ StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    HoleUnmapped m.dmem

/-- `commit_keeping`'s result: the root of the tree of `committedWord` at `root`; at `ntt` the table of
`standard(logN - 6 + ρ)`; at `codeword` the codeword of the encode from layer `ρ` of the lanes `laneMsg` of
the message, `rowWords` a row; `rowWords` at `rowWords`; at `tree` the tree of `committedWord`, cut at its
cut. The result's heap blocks are fresh (the tree's `FreshD`: `finish` allocates it after `transform`'s dispatches,
which may hand the workers' old lines to the runtime); memory changes only in the result's fields, the frame's
slots and what code that dispatches may write; the pool, `TOPOLOGY` and the `WORKER_ID` word at `cell` ready for the next
dispatch (`DispatchRt`'s `PoolReady`: `ood_sample`'s dispatches follow, `OodPre` asks it); RSP is as at the
start, and the live registers and slots hold their values. -/
def CommitPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : CommitLoc) (msg : List K) (m m' : MachineData) : Prop :=
  let logN := loc.logN m; let ρ := loc.rate m; let N := logN - 6 + ρ
  let nLanes := msg.length / 2 ^ (logN - 6); let rw := rowWordsOf nLanes
  let word := committedWord logN ρ msg
  ∃ σ' ev tb np, rspOf m' = rspOf m ∧ RegsAt loc.regs m m' ∧ SlotsAt (loc.slots m) m'.dmem ∧
    (∃ lines', DispatchRt rt σ σ' pool wp cell T sc [] lines' m m') ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨
      InRegions (loc.results m) p ∨ InRegions (loc.frame m) p) ∧
    DigestsAt m'.dmem (loc.root m) [treeRoot N word] ∧
    NttAt m'.dmem (loc.ntt m) ev tb N ∧
    Fresh S σ σ' m m' ev (8 * (nttEvals N).length) ∧ Fresh S σ σ' m m' tb (tableBytes * N) ∧
    CodewordAt m'.dmem (loc.codeword m) N ρ rw (laneMsg msg nLanes rw (2 ^ (logN - 6))) msg ∧
    (∀ b ∈ (CodewordBuf m'.dmem (loc.codeword m)).toList, ∃ n, b.2 ≤ n ∧ Fresh S σ σ' m m' b.1 n) ∧
    UsizeAt m'.dmem (loc.rowWords m) rw ∧
    CutTreeAt m'.dmem (loc.tree m) np N (cutOf N) word ∧
    ∃ n, 32 * (cutNodes N (cutOf N) word).length ≤ n ∧ FreshD S σ σ' T sc.lines m m' np n

/-- **`commit_keeping`'s contract**, as a fragment of the function it is inlined into, from `start` to
`stop`, the dispatcher's `WORKER_ID` at `cell`, its block of thread-local storage at `tb` and `SCRATCH` at its
`@DTPOFF` `off`. -/
def CommitSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (start stop : Int64)
    (loc : CommitLoc) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
    FragmentOrStop start stop (CommitPre rt S σ T pool wp cell sc loc msg)
      (CommitPost rt S σ T pool wp cell sc loc msg)

/-- Where `ood_sample`'s arguments and result are at the fragment's start: the `ProverState`, the stack's
address and word count, `log_n`, the claim, the enclosing frame's slots the fragment clobbers, the
registers live at `stop` with their values, what the fragment needs of the state before it beyond its arguments
(`liveIn`: registers the enclosing function set), and the enclosing frame's size from RSP (`frameBytes`). -/
structure OodLoc where
  ps : MachineData → BitVec 64
  stack : MachineData → BitVec 64
  stackLen : MachineData → Nat
  logN : MachineData → Nat
  claim : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs
  liveIn : MachineData → Prop
  frameBytes : Nat

/-- The `n` challenges a sponge draws one after the other, and the sponge it leaves. -/
def sampledN : Sponge → Nat → List E × Sponge
  | sp, 0 => ([], sp)
  | sp, n + 1 =>
    let r := Transcript.sampled sp
    let rest := sampledN r.2 n
    (r.1 :: rest.1, rest.2)

/-- The proof's bytes a `ProverState` at `ps` holds: a `Vec<u8>` at `240` holding `bytes`, its buffer at
`ptr`. -/
def ProofBytesAt (d : DataMem) (ps ptr : BitVec 64) (bytes : List UInt8) : Prop :=
  ∃ cap, UsizeAt d (off ps 240) cap ∧ UsizeAt d (off ps 248) ptr.toNat ∧ UsizeAt d (off ps 256) bytes.length ∧
    bytes.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0 ∧ NoWrap ptr bytes.length ∧ BytesAt d ptr bytes

/-- Bytes of a `StackClaim`. -/
abbrev stackClaimBytes : Nat := 56

/-- The regions of `ood_sample`'s arguments: the `ProverState`, the proof's buffer, the stack, the claim. -/
def OodLoc.regions (loc : OodLoc) (m : MachineData) (buf : BitVec 64) (cap0 stackLen : Nat) :
    List (BitVec 64 × Nat) :=
  [(loc.ps m, 288), (buf, cap0), (loc.stack m, 8 * stackLen), (loc.claim m, stackClaimBytes)]

/-- The read-only data the `ood_sample` fragment's callees read, assembly lines 312272 to 314789 and 460534: the
reduction's shuffle table, one lane (`.LCPI751_0` of `mle_eval`, `.LCPI756_0` of `mle_eval_par`'s closure,
`.LCPI758_1` of `fill_eq_doubling`, `.LCPI761_0` of `fold_ladder`; 16-byte aligned) or both
(`.LCPI758_0` of `fill_eq_doubling`, `.LCPI759_0` of the `for_each_chunks_mut` closure; 32-byte aligned), and the
24 bytes `fill_eq_doubling` loads, a one and sixteen zero bytes (`.Lanon.94652743c5a109e45c8ff487e7f2c5e1.51`). -/
def oodTables : List (Label × List UInt8) :=
  [(".LCPI751_0", reduceShuffleBytes), (".LCPI756_0", reduceShuffleBytes), (".LCPI758_0", layersShuffleBytes),
    (".LCPI758_1", reduceShuffleBytes), (".LCPI759_0", layersShuffleBytes), (".LCPI761_0", reduceShuffleBytes),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", wordBytes 1 ++ List.replicate 16 0)]

/-- `ood_sample`'s entry state, inlined: with `S` bytes of stack, the direction flag clear and RSP `0` modulo `16`
(the inlining function's body, which calls its callees at that RSP, so each enters at `8` modulo `16` as `drain`
needs); the enclosing frame (`FragmentFrame`, with the pool's memory and the statics a dispatch reads apart from
it, the arguments, the tables, the vtables, the round constants and the frame's slots); the runtime at `σ`, the pool set
up with the workers' scratches `sc`; the live-ins (`liveIn`); a `ProverState` at `ps` whose sponge is a state of
`sponge` (`Transcript.Layout`) with no grind's challenge waiting and whose proof so far is `proof`, in the live heap
block of `cap0` bytes at `buf`, the `Vec`'s capacity `cap0`, and no Merkle opening: the openings' `Vec` at `264` of
capacity and length `0`, no block (`ProverState::new` makes it `Vec::new()`,
`fiat_shamir_prover/src/transcript.rs:33`; the field is private and only `add_merkle_opening` pushes,
`transcript.rs:56`, which only `whir::recursive_prover_with_prepared_basis` calls, `pcs/src/whir.rs:717, 775,
782`, inside `pcs::open`, after `ood_sample`); the stack's words `stack`, at least one (the stack is
`commit_keeping`'s message, of `nLanes · 2^(logN - 6)` words with `1 ≤ nLanes`, `CommitPre`) and at most `2^logN`;
`1 ≤ logN ≤ 63`; the claim's 56 bytes mapped; the frame's slots mapped and apart from the arguments; its callees'
read-only data (`oodTables`) and
the vtables of the jobs they publish (`mleEvalVtables`, `fillEqVtables`); the round constants, which the
sponge's `keccak_f` reads (`RcAt`); no thread has panicked (`PanicFree`), the tables, the vtables (`vtableRegions`,
read by `mle_eval_par` after `sample_vec` allocates), the round constants and the counter none of the runtime's or
the pool's (`RodataSafe`); the thread's `tls_index` at `inTaskTlsIndexLabel` (offset `0`, local-dynamic) and its
`IN_TASK` at `tb + addrOf inTaskDtpoffLabel` clear (`tb` the dispatcher's block of thread-local storage, `sc.tbs 0`),
which `mle_eval_par`'s dispatch path reaches through `__tls_get_addr`; the `tls_index` at `workerIdTlsIndexLabel`
(`TlsIndexAt`: offset `0`, local-dynamic, not wrapping around), through which `mle_eval_par`'s trampolines read
`WORKER_ID` (`MleEvalParPre`); the workers' scratches off the stack (the callees write it, and a dispatch reads the
scratches). The arguments, `IN_TASK`'s byte, the tables, the vtables, the round constants and the `tls_index`es
are apart, off the stack, none of the runtime's; the `tls_index`es none of the runtime's or the pool's
(`RodataSafe`). -/
def OodPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : OodLoc) (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64)
    (cap0 : Nat) (stack : List K) (m : MachineData) : Prop :=
  let rs := loc.regions m buf cap0 stack.length ++ tableRegions oodTables ++
    vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧ FragmentFrame σ pool wp cell T sc S loc.frameBytes (rs ++ loc.frame m) m ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧ TablesAt m S oodTables ∧
    VtablesAt m.dmem (mleEvalVtables ++ fillEqVtables) ∧ TranscriptTier.RcAt m.dmem ∧
    Transcript.X64.StateAt m.dmem (loc.ps m) sponge ∧ sponge.ground = none ∧
    ProofBytesAt m.dmem (loc.ps m) buf proof ∧ UsizeAt m.dmem (off (loc.ps m) 240) cap0 ∧
    UsizeAt m.dmem (off (loc.ps m) 264) 0 ∧ (∃ p, UsizeAt m.dmem (off (loc.ps m) 272) p) ∧
    UsizeAt m.dmem (off (loc.ps m) 280) 0 ∧
    (buf, cap0) ∈ σ.live ∧ proof.length ≤ cap0 ∧
    KsAt m.dmem (loc.stack m) stack ∧ loc.stackLen m = stack.length ∧ 1 ≤ stack.length ∧ stack.length ≤ 2 ^ loc.logN m ∧
    1 ≤ loc.logN m ∧ loc.logN m ≤ 63 ∧ Mapped m.dmem (loc.claim m) stackClaimBytes ∧
    Regions σ m S rs ∧ (∀ r ∈ loc.frame m, Mapped m.dmem r.1 r.2) ∧ RegionsApart (loc.frame m) rs ∧
    ScratchPre T sc (rs ++ loc.frame m) ∧ PanicFree S (rs ++ loc.frame m ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions oodTables ++
      [(TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize)]) ∧
    InlineDispatchPre S σ T pool wp sc (mleEvalVtables ++ fillEqVtables) m ∧
    RodataSafe σ pool wp T m.dmem (tlsIndexRegions [addrOf workerIdTlsIndexLabel]) ∧
    TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel)

/-- `ood_sample`'s result: `z`, the `logN` challenges the sponge draws, and the value `oodFast` sends, the
multilinear at `z` of the stack padded with zeros to `2^logN` words (`mleK` folds pairs, so an unpadded table
of another size is another polynomial); the sponge after drawing `z` and absorbing the value; the value's bytes
appended to the proof, whose buffer stays or is regrown (`Regrown`: `realloc` may grow it in place); the claim
`Point { low_point: z, offset: 0, value }`, its point in a fresh heap block. Memory changes only in the
arguments' regions but the stack, the frame's slots and what code that dispatches may write; the runtime and the
pool after it as `DispatchRt` states, the proof's old buffer the one block it may free; RSP is as at the start,
and the live registers hold their values. -/
def OodPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (loc : OodLoc) (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K)
    (m m' : MachineData) : Prop :=
  let z := (sampledN sponge (loc.logN m)).1
  let value := mleK (Array.ofFn (n := 2 ^ loc.logN m) fun i ↦ stack.getD i.val 0) z
  ∃ σ' ptr cap zp zcap, rspOf m' = rspOf m ∧ RegsAt loc.regs m m' ∧
    (∃ lines', DispatchRt rt σ σ' pool wp cell T sc [(buf, cap0)] lines' m m') ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨
      InRegions [(loc.ps m, 288), (buf, cap0), (loc.claim m, stackClaimBytes)] p ∨ InRegions (loc.frame m) p) ∧
    Transcript.X64.StateAt m'.dmem (loc.ps m) (Transcript.observed (sampledN sponge (loc.logN m)).2 value) ∧
    ProofBytesAt m'.dmem (loc.ps m) ptr (proof ++ value.toBytes) ∧ UsizeAt m'.dmem (off (loc.ps m) 240) cap ∧
    Regrown S σ σ' T sc.lines m m' (buf, cap0) (ptr, cap) ∧
    VecAt m'.dmem (loc.claim m) zp z.length ∧ BytesAt m'.dmem zp (z.flatMap E.toBytes) ∧
    UsizeAt m'.dmem (loc.claim m) zcap ∧ Fresh S σ σ' m m' zp (24 * zcap) ∧
    UsizeAt m'.dmem (off (loc.claim m) 24) 0 ∧ BytesAt m'.dmem (off (loc.claim m) 32) value.toBytes

/-- **`ood_sample`'s contract**, as a fragment of `cpu::prove_execution`, from `start` to `stop`, the
dispatcher's `WORKER_ID` at `cell`, its block of thread-local storage at `tb` and `SCRATCH` at its `@DTPOFF` `off`. -/
def OodSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (start stop : Int64) (loc : OodLoc) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) sponge proof buf cap0 stack, sc.tbs 0 = tb → sc.off = off →
    FragmentOrStop start stop (OodPre rt S σ T pool wp cell sc loc sponge proof buf cap0 stack)
      (OodPost rt S σ T pool wp cell sc loc sponge proof buf cap0 stack)

/-! ## At `cpu::prove_execution`'s site -/

/-- The 8-byte number `k` bytes above RSP. -/
def frameWord (m : MachineData) (k : Nat) : Nat := wordOf m.dmem (off (rspOf m) k) 8

/-- The address `k` bytes above RSP. -/
def frameAt (m : MachineData) (k : Nat) : BitVec 64 := off (rspOf m) k

/-- **`commit_keeping` inlined into `cpu::prove_execution`** (via `lean_vm_core::pcs::commit` and
`whir::commit`), from the instruction at line 103586 of the pinned assembly (`movq 1992(%rsp), %r13`) to the one
at line 104003 (`leaq 960(%rsp), %rdi`, before `add_root`):

- arguments: the stack `witness.q`, its buffer at `1832(%rsp)` and length at `1840(%rsp)`; `log_n` at
  `1992(%rsp)`; `log_inv_rate` at `136(%rsp)` (`addq 136(%rsp), %rbx` makes `k_code`, and it is `transform`'s
  `start`);
- results: the root at `2688(%rsp)`; `ProverData` at `2720(%rsp)`: the codeword (72 bytes), the table at
  `2792` (48, from `1712`), the tree at `2840` (40, from `240`), `row_words` at `2880`;
- clobbered slots: `(%rsp)` (the sink's vtable), `80`, `96`, `104`, `112`, `120`, `144`, `160`, `192`,
  `240..280` (the source, then `finish`'s tree), `296`, `320..392` (the window, then the codeword), `480..808`
  (`transform`'s result, the builder's copy `memcpy(480, 1344, 328)` passed to `finish`, the `ProverData`
  staging at `512`, `544`, `552`, `568`, `576`, `600`, `632`), `1264..1304` (copies of `transform`'s result),
  `1344..1672` (the builder), `1712..1760` (`standard`'s table);
- live at `stop`: `%rbp` (`1696(%rsp)`, read at line 104098), `%r13` (`log_inv_rate`, line 104081), `%r14`
  (the stack's length, `144(%rsp)`, `mle_eval_par`'s length at line 104021); slots `120(%rsp)` (`log_n`,
  `sample_vec`'s count at line 104011) and `160(%rsp)` (the stack's buffer, `mle_eval_par`'s at line 104020);
- live-ins: `%rbp` holds `2^61 - 1` (set at line 103563; the bound of a `Vec<F64>`'s length, read at line
  103802 on the path through `.LBB325_527`), `920(%rsp)` holds `2^63 - 8` (set at line 100414; the bound of an
  allocation's bytes, read at line 103804), and `2000(%rsp)` holds the number of lane blocks: line 103592 reads
  it and the fragment panics unless the message's length is it times `2^(log_n - 6)`;
- the frame: `prove_execution`'s prologue pushes six registers and subtracts `2888` (lines 100219 to 100231), so
  the frame is the `2888` bytes from RSP (`row_words` at `2880` the last slot), and RSP is `0` modulo `16`;
- through the GOT: `malloc`, `free`, `memcpy` (calls) and `syscall` (its address loaded into `%r15`), whose slots
  `GotSlots` holds and `FragmentFrame`'s `GotApart` keeps apart from the frame. -/
def proveCommitLoc : CommitLoc where
  msg m := BitVec.ofNat 64 (frameWord m 1832)
  msgLen m := frameWord m 1840
  logN m := frameWord m 1992
  rate m := frameWord m 136
  root m := frameAt m 2688
  ntt m := frameAt m 2792
  codeword m := frameAt m 2720
  rowWords m := frameAt m 2880
  tree m := frameAt m 2840
  frame m := [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8), (240, 40),
    (296, 8), (320, 72), (480, 328), (1264, 40), (1344, 328), (1712, 48)].map fun r ↦ (frameAt m r.1, r.2)
  regs := [(.rbp, fun m ↦ BitVec.ofNat 64 (frameWord m 1696)), (.r13, fun m ↦ BitVec.ofNat 64 (frameWord m 136)),
    (.r14, fun m ↦ BitVec.ofNat 64 (frameWord m 1840))]
  slots m := [(frameAt m 120, 8, frameWord m 1992), (frameAt m 160, 8, frameWord m 1832)]
  liveIn m := reg m .rbp = BitVec.ofNat 64 (2 ^ 61 - 1) ∧ frameWord m 920 = 2 ^ 63 - 8 ∧
    frameWord m 1840 = frameWord m 2000 * 2 ^ (frameWord m 1992 - 6)
  frameBytes := 2888

/-- **`ood_sample` inlined into `cpu::prove_execution`**, from the instruction at line 104009 (`leaq
320(%rsp), %rdi`, after `add_root`) to the one at line 104083 (`movq 1912(%rsp), %rbx`, after the claim's
`offset` is set to `0` at line 104082): the `ProverState` at `960(%rsp)`; the stack's buffer at `160(%rsp)` and
its length in `%r14`, `log_n` at `120(%rsp)` (the slots and register `commit_keeping` leaves, `proveCommitLoc`);
the claim at `2360(%rsp)`; clobbered slots `320..344` (`sample_vec`'s point), `480..520` (`duplex`'s challenge,
and the words at `480` and `512` the fragment sets), `1344..1368` (`mle_eval_par`'s value), `2192..2360` (the
copy of `ProverData`, lines 104071 to 104078), `2416..2432` (`log_n` and `%r13`, lines 104080, 104081); live at
`stop`: `%rbp` and `%r13`, the words at `1696(%rsp)` and `136(%rsp)` (the proof's growth path, line 107701,
reloads them from there, the other path keeps the registers: live-ins, which `commit_keeping` leaves,
`proveCommitLoc.regs`); the frame `prove_execution`'s `2888` bytes, as for `proveCommitLoc`. -/
def proveOodLoc : OodLoc where
  ps m := frameAt m 960
  stack m := BitVec.ofNat 64 (frameWord m 160)
  stackLen m := (reg m .r14).toNat
  logN m := frameWord m 120
  claim m := frameAt m 2360
  frame m := [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)].map fun r ↦ (frameAt m r.1, r.2)
  regs := [(.rbp, fun m ↦ BitVec.ofNat 64 (frameWord m 1696)), (.r13, fun m ↦ BitVec.ofNat 64 (frameWord m 136))]
  liveIn m := reg m .rbp = BitVec.ofNat 64 (frameWord m 1696) ∧ reg m .r13 = BitVec.ofNat 64 (frameWord m 136)
  frameBytes := 2888

/-! ## The theorems -/

/-- The stack each entry point uses, the runtime's callees' budget, `SCRATCH`'s offset in the thread's
block of thread-local storage (its `@DTPOFF`). -/
structure Frames where
  /-- The stack budget of the runtime's callees. -/
  rt : Nat
  standard : Nat
  runLayers : Nat
  transform : Nat
  /-- The stack budget of `transform`'s sink. -/
  sink : Nat
  rows : Nat
  commit : Nat
  ood : Nat
  /-- `SCRATCH`'s offset in the thread's block of thread-local storage. -/
  scratchOff : Nat

/-- **The x86-64 contracts of the NTT and the commitment**, on any host placing the pinned functions
(`placed`) and under the runtime's contracts (the dispatcher's block of thread-local storage at `tb`, its
`WORKER_ID` at `cell`, its `SCRATCH` at `tb + scratchOff`, its `IN_TASK` at `tb + addrOf inTaskDtpoffLabel`), the
inlined steps at `commitAt` and `oodAt` with their arguments where `commitLoc` and `oodLoc` say. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) (commitAt oodAt : ∀ [Host], Int64 × Int64)
    (commitLoc : CommitLoc) (oodLoc : OodLoc) : Prop where
  /-- `twiddle` is the specification's twiddle. -/
  twiddle : ∀ [Host], placed → TwiddleSpec
  /-- `standard` builds the table of `standard(dim)`. -/
  standard : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff → StandardSpec rt F.standard
  /-- `run_layers` runs the layers of one sub-block. -/
  runLayers : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff → RunLayersSpec F.runLayers
  /-- `transform` encodes a lane-major message and hands its rows to the sink. -/
  transform : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    TransformSpec rt F.transform F.sink cell tb F.scratchOff
  /-- `rows` reads the codeword's rows. -/
  rows : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    RowsSpec rt F.rows cell tb F.scratchOff
  /-- `commit_keeping` commits to the stack. -/
  commit : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    CommitSpec rt F.commit cell tb F.scratchOff commitAt.1 commitAt.2 commitLoc
  /-- `ood_sample` takes the commitment's out-of-domain sample. -/
  ood : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff →
    OodSpec rt F.ood cell tb F.scratchOff oodAt.1 oodAt.2 oodLoc

end

end ProverAsm.Statement.Commit.X64
