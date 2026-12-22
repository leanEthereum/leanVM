module

public import Bridge.ProverAsm.Statement.Commit.Spec
public import Bridge.ProverAsm.Statement.Transcript.X64
public import Bridge.ProverAsm.Statement.Runtime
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
  the rows `live` holds or on all. Calls `memcpy`.
- `AdditiveNttF64::transform(&self, win, start, src, on_rows, defer_deep) -> (Plan, bool)` (RDI the result;
  RSI, RDX, RCX, R8, R9, then the stack), for a lane-major message (`Source::Lanes`) and a sink: the window's
  codeword rows (`codewordAt`) unless the deep pass is deferred, and the sink called once on each block of
  finished rows, in some order. Dispatches on the thread pool (`DrainSpec`).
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

/-- The regions `rs` are pairwise apart, each off the stack and none of the runtime's. -/
def Regions (σ : RtState) (m : MachineData) (S : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  (∀ r ∈ rs, OffStack m S r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (off r.1 i)) ∧
    rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

/-- The address `p` is in one of the regions `rs`. -/
def InRegions (rs : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop := ∃ r ∈ rs, InRange r.1 r.2 p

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

/-- The pool is set up, with `num_threads()` `T`, at `pool` and its workers at `wp`, and the dispatcher's
`WORKER_ID` at `cell` holds some worker. -/
def PoolReady [Kraken.Labels] (T : Nat) (pool wp cell : BitVec 64) (d : DataMem) : Prop :=
  TopologyAt T d ∧ PoolAt pool wp T d ∧ ∃ w0, ProverAsm.Runtime.WordAt d cell 8 w0

/-- What code that dispatches may write besides its arguments: the `S` bytes below the entry RSP, the runtime's
memory, what was unmapped, the pool's memory, and `tls`, the threads' scratch lines that the pool's tasks keep
between calls (`ntt::scratch::SCRATCH`, a thread-local `Vec<Line>`). -/
def DispatchMem (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (tls : BitVec 64 → Prop)
    (m : MachineData) (p : BitVec 64) : Prop :=
  scratch m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ PoolMem pool wp T m.dmem p ∨ tls p

/-- **The return of a call into code that dispatches**: the runtime's invariant holds for some `σ'` that keeps
every live block, the live blocks are apart from the runtime's memory, the callee-saved registers and the
mapped memory are kept, and memory is `d` up to `DispatchMem` and `W`. -/
def DispatchPost (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp : BitVec 64) (T : Nat)
    (tls W : BitVec 64 → Prop) (d : DataMem) (m m' : MachineData) : Prop :=
  rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧ KeepsLive σ σ' ∧ Saved m m' ∧
    SameOutside d m'.dmem (fun p ↦ DispatchMem S σ pool wp T tls m p ∨ W p)

/-! ## `AdditiveNttF64::twiddle` -/

/-- The stack `twiddle` uses: three pushes. -/
abbrev twiddleStack : Nat := 24

/-- `twiddle(&self, layer, block)`'s entry state: the table of `standard(dim)`, `dim ≤ 63`, at RDI, off the
stack; `layer < dim` in RSI; `block < 2^layer` in RDX. -/
def TwiddlePre (dim layer block : Nat) (m : MachineData) : Prop :=
  StackOk m twiddleStack ∧
    (∃ ev tb, NttAt m.dmem (reg m .rdi) ev tb dim ∧
      ∀ r ∈ nttRegions (reg m .rdi) ev tb dim, OffStack m twiddleStack r.1 r.2) ∧
    dim ≤ 63 ∧ (reg m .rsi).toNat = layer ∧ layer < dim ∧ (reg m .rdx).toNat = block ∧ block < 2 ^ layer

/-- `twiddle`'s return: RAX the twiddle's word; memory as it was but for the stack below the entry RSP. -/
def TwiddlePost (dim layer block : Nat) (m m' : MachineData) : Prop :=
  reg m' .rax = (twiddleOf dim layer block).lane.toBitVec ∧
    SameOutside m.dmem m'.dmem (scratch m twiddleStack) ∧ Saved m m'

/-- **`twiddle`'s contract.** -/
def TwiddleSpec [Host] : Prop :=
  ∀ dim layer block, Spec (Kraken.label! twiddleLabel) (TwiddlePre dim layer block) (TwiddlePost dim layer block)

/-! ## `AdditiveNttF64::standard` -/

/-- `standard(dim)`'s entry state, with `S` bytes of stack: the runtime at `σ`, the result's 48 bytes at RDI
mapped, off the stack and not the runtime's, `1 ≤ dim ≤ 63` in RSI. -/
def StandardPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) nttBytes ∧ Regions σ m S [(reg m .rdi, nttBytes)] ∧
    (reg m .rsi).toNat = dim ∧ 1 ≤ dim ∧ dim ≤ 63

/-- `standard`'s return: the table of `standard(dim)` at the result, its two buffers fresh heap blocks;
memory changed only in the result, the runtime's memory, what was unmapped and the stack. -/
def StandardPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (dim : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' ev tb, RtPost rt S σ σ' (InRange (reg m .rdi) nttBytes) m m' ∧ KeepsLive σ σ' ∧
    NttAt m'.dmem (reg m .rdi) ev tb dim ∧ Fresh S σ σ' m m' ev (8 * (nttEvals dim).length) ∧
    Fresh S σ σ' m m' tb (tableBytes * dim)

/-- **`standard`'s contract.** -/
def StandardSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ dim, SpecOrStop (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim)

/-! ## `AdditiveNttF64::run_layers` -/

/-- `run_layers`'s arguments: the table's dimension `N`; the buffer's words `buf` at `bufPtr`; the source's
words at `srcPtr`, if any; `num_ntts`, `first_layer`, `outer_log`, `sub_idx`; the live rows at `livePtr`, if
any. -/
structure RunLayersArgs where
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

/-- `run_layers`'s entry state, with `S` bytes of stack: the table of `standard(N)` at RDI; the buffer, a slice
of `2^(N - outer)` rows of `num_ntts` words, at RSI, RDX; the source, a slice as long, at RCX, R8 (a null
address for `None`); `N` in R9; `num_ntts`, `first_layer`, `outer_log`, `sub_idx` and the live rows (a slice
of sorted rows of the sub-block, null for `None`) on the stack; `outer ≤ first ≤ N ≤ 63`, `sub < 2^outer`.
The table, the buffer, the source and the live rows are apart and off the stack. -/
def RunLayersPre (S : Nat) (a : RunLayersArgs) (m : MachineData) : Prop :=
  let rows := 2 ^ (a.N - a.outer)
  StackOk m S ∧ (∃ ev tb, NttAt m.dmem (reg m .rdi) ev tb a.N ∧
    (∀ r ∈ nttRegions (reg m .rdi) ev tb a.N, OffStack m S r.1 r.2) ∧
    ∀ r ∈ nttRegions (reg m .rdi) ev tb a.N, Apart r.1 r.2 a.bufPtr (8 * a.buf.length)) ∧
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
        (∀ i (h : i < rs.length), UsizeAt m.dmem (off p (8 * i)) rs[i]) ∧ rs.Pairwise (· < ·) ∧
        (∀ r ∈ rs, r < rows) ∧ OffStack m S p (8 * rs.length) ∧
        Apart p (8 * rs.length) a.bufPtr (8 * a.buf.length)) ∧
  Mapped m.dmem (off (rspOf m) 8) 48 ∧
  a.outer ≤ a.first ∧ a.first ≤ a.N ∧ a.N ≤ 63 ∧ a.sub < 2 ^ a.outer

/-- `run_layers`'s return: each row the call must leave right holds, in each lane, the layers from
`first_layer` on of the source (the buffer if none); memory changed only in the buffer and the stack below the
entry RSP. -/
def RunLayersPost (S : Nat) (a : RunLayersArgs) (m m' : MachineData) : Prop :=
  let input := a.src.elim a.buf (·.2)
  (∀ r ∈ a.rowsOut, ∀ l < a.numNtts,
    BytesAt m'.dmem (off a.bufPtr (8 * (r * a.numNtts + l)))
      (runLayersAt a.N a.numNtts a.first a.outer a.sub input r l).toBytes) ∧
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

/-! ## `AdditiveNttF64::transform` -/

/-- The sink's call `call(data, first_row, rows)` (RDI, RSI, RDX, RCX: the closure's environment, the first
row's index in the domain, the rows' address and word count): its environment, its vtable and the trampoline
the vtable's `call` slot holds. -/
structure Sink where
  data : BitVec 64
  vtable : BitVec 64
  entry : Int64

/-- **The sink's contract**, with `S` bytes of stack: called on the rows `xs` from row `first`, it leaves memory
`eff first xs` up to `Same`, but for its stack, and keeps the callee-saved registers. -/
def SinkSpec [Host] (S : Nat) (sink : Sink) (eff : Nat → List K → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) : Prop :=
  ∀ first xs, Spec sink.entry
    (fun m ↦ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧ (reg m .rcx).toNat = xs.length ∧
      KsAt m.dmem (reg m .rdx) xs ∧ StackOk m S)
    (fun m m' ↦ (∃ d, Same d (eff first xs m.dmem) ∧ SameOutside d m'.dmem (scratch m S)) ∧ Saved m m')

/-- What the sink needs of its calls, which run on the pool's workers: `Same` is an equivalence (a renaming of
the blocks the calls allocate, as `UpToBlocks`) that the calls respect; a call's effect writes only `Ws first`
and depends only on the rows and on `Ws first`, which holds none of the regions `rs`; and calls on different
blocks commute up to `Same`. -/
def SinkOk (eff : Nat → List K → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Ws : Nat → BitVec 64 → Prop) (rs : List (BitVec 64 × Nat)) : Prop :=
  Equivalence Same ∧ (∀ f xs d d', Same d d' → Same (eff f xs d) (eff f xs d')) ∧
    (∀ f xs d, SameOutside d (eff f xs d) (Ws f)) ∧
    (∀ f xs d d', (∀ p, Ws f p → d.get? p = d'.get? p) → ∀ p, Ws f p → (eff f xs d).get? p = (eff f xs d').get? p) ∧
    (∀ f p, Ws f p → ¬ InRegions rs p) ∧
    ∀ f f' xs xs', f ≠ f' → ∀ d, Same (eff f' xs' (eff f xs d)) (eff f xs (eff f' xs' d))

/-- `rows` rows from `first`, cut into blocks of `2^k` rows, in some order: aligned blocks that cover each row
once. -/
def Blocks (first rows k : Nat) (bs : List Nat) : Prop :=
  bs.Perm ((List.range (rows / 2 ^ k)).map fun i ↦ first + i * 2 ^ k) ∧ rows % 2 ^ k = 0

/-- The sink's calls on the blocks `bs` of `2^k` rows, each handed its finished rows, in order. -/
def sinkRun (eff : Nat → List K → DataMem → DataMem) (N start numNtts k : Nat) (lane : Nat → Array K) :
    List Nat → DataMem → DataMem
  | [], d => d
  | b :: bs, d => sinkRun eff N start numNtts k lane bs
      (eff b ((List.range (2 ^ k * numNtts)).map fun i ↦
        codewordAt N start lane (b + i / numNtts) (i % numNtts)) d)

/-- `transform`'s arguments for a lane-major message: the table's dimension `N`; the window at `win` over its
words at `w`, `numNtts` a row from row `firstRow`; `start`; the message `msg` at `msgPtr`, `nLanes` lanes;
the sink and its stack; `deferDeep`. -/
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
  deferDeep : Bool

/-- The lanes' messages of the encode: `laneMsg` of the message. -/
def TransformArgs.lane (a : TransformArgs) : Nat → Array K :=
  laneMsg a.msg a.nLanes a.numNtts (2 ^ (a.N - a.start))

/-- `transform`'s entry state, with `S` bytes of stack, the sink's `Ss` and the runtime's `Srt`: the runtime at
`σ`, the pool set up; the result's 48 bytes at RDI; the table of `standard(N)` at RSI; the window at RDX over
`windowRows` rows, a power of two holding whole cosets, aligned, inside the domain; `start ≥ 1` in RCX; at R8
the source `Lanes` (tag `3`) of the message, `0 < nLanes ≤ numNtts`, `2^(N - start)` words a lane; the sink in
R9 and the first stack word, its contract with effect `eff`; `defer_deep` in the second. The regions are apart,
off the stack and none of the runtime's. -/
def TransformPre [Host] (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (a : TransformArgs) (eff : Nat → List K → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (Ws : Nat → BitVec 64 → Prop) (m : MachineData) : Prop :=
  let len := a.windowRows * a.numNtts
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N ∧
    reg m .rdx = a.win ∧ WindowAt m.dmem a.win a.w len a.numNtts a.firstRow ∧
    (reg m .rcx).toNat = a.start ∧ 1 ≤ a.start ∧ a.start ≤ a.N ∧ a.N ≤ 63 ∧
    (∃ k, a.windowRows = 2 ^ k ∧ a.N - a.start ≤ k ∧ k ≤ a.N) ∧ a.firstRow % a.windowRows = 0 ∧
    a.firstRow + a.windowRows ≤ 2 ^ a.N ∧
    reg m .r8 = a.src ∧ UsizeAt m.dmem a.src 3 ∧ UsizeAt m.dmem (off a.src 8) a.msgPtr.toNat ∧
    UsizeAt m.dmem (off a.src 16) a.msg.length ∧ UsizeAt m.dmem (off a.src 24) a.nLanes ∧
    KsAt m.dmem a.msgPtr a.msg ∧ a.msg.length = a.nLanes * 2 ^ (a.N - a.start) ∧ 0 < a.nLanes ∧
    a.nLanes ≤ a.numNtts ∧
    reg m .r9 = a.sink.data ∧ stackArg m 1 = a.sink.vtable.toNat ∧ a.sink.data ≠ 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (off a.sink.vtable vtableCall) 8 a.sink.entry.toBitVec.toNat ∧
    stackArg m 2 % 256 = (if a.deferDeep then 1 else 0) ∧ Mapped m.dmem (off (rspOf m) 8) 16 ∧
    SinkSpec Ss a.sink eff Same ∧
    let rs := [(reg m .rdi, 48), (a.win, windowBytes), (a.w, 8 * len), (a.src, 32), (a.msgPtr, 8 * a.msg.length)] ++
      nttRegions (reg m .rsi) ev tb a.N
    Regions σ m S rs ∧ Mapped m.dmem (reg m .rdi) 48 ∧ SinkOk eff Same Ws rs ∧
    (∀ f p, Ws f p → ¬ DispatchMem S σ pool wp T tls m p) ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `transform`'s return: the result's defer flag at `40`, set only if `defer_deep` asked; unless set, the
window holds the codeword's rows; the sink was called once on each block of some `2^k` finished rows, in some
order, and memory is those calls' effects up to `Same`, but for the window, the result, the stack, the
runtime's and the pool's memory. -/
def TransformPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64)
    (tls : BitVec 64 → Prop) (a : TransformArgs) (eff : Nat → List K → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (m m' : MachineData) : Prop :=
  let len := a.windowRows * a.numNtts
  ∃ σ', ∃ deferred : Bool, ∃ k bs d, Blocks a.firstRow a.windowRows k bs ∧
    Same d (sinkRun eff a.N a.start a.numNtts k a.lane bs m.dmem) ∧
    DispatchPost rt S σ σ' pool wp T tls
      (fun p ↦ InRange (reg m .rdi) 48 p ∨ InRange a.w (8 * len) p) d m m' ∧
    BytesAt m'.dmem (off (reg m .rdi) 40) [if deferred = true then 1 else 0] ∧ (deferred = true → a.deferDeep = true) ∧
    (deferred = false → ∀ r < a.windowRows, ∀ l < a.numNtts,
      BytesAt m'.dmem (off a.w (8 * (r * a.numNtts + l)))
        (codewordAt a.N a.start a.lane (a.firstRow + r) l).toBytes)

/-- **`transform`'s contract**, for a lane-major message and a sink, on a pool of `T` threads. -/
def TransformSpec [Host] (rt : Runtime) (S Ss : Nat) : Prop :=
  ∀ σ T pool wp cell tls a eff Same Ws, SpecOrStop (Kraken.label! transformLabel)
    (TransformPre rt S Ss σ T pool wp cell tls a eff Same Ws) (TransformPost rt S σ T pool wp tls a eff Same)

/-! ## `AdditiveNttF64::rows` -/

/-- `rows`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; the result's 24 bytes at
RDI; the table of `standard(N)` at RSI; at RDX the codeword of an encode on `2^N` positions from `start`,
`numNtts` lanes a row, of the lanes' messages `lane`; the lane-major message `msg` at RCX, R8; the sorted
positions, below `2^N` and at least one, at R9 and the first stack word. -/
def RowsPre [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (N start numNtts : Nat) (lane : Nat → Array K) (msg : List K)
    (positions : List Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb N ∧
    CodewordAt m.dmem (reg m .rdx) N start numNtts lane msg ∧
    (reg m .r8).toNat = msg.length ∧ KsAt m.dmem (reg m .rcx) msg ∧
    stackArg m 1 = positions.length ∧ 0 < positions.length ∧
    (∀ i (h : i < positions.length), UsizeAt m.dmem (off (reg m .r9) (8 * i)) positions[i]) ∧
    positions.Pairwise (· ≤ ·) ∧ (∀ q ∈ positions, q < 2 ^ N) ∧ 0 < numNtts ∧ N ≤ 63 ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ Mapped m.dmem (off (rspOf m) 8) 8 ∧
    let rs := [(reg m .rdi, 24), (reg m .rdx, codewordBytes), (reg m .rcx, 8 * msg.length),
      (reg m .r9, 8 * positions.length)] ++ (CodewordBuf m.dmem (reg m .rdx)).toList ++
      nttRegions (reg m .rsi) ev tb N
    Regions σ m S rs ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `rows`'s return: at the result a `Vec<F64>` in a fresh heap block holding, for each position in order, its
row's `numNtts` lanes of the codeword; memory changed only in the result, the stack, the runtime's and the
pool's memory. -/
def RowsPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (tls : BitVec 64 → Prop)
    (N start numNtts : Nat) (lane : Nat → Array K) (positions : List Nat) (m m' : MachineData) : Prop :=
  let out := positions.flatMap fun q ↦ (List.range numNtts).map fun l ↦ codewordAt N start lane q l
  ∃ σ' ptr cap, DispatchPost rt S σ σ' pool wp T tls (InRange (reg m .rdi) 24) m.dmem m m' ∧
    VecKAt m'.dmem (reg m .rdi) ptr out ∧ UsizeAt m'.dmem (reg m .rdi) cap ∧
    Fresh S σ σ' m m' ptr (8 * cap)

/-- **`rows`'s contract**, on a pool of `T` threads. -/
def RowsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ T pool wp cell tls N start numNtts lane msg positions, SpecOrStop (Kraken.label! rowsLabel)
    (RowsPre rt S σ T pool wp cell tls N start numNtts lane msg positions)
    (RowsPost rt S σ T pool wp tls N start numNtts lane positions)

/-! ## The inlined steps: `whir::commit_keeping` and `pcs::ood::ood_sample` -/

/-- **A fragment's contract**: from `start`, in any state `m` satisfying `P`, the machine inevitably reaches
`stop` in a state `m'` with `Q m m'`, or a stop entry. -/
def FragmentOrStop [Host] (start stop : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = stop ∧ Q m st.data) ∨ AtStop st) ⟨m, start⟩

/-- Where `commit_keeping`'s arguments and result are in the inlining function's state at the fragment's start:
the message's address and word count, `log_n`, `log_inv_rate`, and the result's fields, the commitment's root
and `ProverData`'s table, codeword, `row_words` and tree. -/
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

/-- The leaves' row width of a commitment of `nLanes` lanes: whole groups of eight lanes, at most `64`. -/
def rowWordsOf (nLanes : Nat) : Nat := min ((nLanes + 7) / 8 * 8) 64

/-- The committed word of the stack `msg` of `2^logN` words, at the rate `2^-ρ`: `stackWordFast`. -/
def committedWord (logN ρ : Nat) (msg : List K) : Word := stackWordFast logN ρ msg.toArray

/-- `commit_keeping`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; the message
`msg` of `nLanes` whole lane blocks of `2^(logN - 6)` words, `1 ≤ nLanes ≤ 64`, `6 < logN`, `1 ≤ ρ`,
`logN - 6 + ρ ≤ 63`; the result's fields mapped. The regions are apart, off the stack, none of the
runtime's. -/
def CommitPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : CommitLoc) (msg : List K) (m : MachineData) : Prop :=
  let logN := loc.logN m; let ρ := loc.rate m
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    KsAt m.dmem (loc.msg m) msg ∧ loc.msgLen m = msg.length ∧ 6 < logN ∧ 1 ≤ ρ ∧ logN - 6 + ρ ≤ 63 ∧
    (∃ nLanes, msg.length = nLanes * 2 ^ (logN - 6) ∧ 1 ≤ nLanes ∧ nLanes ≤ 64) ∧
    let rs := [(loc.msg m, 8 * msg.length), (loc.root m, 32), (loc.ntt m, nttBytes),
      (loc.codeword m, codewordBytes), (loc.rowWords m, 8), (loc.tree m, cutTreeBytes)]
    Regions σ m S rs ∧ (∀ r ∈ rs.tail, Mapped m.dmem r.1 r.2) ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `commit_keeping`'s result: the root of the tree of `committedWord` at `root`; at `ntt` the table of
`standard(logN - 6 + ρ)`; at `codeword` the codeword of the encode from layer `ρ` of the lanes `laneMsg` of
the message, `rowWords` a row; `rowWords` at `rowWords`; at `tree` the tree of `committedWord`, cut at its
cut. The result's heap blocks are fresh, memory changes only in the result, the stack, the runtime's and the
pool's memory, and RSP is as at the start. -/
def CommitPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (tls : BitVec 64 → Prop)
    (loc : CommitLoc) (msg : List K) (m m' : MachineData) : Prop :=
  let logN := loc.logN m; let ρ := loc.rate m; let N := logN - 6 + ρ
  let nLanes := msg.length / 2 ^ (logN - 6); let rw := rowWordsOf nLanes
  let word := committedWord logN ρ msg
  ∃ σ' ev tb np, rspOf m' = rspOf m ∧
    rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧ KeepsLive σ σ' ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T tls m p ∨
      InRegions [(loc.root m, 32), (loc.ntt m, nttBytes), (loc.codeword m, codewordBytes),
        (loc.rowWords m, 8), (loc.tree m, cutTreeBytes)] p) ∧
    DigestsAt m'.dmem (loc.root m) [treeRoot N word] ∧
    NttAt m'.dmem (loc.ntt m) ev tb N ∧
    Fresh S σ σ' m m' ev (8 * (nttEvals N).length) ∧ Fresh S σ σ' m m' tb (tableBytes * N) ∧
    CodewordAt m'.dmem (loc.codeword m) N ρ rw (laneMsg msg nLanes rw (2 ^ (logN - 6))) msg ∧
    (∀ b ∈ (CodewordBuf m'.dmem (loc.codeword m)).toList, ∃ n, b.2 ≤ n ∧ Fresh S σ σ' m m' b.1 n) ∧
    UsizeAt m'.dmem (loc.rowWords m) rw ∧
    CutTreeAt m'.dmem (loc.tree m) np N (cutOf N) word ∧
    ∃ n, 32 * (cutNodes N (cutOf N) word).length ≤ n ∧ Fresh S σ σ' m m' np n

/-- **`commit_keeping`'s contract**, as a fragment of the function it is inlined into, from `start` to
`stop`. -/
def CommitSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : CommitLoc) : Prop :=
  ∀ σ T pool wp cell tls msg, FragmentOrStop start stop (CommitPre rt S σ T pool wp cell tls loc msg)
    (CommitPost rt S σ T pool wp tls loc msg)

/-- Where `ood_sample`'s arguments and result are at the fragment's start: the `ProverState`, the stack's
address and word count, `log_n`, and the claim. -/
structure OodLoc where
  ps : MachineData → BitVec 64
  stack : MachineData → BitVec 64
  stackLen : MachineData → Nat
  logN : MachineData → Nat
  claim : MachineData → BitVec 64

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

/-- `ood_sample`'s entry state, with `S` bytes of stack: the runtime at `σ`, the pool set up; a `ProverState` at
`ps` whose sponge is a state of `sponge` (`Transcript.Layout`) with no grind's challenge waiting and whose
proof so far is `proof`, in the live heap block of `cap0` bytes at `buf`; the stack's words `stack`, at most
`2^logN`; `1 ≤ logN ≤ 63`; the claim's 56 bytes mapped. The regions are apart, off the stack, none of the
runtime's. -/
def OodPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (tls : BitVec 64 → Prop) (loc : OodLoc) (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64)
    (cap0 : Nat) (stack : List K) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PoolReady T pool wp cell m.dmem ∧
    Transcript.X64.StateAt m.dmem (loc.ps m) sponge ∧ sponge.ground = none ∧
    ProofBytesAt m.dmem (loc.ps m) buf proof ∧ (buf, cap0) ∈ σ.live ∧ proof.length ≤ cap0 ∧
    KsAt m.dmem (loc.stack m) stack ∧ loc.stackLen m = stack.length ∧ stack.length ≤ 2 ^ loc.logN m ∧
    1 ≤ loc.logN m ∧ loc.logN m ≤ 63 ∧ Mapped m.dmem (loc.claim m) stackClaimBytes ∧
    let rs := [(loc.ps m, 288), (buf, cap0), (loc.stack m, 8 * stack.length), (loc.claim m, stackClaimBytes)]
    Regions σ m S rs ∧ ∀ p, tls p → ¬ InRegions rs p

/-- `ood_sample`'s result: `z`, the `logN` challenges the sponge draws, and the value `oodFast` sends, the
multilinear at `z` of the stack padded with zeros to `2^logN` words (`mleK` folds pairs, so an unpadded table of
another size is another polynomial); the sponge after drawing `z` and absorbing the value; the value's bytes
appended to the proof, whose buffer stays live or is replaced by a fresh one; the claim `Point { low_point: z, offset: 0,
value }`, its point in a fresh heap block. Memory changes only in the `ProverState`, the proof's buffer, the
claim and what code that dispatches may write (`DispatchMem`), and RSP is as at the start. -/
def OodPost (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (tls : BitVec 64 → Prop)
    (loc : OodLoc) (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K)
    (m m' : MachineData) : Prop :=
  let z := (sampledN sponge (loc.logN m)).1
  let value := mleK (Array.ofFn (n := 2 ^ loc.logN m) fun i ↦ stack.getD i.val 0) z
  ∃ σ' ptr cap zp zcap, rspOf m' = rspOf m ∧
    rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧ Kept m.dmem m'.dmem ∧
    (∀ b ∈ σ.live, b ≠ (buf, cap0) → b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T tls m p ∨
      InRegions [(loc.ps m, 288), (buf, cap0), (loc.claim m, stackClaimBytes)] p) ∧
    Transcript.X64.StateAt m'.dmem (loc.ps m) (Transcript.observed (sampledN sponge (loc.logN m)).2 value) ∧
    ProofBytesAt m'.dmem (loc.ps m) ptr (proof ++ value.toBytes) ∧ UsizeAt m'.dmem (off (loc.ps m) 240) cap ∧
    ((ptr, cap) = (buf, cap0) ∨ Fresh S σ σ' m m' ptr cap) ∧
    VecAt m'.dmem (loc.claim m) zp z.length ∧ BytesAt m'.dmem zp (z.flatMap E.toBytes) ∧
    UsizeAt m'.dmem (loc.claim m) zcap ∧ Fresh S σ σ' m m' zp (24 * zcap) ∧
    UsizeAt m'.dmem (off (loc.claim m) 24) 0 ∧ BytesAt m'.dmem (off (loc.claim m) 32) value.toBytes

/-- **`ood_sample`'s contract**, as a fragment of `cpu::prove_execution`, from `start` to `stop`. -/
def OodSpec [Host] (rt : Runtime) (S : Nat) (start stop : Int64) (loc : OodLoc) : Prop :=
  ∀ σ T pool wp cell tls sponge proof buf cap0 stack, FragmentOrStop start stop
    (OodPre rt S σ T pool wp cell tls loc sponge proof buf cap0 stack)
    (OodPost rt S σ T pool wp tls loc sponge proof buf cap0 stack)

/-! ## The theorems -/

/-- The stack each entry point uses, the runtime's callees' budget, and where the inlined steps are. -/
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

/-- **The x86-64 contracts of the NTT and the commitment**, on any host placing the pinned functions
(`placed`) and under the runtime's contracts, the inlined steps at `commitAt` and `oodAt` with their
arguments where `commitLoc` and `oodLoc` say. -/
structure Theorems (placed : ∀ [Host], Prop) (F : Frames) (commitAt oodAt : ∀ [Host], Int64 × Int64)
    (commitLoc : CommitLoc) (oodLoc : OodLoc) : Prop where
  /-- `twiddle` is the specification's twiddle. -/
  twiddle : ∀ [Host], placed → TwiddleSpec
  /-- `standard` builds the table of `standard(dim)`. -/
  standard : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → StandardSpec rt F.standard
  /-- `run_layers` runs the layers of one sub-block. -/
  runLayers : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → RunLayersSpec F.runLayers
  /-- `transform` encodes a lane-major message and hands its rows to the sink. -/
  transform : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → TransformSpec rt F.transform F.sink
  /-- `rows` reads the codeword's rows. -/
  rows : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → RowsSpec rt F.rows
  /-- `commit_keeping` commits to the stack. -/
  commit : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off →
    CommitSpec rt F.commit commitAt.1 commitAt.2 commitLoc
  /-- `ood_sample` takes the commitment's out-of-domain sample. -/
  ood : ∀ [Host] rt tb cell off, placed → Contracts rt F.rt tb cell off → OodSpec rt F.ood oodAt.1 oodAt.2 oodLoc

end

end ProverAsm.Statement.Commit.X64
