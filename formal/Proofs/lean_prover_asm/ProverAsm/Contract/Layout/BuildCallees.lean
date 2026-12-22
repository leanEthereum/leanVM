module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Runtime.Sites.Common

/-!
# The build fragment's callees, and its contract

The contracts of the callees of the build fragment of `cpu::prove_execution` (`Contract.Layout.Build`) that no other
module states, and `BuildSpec`, the fragment's contract, which takes them as hypotheses:

- **the jobs** the fragment publishes, each the trampoline's contract (`JobSpec`) on its job, invariant, bytes and
  effect, as `GPowersJobSpec` states `g_powers`': `split_stack`'s pad tail (`PadTailJobSpec`, directive `1107`,
  `chunks_mut` zeroing the stack past the placed columns, chunks of `FILL_CHUNK` words), the memory image
  (`MemoryImageJobSpec`, `for_each_chunk` at `2231`, blocks of `1024` cells, four columns; the fragment calls the closure
  directly at `2335` when it does not dispatch) and the bytecode counters (`BytecodeCountersJobSpec`, `parallel::fill` at
  `2507`, chunks of `recommended_chunk_size` slots). Each effect is a chunked word fill (`wordsEff`): task `t` writes
  the words of its chunk of each column, the model's values (`Runtime.Sites.WitnessBuild`'s `padTail_deterministic`,
  `memoryImage_deterministic`, `bytecodeCounters_deterministic` take them to `build`'s columns);
- **the tables' vtables' slots** (`tableVtables`): `n_committed_columns` (`NCommittedSpec`, a constant),
  `padding` (`PaddingSpec`, a fresh `Vec<F64>` of the table's padding row) and `fill` (`TableFillSpec`, the model's
  `TableKind.fill` into the windows, `FillCtx::runs` dispatching, `g_pow`'s `TABLES` built on the way if an index is
  past `gpow`);
- `split_stack`'s sort (`IpnsortSpec`, `core::slice::sort::unstable::ipnsort` on the `(usize, Placement)` pairs, keyed by
  `Placement::index`), which the fragment calls from `21` pairs on.
-/

@[expose] public section

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Build.X64 LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Columns (fillChunk pageLog cellValues)
open ProverAsm.Model.Witness.Tables (TableKind FillCtx)
open ProverAsm.Statement (TablesAt tableRegions RodataSafe)

/-! ## Chunked word fills -/

/-- An `F64`'s word. -/
def kWord (x : K) : BitVec 64 := x.lane.toBitVec

/-- Task `t` of a chunked fill of the columns at `cols`, `n` words each, `w` words a chunk: for each column `c`, the
words `val c j` of the chunk's slots `j` (`[t·w, min ((t + 1)·w) n)`), little-endian at `cols[c] + 8j`. -/
def wordsTask (cols : List (BitVec 64)) (w n : Nat) (val : Nat → Nat → BitVec 64) (t : Nat) (d : DataMem) :
    DataMem :=
  (List.range cols.length).foldl (fun d c ↦ writeBytes d (cols.getD c 0 + BitVec.ofNat 64 (8 * chunkLo w t))
    (fun i ↦ byteOf (val c (chunkLo w t + i / 8)) (i % 8)) (8 * (chunkHi w n t - chunkLo w t))) d

/-- A claim of a chunked word fill: its tasks in order. Each job below takes a positive width: `FILL_CHUNK` (`2^16`)
for the pad tail, `1024` for the memory image, and for the bytecode counters the width its invariant states positive
(`CountersInv`'s `0 < w`), so no chunk is empty and the tasks cover the `n` words. -/
def wordsEff (cols : List (BitVec 64)) (w n : Nat) (val : Nat → Nat → BitVec 64) : Claim → DataMem → DataMem :=
  loopEff (wordsTask cols w n val)

/-- A `parallel::Chunks` view at `v`, 24 bytes: the buffer's address `base`, the chunk width `w`, the length `n`; not
wrapping around. -/
def ChunksAt (d : DataMem) (v base : BitVec 64) (w n : Nat) : Prop :=
  ProverAsm.Runtime.WordAt d v 8 base.toNat ∧ ProverAsm.Runtime.WordAt d (v + 8#64) 8 w ∧
    ProverAsm.Runtime.WordAt d (v + 16#64) 8 n ∧ NoWrap v 24

/-- The columns' bytes, `n` words each from `cols`, are mapped, do not wrap around, are pairwise apart and apart from
the bytes `reads`. -/
def ColumnsOut (d : DataMem) (cols : List (BitVec 64)) (n : Nat) (reads : List (BitVec 64 × Nat)) : Prop :=
  (∀ c ∈ cols, Mapped d c (8 * n) ∧ NoWrap c (8 * n)) ∧
    (cols.map fun c ↦ (c, 8 * n)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    RegionsApart (cols.map fun c ↦ (c, 8 * n)) reads ∧ ∀ r ∈ reads, NoWrap r.1 r.2

/-! ## `split_stack`'s pad tail -/

/-- The pad tail's trampoline: the `call` of `split_stack`'s `chunks_mut` closure (`buildJobVtables`). -/
def padTailTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB4_10chunks_mutB13_NCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks1_0E0E0E0B3v_"

/-- The job the pad tail's dispatch publishes (assembly lines 101337 to 101343): the environment `data`, the vtable,
`⌈n / FILL_CHUNK⌉` tasks. -/
def padTailJob [Kraken.Labels] (data vt : BitVec 64) (n : Nat) : Job :=
  ⟨data, vt, (n + fillChunk - 1) / fillChunk, Kraken.label! padTailTrampoline⟩

/-- The words the pad tail's trampoline reads: the environment's word at `data`, the view's address at `e + 8`, the
view's 24 bytes at `v`. -/
def padTailReads (data e v : BitVec 64) : List (BitVec 64 × Nat) := [(data, 8), (e + 8#64, 8), (v, 24)]

/-- The pad tail's invariant: the environment's chain from `data` through `e` to the view `v` of the `n` words at
`base`, `FILL_CHUNK` a chunk; the words' bytes out of what the trampoline reads. -/
def PadTailInv (data e v base : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d data 8 e.toNat ∧ ProverAsm.Runtime.WordAt d (e + 8#64) 8 v.toNat ∧
    ChunksAt d v base fillChunk n ∧ ColumnsOut d [base] n (padTailReads data e v)

/-- The pad tail's bytes, which the trampoline's stack must not hold. -/
def PadTailJ (data e v base : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  InRegions ((base, 8 * n) :: padTailReads data e v) p

/-- **The pad tail's trampoline meets the pool's contract** with `S` bytes of stack: each task zeroes its chunk
(`memset`). -/
def PadTailJobSpec [Host] (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ T tbs data vt e v base n Ready, JobSpec rt S T tbs off (padTailJob data vt n) cell (PadTailInv data e v base n)
    (PadTailJ data e v base n) Ready (wordsEff [base] fillChunk n fun _ _ ↦ 0) Eq (fun _ ↦ [])

/-! ## The memory image -/

/-- The memory image's closure, `build::{closure#5}::{closure#2}`, the `call` of its vtable and the serial path's
callee. -/
def memoryImageTrampoline : Label :=
  "_RNCNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout5builds3_0s0_0B9_"

/-- The job the memory image's dispatch publishes (lines 102516 to 102522): `⌊cells / 1024⌋` tasks, a block of
`1024` cells each. -/
def memoryImageJob [Kraken.Labels] (data vt : BitVec 64) (cells : Nat) : Job :=
  ⟨data, vt, cells / 1024, Kraken.label! memoryImageTrampoline⟩

/-- The memory image's environment (at `1344(%rsp)`, lines 102512 to 102515): the memory `x` (`&exec.mem`), the page
log's byte `pl`, a pair `q` (`pl` again and `&gpow`), the four columns' addresses at `cp`; `gp` the `Vec<F64>` `gpow`
(its buffer `gb`), the memory's pages at `pages` (their `Vec`'s buffer `pb`), the columns at `cols`. -/
structure MemoryImageEnv where
  data : BitVec 64
  x : BitVec 64
  pl : BitVec 64
  q : BitVec 64
  cp : BitVec 64
  gp : BitVec 64
  gb : BitVec 64
  pages : Nat → BitVec 64
  pb : BitVec 64
  cols : List (BitVec 64)

/-- What the memory image's closure reads, every byte its invariant states: the environment's 32 bytes, the page
log's byte, the pair, the columns' addresses, the memory's 32 bytes (its pages' `Vec` and its length, `CellsAt`), the
pages' buffer, each page, `gpow`'s `Vec`'s 24 bytes and its buffer, and the unwritten cell (`unwrittenCellTables`). -/
def memoryImageReads [Kraken.Labels] (y : MemoryImageEnv) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (gpow : Array K) : List (BitVec 64 × Nat) :=
  [(y.data, 32), (y.pl, 1), (y.q, 16), (y.cp, 32), (y.x, 32), (y.pb, 8 * mem.pages.size), (y.gp, 24),
    (y.gb, 8 * gpow.size), (addrOf unwrittenCellLabel, 32)] ++
    (List.range mem.pages.size).map fun p ↦ (y.pages p, 32 * 2 ^ pageLog)

/-- The memory image's invariant: the environment's words (`build`'s locals); the page log `pageLog`; the memory's
`cells` cells (`CellsAt`); `gpow`; the unwritten cell's 32 zero bytes; the four columns of `cells` words out of what
the closure reads. -/
def MemoryImageInv [Kraken.Labels] (y : MemoryImageEnv) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (gpow : Array K) (cells : Nat) (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d y.data 8 y.x.toNat ∧ ProverAsm.Runtime.WordAt d (y.data + 8#64) 8 y.pl.toNat ∧
    ProverAsm.Runtime.WordAt d (y.data + 16#64) 8 y.q.toNat ∧ ProverAsm.Runtime.WordAt d (y.data + 24#64) 8 y.cp.toNat ∧
    ProverAsm.Runtime.WordAt d y.pl 1 pageLog ∧ ProverAsm.Runtime.WordAt d y.q 8 y.pl.toNat ∧
    ProverAsm.Runtime.WordAt d (y.q + 8#64) 8 y.gp.toNat ∧ y.cols.length = 4 ∧
    (∀ c < 4, ProverAsm.Runtime.WordAt d (off y.cp (8 * c)) 8 (y.cols.getD c 0).toNat) ∧
    CellsAt d y.x mem y.pages y.pb ∧ VecAt d y.gp y.gb gpow.size ∧ KsAt d y.gb gpow.toList ∧
    BytesAt d (addrOf unwrittenCellLabel) (List.replicate 32 0) ∧
    ColumnsOut d y.cols cells (memoryImageReads y mem gpow)

/-- The memory image's bytes: the columns and what the closure reads. -/
def MemoryImageJ [Kraken.Labels] (y : MemoryImageEnv) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (gpow : Array K) (cells : Nat) (p : BitVec 64) : Prop :=
  InRegions (y.cols.map (fun c ↦ (c, 8 * cells)) ++ memoryImageReads y mem gpow) p

/-- **The memory image's closure meets the pool's contract** with `S` bytes of stack: block `b` writes cell `i`'s
three limbs and `gpow[count]` (`cellValues`, through its page) to the four columns, `i` in `[1024 b, 1024 (b + 1))`. -/
def MemoryImageJobSpec [Host] (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ T tbs y vt mem gpow cells Ready, JobSpec rt S T tbs off (memoryImageJob y.data vt cells) cell
    (MemoryImageInv y mem gpow cells) (MemoryImageJ y mem gpow cells) Ready
    (wordsEff y.cols 1024 cells fun c i ↦ kWord ((cellValues gpow (mem.page (i >>> pageLog)) i).toArray.getD c 0))
    Eq (fun _ ↦ [])

/-! ## The bytecode counters -/

/-- The bytecode counters' trampoline: the `call` of `parallel::fill`'s closure (`buildJobVtables`). -/
def countersTrampoline : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB4_10chunks_mutB13_NCINvB4_12for_each_mutB13_NCINvB4_4fillB13_NCNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout5builds3_0s1_0E0E0E0E0E0B4g_"

/-- The job the bytecode counters' dispatch publishes (lines 102798 to 102804): `⌈n / w⌉` tasks, `w` slots each. -/
def countersJob [Kraken.Labels] (data vt : BitVec 64) (w n : Nat) : Job :=
  ⟨data, vt, (n + w - 1) / w, Kraken.label! countersTrampoline⟩

/-- The bytecode counters' environment (`816(%rsp)`, lines 102730 to 102766): `data` to `e`, whose words are `e0` and
the view `v` of the column at `base`; `e0` to `f`, whose words are `g` and `h`, the chunk width's word; `g` to `k`,
whose words are `gp`, `gpow`'s `Vec` (its buffer `gb`), and `tr`, the trace (its `bytecode_count`'s buffer `bb`). -/
structure CountersEnv where
  data : BitVec 64
  e : BitVec 64
  e0 : BitVec 64
  v : BitVec 64
  f : BitVec 64
  g : BitVec 64
  h : BitVec 64
  k : BitVec 64
  gp : BitVec 64
  gb : BitVec 64
  tr : BitVec 64
  bb : BitVec 64
  base : BitVec 64

/-- What the bytecode counters' trampoline reads, every byte its invariant states: the environment's chain, the
view, `gpow`'s `Vec`'s 24 bytes and its buffer, `bytecode_count`'s `Vec`'s 24 bytes (at `192` in the trace) and its
buffer. -/
def countersReads (y : CountersEnv) (gpow : Array K) (bc : Array Nat) : List (BitVec 64 × Nat) :=
  [(y.data, 8), (y.e, 16), (y.e0, 8), (y.f, 16), (y.g, 8), (y.h, 8), (y.k, 16), (y.v, 24), (y.gp, 24),
    (y.gb, 8 * gpow.size), (off y.tr 192, 24), (y.bb, 4 * bc.size)]

/-- The bytecode counters' invariant: the environment's chain; the view of the `n` slots at `base`, `w > 0` a chunk,
and `w` at `h`; `gpow`; the trace's `bytecode_count` (`u32`s); the column out of what the trampoline reads. -/
def CountersInv (y : CountersEnv) (w n : Nat) (gpow : Array K) (bc : Array Nat) (d : DataMem) : Prop :=
  ProverAsm.Runtime.WordAt d y.data 8 y.e.toNat ∧ ProverAsm.Runtime.WordAt d y.e 8 y.e0.toNat ∧
    ProverAsm.Runtime.WordAt d (y.e + 8#64) 8 y.v.toNat ∧ ProverAsm.Runtime.WordAt d y.e0 8 y.f.toNat ∧
    ProverAsm.Runtime.WordAt d y.f 8 y.g.toNat ∧ ProverAsm.Runtime.WordAt d (y.f + 8#64) 8 y.h.toNat ∧
    ProverAsm.Runtime.WordAt d y.h 8 w ∧ ProverAsm.Runtime.WordAt d y.g 8 y.k.toNat ∧
    ProverAsm.Runtime.WordAt d y.k 8 y.gp.toNat ∧ ProverAsm.Runtime.WordAt d (y.k + 8#64) 8 y.tr.toNat ∧
    ChunksAt d y.v y.base w n ∧ 0 < w ∧ VecAt d y.gp y.gb gpow.size ∧ KsAt d y.gb gpow.toList ∧
    VecAt d (off y.tr 192) y.bb bc.size ∧ (∀ i (h : i < bc.size), U32At d (off y.bb (4 * i)) bc[i]) ∧
    ColumnsOut d [y.base] n (countersReads y gpow bc)

/-- The bytecode counters' bytes: the column and what the trampoline reads. -/
def CountersJ (y : CountersEnv) (n : Nat) (gpow : Array K) (bc : Array Nat) (p : BitVec 64) : Prop :=
  InRegions ((y.base, 8 * n) :: countersReads y gpow bc) p

/-- **The bytecode counters' trampoline meets the pool's contract** with `S` bytes of stack: slot `i` of the column
gets `gpow[bytecode_count[i]]`. -/
def BytecodeCountersJobSpec [Host] (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ T tbs y vt w n gpow bc Ready, JobSpec rt S T tbs off (countersJob y.data vt w n) cell (CountersInv y w n gpow bc)
    (CountersJ y n gpow bc) Ready (wordsEff [y.base] w n fun _ i ↦ kWord (gpow.getD (bc.getD i 0) 0)) Eq
    (fun _ ↦ [])

/-! ## The tables' vtables -/

/-- The tables of `tables::tables()` with their kinds: `[XOR, MUL, SET, DEREF, JUMP, KECCAK]`. -/
def tableKinds : List (TableVtable × TableKind) := tableVtables.zip ProverAsm.Model.Witness.Tables.tables

/-- **`Table::n_committed_columns`' contract**, each table's: a leaf that returns the table's column count in RAX,
memory changed only on the scratch stack. -/
def NCommittedSpec [Host] : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ S, Spec (Kraken.label! v.nCommitted) (fun m ↦ StackOk m S)
    (fun m m' ↦ Saved m m' ∧ (reg m' .rax).toNat = kind.nCommittedColumns ∧
      SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = m.df)

/-- `Table::padding`'s entry state (RDI the result's 24 bytes, RSI the table), with `S` bytes of stack: RSP `8` modulo
`16`, the direction flag clear; the runtime at `σ`; the result's bytes mapped, off the stack, none of the runtime's;
for `KECCAK`, its constants and `OUTPUT_WINDOWS` at their labels, none of the runtime's. -/
def PaddingPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (kind : TableKind) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    Regions σ m S [(reg m .rdi, 24)] ∧
    (kind = .keccak → TablesAt m S (keccakPaddingTables ++ keccakWindowsTables) ∧
      ∀ r ∈ tableRegions (keccakPaddingTables ++ keccakWindowsTables), ∀ i < r.2, ¬ σ.own (off r.1 i))

/-- `Table::padding`'s return: at RDI a `Vec<F64>` of the table's padding row (`TableKind.padding`), its capacity its
length, in a fresh heap block; memory changed only in the result and the runtime's; every live block kept. -/
def PaddingPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (kind : TableKind) (m m' : MachineData) :
    Prop :=
  ∃ σ' ptr, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ KeepsLive σ σ' ∧ m'.df = false ∧
    VecAt m'.dmem (reg m .rdi) ptr kind.padding.size ∧ UsizeAt m'.dmem (reg m .rdi) kind.padding.size ∧
    Fresh S σ σ' m m' ptr (8 * kind.padding.size) ∧ KsAt m'.dmem ptr kind.padding.toList

/-- **`Table::padding`'s contract**, each table's. -/
def PaddingSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ, SpecOrStop (Kraken.label! v.padding) (PaddingPre rt S σ kind)
    (PaddingPost rt S σ kind)

/-- A fill's arguments: the trace (its bytecode counts and `counts`, which the fill does not read but `TraceAt`
states), the memory (its pages at `pages`, their `Vec`'s buffer `pagesBuf`), `gpow`, the program's instructions, the
`KECCAK` input lanes, the table's height, the windows (each its address and length, `0` or the height), and the bytes
`reads` they are read from. -/
structure FillArgs where
  trace : ProverAsm.Model.Witness.Tables.Trace
  bytecodeCount : Array Nat
  counts : Nat
  mem : ProverAsm.Model.Witness.Columns.Memory
  pages : Nat → BitVec 64
  pagesBuf : BitVec 64
  gpow : Array K
  prog : Array ProverAsm.Model.Witness.Tables.Op
  inputs : Array K
  height : Nat
  windows : List (BitVec 64 × Nat)
  reads : BitVec 64 → Prop

namespace FillArgs

variable (a : FillArgs)

/-- The model's `FillCtx` of the arguments, with the table's padding row. -/
def ctx (kind : TableKind) : FillCtx :=
  ⟨a.trace, fun c ↦ (a.mem.cell c).word, a.gpow, a.prog, a.inputs, a.height, kind.padding⟩

/-- The model's `out`: a window of the height for each window, none for an empty one. -/
def out : Array (Array K) :=
  a.windows.toArray.map fun w ↦ if w.2 = 0 then #[] else Array.replicate a.height 0

/-- The windows' bytes. -/
def regions : List (BitVec 64 × Nat) := a.windows.map fun w ↦ (w.1, 8 * w.2)

end FillArgs

/-- `tables::FillCtx` at `c`, 104 bytes as the pinned compiler lays it out: the padding row (a `Vec<F64>`) at `0`, the
trace at `24`, the memory at `32`, `gpow` at `40` and `48`, the instructions at `56` and `64`, the `KECCAK` input lanes
at `72` and `80`, the height at `88` (`filled`, at `96`, is the fill's to write). -/
def FillCtxAt (d : DataMem) (c : BitVec 64) (kind : TableKind) (a : FillArgs) : Prop :=
  (∃ pp, VecAt d c pp kind.padding.size ∧ KsAt d pp kind.padding.toList) ∧
    (∃ ta : BitVec 64, UsizeAt d (off c 24) ta.toNat ∧ TraceAt d ta a.trace a.bytecodeCount a.counts) ∧
    (∃ ma : BitVec 64, UsizeAt d (off c 32) ma.toNat ∧ CellsAt d ma a.mem a.pages a.pagesBuf) ∧
    (∃ gb : BitVec 64, UsizeAt d (off c 40) gb.toNat ∧ UsizeAt d (off c 48) a.gpow.size ∧ KsAt d gb a.gpow.toList) ∧
    (∃ pb : BitVec 64, UsizeAt d (off c 56) pb.toNat ∧ UsizeAt d (off c 64) a.prog.size ∧
      ∀ i (h : i < a.prog.size), OpAt d (off pb (48 * i)) a.prog[i]) ∧
    (∃ ib : BitVec 64, UsizeAt d (off c 72) ib.toNat ∧ UsizeAt d (off c 80) a.inputs.size ∧
      KsAt d ib a.inputs.toList) ∧
    UsizeAt d (off c 88) a.height

/-- The windows' slices `&mut [MaybeUninit<F64>]` at `o`, 16 bytes each: the address, then the length. -/
def WindowsAt (d : DataMem) (o : BitVec 64) (ws : List (BitVec 64 × Nat)) : Prop :=
  ∀ i (h : i < ws.length), UsizeAt d (off o (16 * i)) ws[i].1.toNat ∧ UsizeAt d (off o (16 * i + 8)) ws[i].2

/-- `Table::fill`'s receiver: `Arith`'s `is_xor` byte; the others are zero-sized (the code does not read RDI). -/
def SelfAt (d : DataMem) (a : BitVec 64) : TableKind → Prop
  | .arith isXor => BytesAt d a [boolByte isXor]
  | _ => True

/-- `Table::fill`'s entry state (RDI the table, RSI the `FillCtx`, RDX and RCX the windows' slice), with `S` bytes of
stack, the direction flag clear, RSP `8` modulo `16`: the runtime at `σ`, the pool set up with the workers' scratches
`sc` (`FillCtx::runs` dispatches), the thread's `tls_index` at `tlsIndex` and its `IN_TASK` at `tb + dtpoff` clear; the
table's receiver; one window per committed column, each empty or of the height; the context and the windows'
slices, determined by the bytes `reads`, which are none of the runtime's, the stack's, the windows', `filled`'s, the
pool's, a scratch's, the GOT's, `IN_TASK`'s or `TABLES`'; the windows and `filled` pairwise apart, off the stack, none
of the runtime's (`Regions`), apart from the scratches; the fills' read-only data, `Cell::UNWRITTEN`, the round
constants, the jobs' vtables, the `TABLES` initializer's; `g_pow`'s `TABLES` built or not, off the stack, apart from the windows and `filled`; no thread has panicked;
the read-only data, `TABLES` and the counter none of the runtime's or the pool's; the pool's memory and the statics a
dispatch reads apart from what the call writes (`SharedApart`). -/
def TableFillPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb tlsIndex dtpoff : BitVec 64) (sc : Scratches) (kind : TableKind) (a : FillArgs)
    (m : MachineData) : Prop :=
  let ctx := reg m .rsi
  let gt := addrOf gPowTablesLabel
  let ws := a.regions ++ [(off ctx 96, 8)]
  let ro := tableRegions (tableFillTables ++ unwrittenCellTables) ++ [(ProverAsm.Statement.TranscriptTier.rcAddr,
    ProverAsm.Statement.TranscriptTier.rcSize), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (gt, 56)]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    Mapped m.dmem tlsIndex 16 ∧ ProverAsm.Runtime.WordAt m.dmem (tlsIndex + 8#64) 8 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + dtpoff) 1 0 ∧ SelfAt m.dmem (reg m .rdi) kind ∧
    (reg m .rcx).toNat = kind.nCommittedColumns ∧ a.windows.length = kind.nCommittedColumns ∧
    (∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) ∧
    FillCtxAt m.dmem ctx kind a ∧ WindowsAt m.dmem (reg m .rdx) a.windows ∧
    (∀ d, (∀ p, a.reads p → d.get? p = m.dmem.get? p) →
      FillCtxAt d ctx kind a ∧ WindowsAt d (reg m .rdx) a.windows) ∧
    (∀ p, a.reads p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions ws p ∧ ¬ PoolMem pool wp T m.dmem p ∧
      ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧ ¬ InRange (tb + dtpoff) 1 p ∧ ¬ InRange gt 56 p) ∧
    Regions σ m S ws ∧ ScratchPre T sc ws ∧
    TablesAt m S (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ∧
    ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧ VtablesAt m.dmem tableFillVtables ∧ GPowInitVtableAt m.dmem ∧
    GPowTablesAt σ m.dmem ∧ OffStack m S gt 56 ∧ RegionsApart [(gt, 56)] ws ∧
    PanicFree S (ws ++ sc.regions T) m ∧ RodataSafe σ pool wp T m.dmem ro ∧
    SharedApart σ S pool wp T cell sc (ws ++ [(gt, 56)]) m

/-- `Table::fill`'s return: the runtime and the pool after a dispatch (`DispatchPost`), memory changed only where
code that dispatches may write, in the windows, in `filled` and in `TABLES`; `IN_TASK` clear; `TABLES` built or not;
`filled` the column count (`fill_table`'s `assert_eq!`); each window of the height holding its column of the model's
`TableKind.fill`. -/
def TableFillPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb dtpoff : BitVec 64)
    (sc : Scratches) (kind : TableKind) (a : FillArgs) (m m' : MachineData) : Prop :=
  let ctx := reg m .rsi
  let cols := kind.fill (a.ctx kind) a.out
  ∃ σ', DispatchPost rt S σ σ' pool wp cell T sc
      (fun p ↦ InRegions a.regions p ∨ InRange (off ctx 96) 8 p ∨ InRange (addrOf gPowTablesLabel) 56 p) m.dmem m m' ∧
    ProverAsm.Runtime.WordAt m'.dmem (tb + dtpoff) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    UsizeAt m'.dmem (off ctx 96) kind.nCommittedColumns ∧
    ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height → KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList

/-- **`Table::fill`'s contract**, each table's, on a pool whose dispatcher's `WORKER_ID` is at `cell`, its block of
thread-local storage at `tb` (`IN_TASK` at its `dtpoff`, the `tls_index` at `tlsIndex`) and `SCRATCH` at its
`@DTPOFF` `off`. -/
def TableFillSpec [Host] (rt : Runtime) (S : Nat) (cell tb tlsIndex dtpoff : BitVec 64) (off : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill) (TableFillPre rt S σ T pool wp cell tb tlsIndex dtpoff sc kind a)
      (TableFillPost rt S σ T pool wp cell tb dtpoff sc kind a)

/-! ## `split_stack`'s sort -/

/-- `core::slice::sort::unstable::ipnsort` on `split_stack`'s `(usize, Placement)` pairs, keyed by `p.index`. -/
def ipnsortLabel : Label :=
  "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort8unstable7ipnsortTjNtNtCs2L9M1WNSt1a_8verifier11multilinear9PlacementENCINvMB6_SBT_20sort_unstable_by_keyyNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks_0E0EB2q_"

/-- The pairs `xs` at `a`, 24 bytes each: the two words of `(usize, variables)` and the key `index` at `16`; not
wrapping around. -/
def PairsAt (d : DataMem) (a : BitVec 64) (xs : List (Nat × Nat × Nat)) : Prop :=
  NoWrap a (24 * xs.length) ∧ ∀ i (h : i < xs.length), ProverAsm.Runtime.WordAt d (off a (24 * i)) 8 xs[i].1 ∧
    ProverAsm.Runtime.WordAt d (off a (24 * i + 8)) 8 xs[i].2.1 ∧ ProverAsm.Runtime.WordAt d (off a (24 * i + 16)) 8 xs[i].2.2

/-- `ipnsort`'s entry state (RDI the slice, RSI its length), with `S` bytes of stack: the runtime at `σ`; the pairs;
the slice off the stack, none of the runtime's (`Regions`); the direction flag clear. -/
def IpnsortPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List (Nat × Nat × Nat))
    (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ PairsAt m.dmem (reg m .rdi) xs ∧ (reg m .rsi).toNat = xs.length ∧
    Regions σ m S [(reg m .rdi, 24 * xs.length)] ∧ m.df = false

/-- `ipnsort`'s return: memory changed only in the slice, which holds a permutation of the pairs sorted by their keys;
the runtime owns nothing of it; the live blocks kept; the direction flag clear. -/
def IpnsortPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List (Nat × Nat × Nat))
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  ∃ σ' ys, RtPost rt S σ σ' (InRange a (24 * xs.length)) m m' ∧ σ'.live = σ.live ∧
    (∀ p, InRange a (24 * xs.length) p → ¬ σ'.own p) ∧ PairsAt m'.dmem a ys ∧ ys.Perm xs ∧
    ys.Pairwise (fun x y ↦ x.2.2 ≤ y.2.2) ∧ m'.df = false

/-- **`ipnsort`'s contract.** -/
def IpnsortSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ xs, SpecOrStop (Kraken.label! ipnsortLabel) (IpnsortPre rt S σ xs) (IpnsortPost rt S σ xs)

/-! ## The fragment -/

/-- **The build's contract**, as a fragment of `cpu::prove_execution` from `start` to `stop`, the dispatcher's
`WORKER_ID` at `cell`, its block of thread-local storage at `tb` (`IN_TASK` at its `dtpoff`, the `tls_index` at
`tlsIndex`) and `SCRATCH` at its `@DTPOFF` `off`: under the contracts of the jobs' trampolines (`g_powers`', the pad
tail's, the memory image's, the bytecode counters', `Sj` bytes of stack; the memory image's closure, called directly,
taking `8` more), of `run`'s `lanes` closure and `linear` (`Sl`), of `block_lanes_into` (`Sb`), of the tables'
`n_committed_columns`, `padding` (`Sp`) and `fill` (`Sf`), and of `ipnsort` (`Ss`), each call taking `8` more. -/
def BuildSpec [Host] (rt : Runtime) (S Sj Sl Sb Sp Sf Ss : Nat) (cell tb tlsIndex dtpoff : BitVec 64) (off : Nat)
    (start stop : Int64) (loc : BuildLoc) : Prop :=
  Sb + 8 ≤ S → Sj + 8 ≤ S → Sp + 8 ≤ S → Sf + 8 ≤ S → Ss + 8 ≤ S →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    TableFillSpec rt Sf cell tb tlsIndex dtpoff off → IpnsortSpec rt Ss →
    ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop start stop (BuildPre rt S σ T pool wp cell tb tlsIndex dtpoff sc loc a)
        (BuildPost rt S σ T pool wp cell tb dtpoff sc loc a)

end ProverAsm.Contract.Layout

end
