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
- **the fills' jobs** (`FillJobSpec`), each table's `FillCtx::runs` trampoline's contract (`JobSpec`) on its
  environment (`FillEnvAt`, `FillInv`), its effect the model's columns in blocks of `RUN` rows (`fillEff`), up to a
  claim's building `TABLES` (`FillSame`), its heap `TABLES`' buffers (`gPowBlocks`);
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
open ProverAsm.Statement (TablesAt TableDataAt tableRegions vtableRegions dispatchVtables RodataSafe tlsIndexRegions)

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
length, in a fresh heap block; memory changed only in the result and the runtime's; the runtime given nothing
(`NoGift`: the result's 24 bytes are the caller's); the row's block the only new live one (each `padding` makes one
`calloc` of its row's constant size, then returns: 15 words for `XOR` and `MUL` (`Arith`, assembly line 173447), 8
for `SET` (171981), 15 for `DEREF` (170100), 14 for `JUMP` (166916), 137 for `KECCAK` (163141)). -/
def PaddingPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (kind : TableKind) (m m' : MachineData) :
    Prop :=
  ∃ σ' ptr, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧
    σ'.live = (ptr, 8 * kind.padding.size) :: σ.live ∧ m'.df = false ∧
    VecAt m'.dmem (reg m .rdi) ptr kind.padding.size ∧ UsizeAt m'.dmem (reg m .rdi) kind.padding.size ∧
    Fresh S σ σ' m m' ptr (8 * kind.padding.size) ∧ KsAt m'.dmem ptr kind.padding.toList

/-- **`Table::padding`'s contract**, each table's. -/
def PaddingSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ, SpecOrStop (Kraken.label! v.padding) (PaddingPre rt S σ kind)
    (PaddingPost rt S σ kind)

/-- A table's trace rows' count. -/
def fillRows (kind : TableKind) (tr : ProverAsm.Model.Witness.Tables.Trace) : Nat :=
  match kind with
  | .arith isXor => (if isXor then tr.xor else tr.mul).size
  | .set => tr.set.size
  | .deref => tr.deref.size
  | .jump => tr.jump.size
  | .keccak => tr.keccak.size

/-- The offset in `Trace` of a table's rows (`TraceAt`). -/
def traceRowsOff : TableKind → Nat
  | .arith isXor => if isXor then 0 else 32
  | .set => 64
  | .deref => 96
  | .jump => 128
  | .keccak => 160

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

/-- The windows' bytes. An empty window (`&mut []`, its address any: a dangling pointer) is a region of `0`
bytes, which `TableFillPre` drops (`RegionsNonempty`). -/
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

/-- The read-only data a fill's claims read: the fills' tables (`tableFillTables`, `Cell::UNWRITTEN`, the round
constants' `keccakFTables`), the round constants, `TABLES`' initializer's vtable's `call_mut` slot. -/
def fillRodata [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tableRegions (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
      (addrOf gPowInitVtableLabel, 40)]

/-- **The fills' read-only data as the image places it**: the fill tables, `KECCAK`'s round constants' tables, the
round constants and `TABLES`' initializer's vtable do not wrap around and are apart from `TABLES`' 56 bytes. A fact of
the placed image alone (the prover's placement proves it for the concrete image). -/
def FillRodataPlaced [Kraken.Labels] : Prop :=
  ∀ r ∈ tableRegions (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
        (addrOf gPowInitVtableLabel, 40)],
    NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ InRange (addrOf gPowTablesLabel) 56 (r.1 + BitVec.ofNat 64 i)

/-- `Table::fill`'s entry state (RDI the table, RSI the `FillCtx`, RDX and RCX the windows' slice), with `S` bytes of
stack, the direction flag clear, RSP `8` modulo `16`: the runtime at `σ`, the pool set up with the workers' scratches
`sc` (`FillCtx::runs` dispatches), the thread's `tls_index` at `inTaskTlsIndexLabel` and its `IN_TASK` at
`tb + addrOf inTaskDtpoffLabel` clear; the
table's receiver; one window per committed column (a nonempty window not of the height makes `FillCtx::runs`'
`assert_eq!(out[c].len(), n)` panic, `crates/prover/lean_vm_core/src/tables.rs:165`, so the call may stop); the
context's 96 bytes, the windows' slices, the trace's word of the table's rows' count, the padding row's words and,
for `Arith`, the receiver's `is_xor` byte (the fill reads them before it dispatches; `Arith`'s reads its byte after its
stack probe, so it must be off the stack), the first two not wrapping around, among the bytes `reads`, which
determine the context and the slices, are data memory and are none of the runtime's, the stack's, the windows', `filled`'s, `IN_TASK`'s, the pool's, a scratch's, the GOT's,
`TABLES`' or its buffers'; for `KECCAK`, the input lanes `25` at least per row of the height (`FillInv`'s); the windows, `filled` and `IN_TASK` (the bytes the fill writes, `ws`) data memory, the
nonempty ones pairwise apart, off the stack, none of the runtime's (`RegionsNonempty`), apart from the scratches, and so are the jobs' vtables and `TABLES`' initializer's
(`vtableRegions`, read after the claims' allocations: `drain` the jobs', `Once::call` the initializer's), and so is
the `tls_index` (`__tls_get_addr` reads it after the fill wrote its frame); the scratches holding a byte off the
stack (`RegionsOffStack`: the dispatch writes the frame and the pool's next one reads them); the fills' read-only data, `Cell::UNWRITTEN`, the round
constants, the jobs' vtables, the `TABLES` initializer's; `g_pow`'s `TABLES` built or not, off the stack, apart from `ws`, its buffers too (so apart from
the environment the fill writes in its frame before it dispatches); no thread has panicked, and the counter is apart from `ws`, the read-only
data, the vtables, `TABLES` and the scratches (`PanicFree`, `rd`: `ro` but the counter);
the read-only data, the vtables, `TABLES` and the counter none of the runtime's or the pool's (`RodataSafe`); the
bytes the job's claims read besides the arguments (the fills' read-only data with `KECCAK`'s round constants' tables,
the round constants, `TABLES`' initializer's vtable, `TABLES`' 56 bytes and its buffers) off the runtime's state and
the workers' scratches (`OffRt`, as `drain`'s and the trampolines' contracts ask of the job's bytes and heap), off
the stack and apart from `ws`, the read-only data not wrapping around and apart from `TABLES`' 56 bytes
(`FillRodataPlaced`, the placed image's): the statics by the placed image, the buffers because no scratch line is one of them (before `TABLES` is
built, `gPowBlocks m` is empty, so the buffers' half is vacuous); `TABLES`' buffers apart from the fills' read-only data
(`fillRodata`) and from `TABLES`' 56 bytes (vacuous before `TABLES` is built); the pool's memory and the statics a
dispatch reads apart from what the call writes (`SharedApart`). -/
def TableFillPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (kind : TableKind) (a : FillArgs)
    (m : MachineData) : Prop :=
  let ctx := reg m .rsi
  let gt := addrOf gPowTablesLabel
  let ws := a.regions ++ [(off ctx 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)]
  let vt := vtableRegions (dispatchVtables tableFillVtables ++ [(gPowInitVtableLabel, 40)])
  let ro := tableRegions (tableFillTables ++ unwrittenCellTables) ++ vt ++ [(ProverAsm.Statement.TranscriptTier.rcAddr,
    ProverAsm.Statement.TranscriptTier.rcSize), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (gt, 56)]
  let rd := tableRegions (tableFillTables ++ unwrittenCellTables) ++ vt ++ [(ProverAsm.Statement.TranscriptTier.rcAddr,
    ProverAsm.Statement.TranscriptTier.rcSize), (gt, 56)]
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ ProverAsm.Runtime.WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ SelfAt m.dmem (reg m .rdi) kind ∧
    (reg m .rcx).toNat = kind.nCommittedColumns ∧ a.windows.length = kind.nCommittedColumns ∧
    FillCtxAt m.dmem ctx kind a ∧ WindowsAt m.dmem (reg m .rdx) a.windows ∧
    NoWrap ctx 96 ∧ NoWrap (reg m .rdx) (16 * kind.nCommittedColumns) ∧
    (∀ i < 96, a.reads (off ctx i)) ∧ (∀ i < 16 * kind.nCommittedColumns, a.reads (off (reg m .rdx) i)) ∧
    (∀ x, kind = .arith x → a.reads (reg m .rdi)) ∧
    (∀ ta : BitVec 64, UsizeAt m.dmem (off ctx 24) ta.toNat → ∀ i < 8, a.reads (off ta (traceRowsOff kind + 24 + i))) ∧
    (∀ pp : BitVec 64, UsizeAt m.dmem (off ctx 8) pp.toNat → ∀ i < 8 * kind.padding.size, a.reads (off pp i)) ∧
    (∀ d, (∀ p, a.reads p → d.get? p = m.dmem.get? p) →
      FillCtxAt d ctx kind a ∧ WindowsAt d (reg m .rdx) a.windows) ∧
    (∀ p, a.reads p → (m.dmem.get? p).isSome) ∧
    (kind = .keccak → 25 * a.height ≤ a.inputs.size) ∧
    (∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) ∧ fillRows kind a.trace ≤ a.height ∧
    (∀ p, a.reads p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRegions ws p ∧ ¬ PoolMem pool wp T m.dmem p ∧
      ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧ ¬ InRange gt 56 p ∧ ¬ InRegions (gPowBlocks m.dmem) p) ∧
    RegionsNonempty σ m S (ws ++ vt ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ∧
    (∀ r ∈ ws, Mapped m.dmem r.1 r.2) ∧ ScratchPre T sc (ws ++ vt) ∧ RegionsOffStack m S (sc.regions T) ∧
    TablesAt m S (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ∧
    ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧ VtablesAt m.dmem tableFillVtables ∧ GPowInitVtableAt m.dmem ∧
    GPowTablesAt σ m.dmem ∧ OffStack m S gt 56 ∧ RegionsApart [(gt, 56)] ws ∧ RegionsApart (gPowBlocks m.dmem) ws ∧
    (∀ b ∈ gPowBlocks m.dmem, OffStack m S b.1 b.2) ∧
    PanicFree S (ws ++ rd ++ sc.regions T) m ∧ RodataSafe σ pool wp T m.dmem ro ∧
    (∀ p, InRegions (tableRegions (tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
          (addrOf gPowInitVtableLabel, 40), (gt, 56)] ++ gPowBlocks m.dmem) p →
      OffRt σ T sc.tbs sc.off sc.lines p ∧ ¬ scratchRet m S p ∧ ¬ InRegions ws p) ∧
    FillRodataPlaced ∧ RegionsApart (gPowBlocks m.dmem) (fillRodata ++ [(gt, 56)]) ∧
    SharedApart σ S pool wp T cell sc (ws ++ [(gt, 56)] ++ vt) m

/-- A byte the context determines is not `IN_TASK`'s: `IN_TASK`'s byte is among `TableFillPre`'s `ws`. -/
theorem not_inTask_of_ws {a : FillArgs} {ctx it p : BitVec 64}
    (h : ¬ InRegions (a.regions ++ [(off ctx 96, 8), (it, 1)]) p) : ¬ InRange it 1 p :=
  fun hp ↦ h ⟨(it, 1), List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hp⟩

/-- `Table::fill`'s return: the runtime and the pool after a dispatch (`DispatchPost`), memory changed only where
code that dispatches may write, in the windows, in `filled` and, when it was not built at the entry, in `TABLES`;
`IN_TASK` clear; `TABLES` built or not;
`filled` the column count (`fill_table`'s `assert_eq!`); every window empty or of the height (`FillCtx::runs`'
`assert_eq!(out[c].len(), n)` for a nonempty window, `crates/prover/lean_vm_core/src/tables.rs:165`, before it
returns); each window of the height holding its column of the model's
`TableKind.fill`. The writes include `TABLES`' buffers after the call (`gPowBlocks`) when `TABLES` was not built at
the entry (`TablesBuilt`): a claim that builds `TABLES` writes them in blocks the call allocates and keeps
(`GPowBuiltFresh`: each was not live at the entry, or was a worker's scratch line there); a call that finds it built writes neither `TABLES` nor its buffers
(`OnceLock::get_or_init` on a complete `Once` returns the value without a write). -/
def TableFillPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (kind : TableKind) (a : FillArgs) (m m' : MachineData) : Prop :=
  let ctx := reg m .rsi
  let cols := kind.fill (a.ctx kind) a.out
  ∃ σ', DispatchPost rt S σ σ' pool wp cell T sc
      (fun p ↦ InRegions a.regions p ∨ InRange (off ctx 96) 8 p ∨
        (¬ TablesBuilt m.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 p ∨ InRegions (gPowBlocks m'.dmem) p)))
      m.dmem m m' ∧
    ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    GPowBuiltFresh σ T sc.lines m.dmem m'.dmem ∧
    UsizeAt m'.dmem (off ctx 96) kind.nCommittedColumns ∧ (∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) ∧
    ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height → KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList

/-- **`Table::fill`'s contract**, each table's, on a pool whose dispatcher's `WORKER_ID` is at `cell`, its block of
thread-local storage at `tb` (`IN_TASK` at `tb + addrOf inTaskDtpoffLabel`, the `tls_index` at
`inTaskTlsIndexLabel`) and `SCRATCH` at its `@DTPOFF` `off`. -/
def TableFillSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill) (TableFillPre rt S σ T pool wp cell tb sc kind a)
      (TableFillPost rt S σ T pool wp cell tb sc kind a)

/-! ## The fills' jobs -/

/-- The index in `tableFillVtables` of a table's fill's job: `XOR` and `MUL` share `Arith`'s. -/
def fillVtableIdx : TableKind → Nat
  | .arith _ => 0
  | .set => 1
  | .deref => 2
  | .jump => 3
  | .keccak => 4

/-- The trampoline of the job a table's fill publishes, `FillCtx::runs`' `for_each_chunk` closure
(`tableFillVtables`). -/
def fillTrampoline (kind : TableKind) : Label := (tableFillVtables.getD (fillVtableIdx kind) default).2

/-- The job a table's fill publishes: the environment `data`, the vtable, one task a block of `RUN` (`32`) rows of
the height. -/
def fillJob [Kraken.Labels] (kind : TableKind) (data vt : BitVec 64) (height : Nat) : Job :=
  ⟨data, vt, (height + ProverAsm.Model.Witness.Tables.runRows - 1) / ProverAsm.Model.Witness.Tables.runRows,
    Kraken.label! (fillTrampoline kind)⟩

/-- A fill's job's environment (`FillCtx::runs`, in the fill's frame): at `data` the addresses of the height's word
`hp`, the padding block `pad` (`[[F64; RUN]; N]`), the rows' count's word `np`, the closure `clo` and the windows'
array `wo`; the context `ctx`, its trace `ta`; the closure's slots: `cs`, per kind, `XOR`, `MUL`, `SET`, `DEREF`: the
word holding `ctx`; `JUMP`: a copy of the instructions' slice, `ctx`'s 16 bytes at `56`; `KECCAK`: the fill's local
copy of the height (`let height = ctx.height`), a copy of `hp`'s word; and `ms` (`JUMP`: a copy of the memory's word,
`ctx`'s at `32`). -/
structure FillEnv where
  data : BitVec 64
  hp : BitVec 64
  pad : BitVec 64
  np : BitVec 64
  clo : BitVec 64
  wo : BitVec 64
  ctx : BitVec 64
  ta : BitVec 64
  cs : BitVec 64
  ms : BitVec 64

/-- The closure a fill hands `runs`, as the pinned compiler lays it out: `cols`' closures (`XOR`, `MUL`, `SET`,
`DEREF`) the word `cs` holding `ctx` and the table's rows (`ta + traceRowsOff`); `JUMP`'s the rows, `cs`, `ms` and
`ctx`; `KECCAK`'s `ctx` and `cs`, the height's word it captures by reference (`let height = ctx.height`, a copy of
`hp`'s): `KeccakTable::fill` builds it at `56(%rsp)` as `[ctx, 40(%rsp)]`, and the block closure reads the height
through its second word (`FillJobKeccak.code`'s directives 93 and 107). -/
def FillClosureAt (d : DataMem) (kind : TableKind) (y : FillEnv) : Prop :=
  match kind with
  | .jump =>
    ProverAsm.Runtime.WordAt d y.clo 8 (off y.ta 128).toNat ∧ ProverAsm.Runtime.WordAt d (off y.clo 8) 8 y.cs.toNat ∧
      ProverAsm.Runtime.WordAt d (off y.clo 16) 8 y.ms.toNat ∧ ProverAsm.Runtime.WordAt d (off y.clo 24) 8 y.ctx.toNat ∧
      (∀ i < 16, d.get? (off y.cs i) = d.get? (off y.ctx (56 + i))) ∧
      ∀ i < 8, d.get? (off y.ms i) = d.get? (off y.ctx (32 + i))
  | .keccak =>
    ProverAsm.Runtime.WordAt d y.clo 8 y.ctx.toNat ∧ ProverAsm.Runtime.WordAt d (off y.clo 8) 8 y.cs.toNat ∧
      ∀ i < 8, d.get? (off y.cs i) = d.get? (off y.hp i)
  | kind =>
    ProverAsm.Runtime.WordAt d y.clo 8 y.cs.toNat ∧ ProverAsm.Runtime.WordAt d y.cs 8 y.ctx.toNat ∧
      ProverAsm.Runtime.WordAt d (off y.clo 8) 8 (off y.ta (traceRowsOff kind)).toNat

/-- The closure's bytes. -/
def fillClosureRegions (kind : TableKind) (y : FillEnv) : List (BitVec 64 × Nat) :=
  match kind with
  | .jump => [(y.clo, 32), (y.cs, 16), (y.ms, 8)]
  | .keccak => [(y.clo, 16), (y.cs, 8)]
  | _ => [(y.clo, 16), (y.cs, 8)]

/-- The environment's bytes: its five words, the height's and the count's words, the padding block (`RUN` words a
column), the windows' array (16 bytes a column), the context's fields (`FillCtxAt`'s 96 bytes, which `FillEnvAt`'s
trace word and `JUMP`'s closure's copies read; `filled`, at `96`, is the fill's), the closure's. -/
def fillEnvRegions (kind : TableKind) (y : FillEnv) : List (BitVec 64 × Nat) :=
  [(y.data, 40), (y.hp, 8), (y.pad, 8 * ProverAsm.Model.Witness.Tables.runRows * kind.nCommittedColumns), (y.np, 8),
    (y.wo, 16 * kind.nCommittedColumns), (y.ctx, 96)] ++ fillClosureRegions kind y

/-- The environment as the fill writes it before its dispatch: the five addresses; the height; the table's rows'
count; the context's trace at `ta`; the closure; column `c` of the padding block `RUN` copies of the padding row's
`c`; entry `i` of the windows' array its window's tag byte (`1` for a window of the height, `0` for none) and, for a
window of the height, its address at `8`. -/
def FillEnvAt (d : DataMem) (kind : TableKind) (y : FillEnv) (a : FillArgs) : Prop :=
  ProverAsm.Runtime.WordAt d y.data 8 y.hp.toNat ∧ ProverAsm.Runtime.WordAt d (off y.data 8) 8 y.pad.toNat ∧
    ProverAsm.Runtime.WordAt d (off y.data 16) 8 y.np.toNat ∧ ProverAsm.Runtime.WordAt d (off y.data 24) 8 y.clo.toNat ∧
    ProverAsm.Runtime.WordAt d (off y.data 32) 8 y.wo.toNat ∧ UsizeAt d y.hp a.height ∧
    UsizeAt d y.np (fillRows kind a.trace) ∧ UsizeAt d (off y.ctx 24) y.ta.toNat ∧ FillClosureAt d kind y ∧
    (∀ c < kind.nCommittedColumns, KsAt d (off y.pad (8 * ProverAsm.Model.Witness.Tables.runRows * c))
      (List.replicate ProverAsm.Model.Witness.Tables.runRows (kind.padding.getD c 0))) ∧
    ∀ i (h : i < a.windows.length), ProverAsm.Runtime.WordAt d (off y.wo (16 * i)) 1 (if a.windows[i].2 = 0 then 0 else 1) ∧
      (a.windows[i].2 ≠ 0 → UsizeAt d (off y.wo (16 * i + 8)) a.windows[i].1.toNat)

/-- The bytes a fill's claims read: the environment's (`fillEnvRegions`, every byte `FillEnvAt` states), the
context's (the bytes `reads`, which determine `FillCtxAt`), the read-only data (`fillRodata`: the tables, the round
constants, the initializer's vtable), `TABLES`' 56 bytes. `TABLES`' buffers, once built, are no fixed bytes: they
are the job's heap (`gPowBlocks`, `FillJobSpec`'s `H`), which `HeapReads` lets the claims read. -/
def FillReads [Kraken.Labels] (kind : TableKind) (y : FillEnv) (a : FillArgs) (p : BitVec 64) : Prop :=
  InRegions (fillEnvRegions kind y ++ fillRodata) p ∨ a.reads p ∨ InRange (addrOf gPowTablesLabel) 56 p

/-- The windows of the height, each with its column of the model's `TableKind.fill`. -/
def fillCols (kind : TableKind) (a : FillArgs) : List (BitVec 64 × Array K) :=
  ((a.windows.zip (kind.fill (a.ctx kind) a.out).toList).filter (·.1.2 ≠ 0)).map fun x ↦ (x.1.1, x.2)

/-- **A fill's claims' effect**: task `t` writes rows `[32 t, min (32 (t + 1)) height)` of each window of the
height, the model's column (`fillCols`); empty windows are not written. Building `TABLES`, which a claim may do on
the way (`FillCtx::g_at` past `gpow`), is no part of it: `FillSame` relates the memories before and after. -/
def fillEff (kind : TableKind) (a : FillArgs) : Claim → DataMem → DataMem :=
  wordsEff ((fillCols kind a).map (·.1)) ProverAsm.Model.Witness.Tables.runRows a.height
    fun c j ↦ kWord (((fillCols kind a).getD c default).2.getD j 0)

/-- A fill's job's bytes: the windows and what the claims read. -/
def FillJ [Kraken.Labels] (kind : TableKind) (y : FillEnv) (a : FillArgs) (p : BitVec 64) : Prop :=
  InRegions a.regions p ∨ FillReads kind y a p

/-- The windows of the height's bytes, the ones a fill's claims write. -/
def fillColRegions (kind : TableKind) (a : FillArgs) : List (BitVec 64 × Nat) :=
  (fillCols kind a).map fun x ↦ (x.1, 8 * a.height)

/-- **A memory of a fill's dispatch from `d0`**: `TABLES` in place, built or not (`GPowTablesMem`), its buffers apart
from the job's bytes (`FillJ`) and the windows of the height; every byte but `TABLES`' 56, its buffers' and the
windows' `d0`'s; with `TABLES` built in `d0`, every byte but the windows' `d0`'s; and with `TABLES` not built in
`d0`, its buffers' bytes `Fresh`. `d0` is the memory at the dispatch's start: the claims write only the windows, a
claim that builds `TABLES` writes its 56 bytes and buffers it allocates, wherever the allocator puts them, and a claim
that finds `TABLES` built only reads it (`OnceLock::get_or_init` on a complete `Once` returns the value without a
write). `Fresh` is the memory the runtime could hand out at the dispatch's start (the pool's `JobSpecIn`'s `Fresh`,
`RtMem` there), so the buffers a claim allocates come from it. -/
def FillRel [Kraken.Labels] (kind : TableKind) (y : FillEnv) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 d : DataMem) : Prop :=
  GPowTablesMem (fun b ↦ ∀ i < b.2, ¬ FillJ kind y a (b.1 + BitVec.ofNat 64 i) ∧
      ¬ InRegions (fillColRegions kind a) (b.1 + BitVec.ofNat 64 i)) d ∧
    (∀ q, ¬ InRange (addrOf gPowTablesLabel) 56 q → ¬ InRegions (gPowBlocks d) q →
      ¬ InRegions (fillColRegions kind a) q → d.get? q = d0.get? q) ∧
    (TablesBuilt d0 → ∀ q, ¬ InRegions (fillColRegions kind a) q → d.get? q = d0.get? q) ∧
    (¬ TablesBuilt d0 → ∀ b ∈ gPowBlocks d, ∀ i < b.2, Fresh (b.1 + BitVec.ofNat 64 i))

/-- **A fill's job's `Same`**, for the dispatch from `d0`: equal, or both memories of the dispatch from `d0`
(`FillRel`) with the same windows. `Same d d'` relates the claims' sequential run `d` (some order of the claims,
`runClaims`) to the concurrent run `d'` at the same point of the linearization. They differ only in `TABLES`: a
claim may build it (`FillCtx::g_at` past `gpow`, which runs `Once::call`), and the claims' effect (`fillEff`) does
not. `TABLES` is built once, by the claim that runs the initializer; its buffers are where the allocator put them,
which depends on the order of the claims; and a claim that reads `TABLES` reads it only after an acquire load of
the `Once` word `0`, after the build. So both runs agree with `d0` but at `TABLES`' 56 bytes, at each one's own
buffers and at the windows, where both hold the model's columns. Anchoring both at `d0`, not to each other, makes
`Same` an equivalence: the bytes under one run's buffers are `d0`'s in the other. -/
def FillSame [Kraken.Labels] (kind : TableKind) (y : FillEnv) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 d d' : DataMem) : Prop :=
  d = d' ∨ FillRel kind y a Fresh d0 d ∧ FillRel kind y a Fresh d0 d' ∧
    ∀ q, InRegions (fillColRegions kind a) q → d.get? q = d'.get? q

theorem fillSame_refl [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 : DataMem}
    (d : DataMem) : FillSame kind y a Fresh d0 d d :=
  .inl rfl

theorem fillSame_symm [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 d d' : DataMem}
    (h : FillSame kind y a Fresh d0 d d') : FillSame kind y a Fresh d0 d' d := by
  rcases h with rfl | ⟨h1, h2, hw⟩
  · exact .inl rfl
  · exact .inr ⟨h2, h1, fun q hq ↦ (hw q hq).symm⟩

theorem fillSame_trans [Kraken.Labels] {kind : TableKind} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {d0 d d' d'' : DataMem}
    (h : FillSame kind y a Fresh d0 d d') (h' : FillSame kind y a Fresh d0 d' d'') : FillSame kind y a Fresh d0 d d'' := by
  rcases h with rfl | ⟨h1, h2, hw⟩
  · exact h'
  · rcases h' with rfl | ⟨-, h3, hw'⟩
    · exact .inr ⟨h1, h2, hw⟩
    · exact .inr ⟨h1, h3, fun q hq ↦ (hw q hq).trans (hw' q hq)⟩

/-- **A fill's job's invariant** in the dispatch from `d0`: the environment (`FillEnvAt`); the context (`FillCtxAt`),
determined by the bytes `reads`; one window per committed column, each empty or of the height; the read-only data
and the round constants; `TABLES`' initializer's vtable; a memory of the dispatch from `d0` (`FillRel`: `TABLES` in
place, built or not, its buffers apart from the job's bytes and the windows); what the claims read mapped, not
wrapping around, and but for `TABLES`' 56 bytes apart from them; the windows of the height mapped, not wrapping
around, pairwise apart and apart from what the claims read; for `KECCAK`, the input lanes `25` at least per row of
the height (the fill's lane `l` of row `x` at `l · height + x`, an index below `2^64`). -/
def FillInv [Kraken.Labels] (kind : TableKind) (y : FillEnv) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 d : DataMem) : Prop :=
  FillEnvAt d kind y a ∧ FillCtxAt d y.ctx kind a ∧
    (∀ d', (∀ p, a.reads p → d'.get? p = d.get? p) → FillCtxAt d' y.ctx kind a) ∧
    a.windows.length = kind.nCommittedColumns ∧ (∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) ∧
    (∀ t ∈ tableFillTables ++ unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables, TableDataAt d t) ∧
    ProverAsm.Statement.TranscriptTier.RcAt d ∧ GPowInitVtableAt d ∧ FillRel kind y a Fresh d0 d ∧
    (∀ r ∈ fillEnvRegions kind y ++ fillRodata, NoWrap r.1 r.2) ∧
    (∀ p, FillReads kind y a p → (d.get? p).isSome) ∧
    (∀ p, InRegions (fillEnvRegions kind y ++ fillRodata) p ∨ a.reads p →
      ¬ InRange (addrOf gPowTablesLabel) 56 p) ∧
    ColumnsOut d ((fillCols kind a).map (·.1)) a.height [] ∧
    (∀ p, InRegions (fillColRegions kind a) p → ¬ FillReads kind y a p) ∧
    (kind = .keccak → 25 * a.height ≤ a.inputs.size)

/-- **The fills' trampolines meet the pool's contract** with `S` bytes of stack, each table's (`tableKinds`): on
every job of the fill's environment `y` and arguments `a`, in the dispatch from every `d0`, with the effect `fillEff`
up to `FillSame`, the job's heap `TABLES`' buffers (`gPowBlocks`), once built (`JobSpec`'s pre and post); and the
claim keeps no block it was handed but `TABLES`' buffers and the scratch lines: each block live after the claim that
was not live before it or was a scratch line then is a buffer of `TABLES` after it or a scratch line after it (the
statement's `NewLiveIn σ σ' T lines lines' (gPowBlocks m'.dmem)`); and the claim's heap only grows, a built
`TABLES` keeping its buffers (`HeapMono gPowBlocks m m'`). Both inline until the join: JOIN: NewLiveIn, HeapMono
(a-absorbsegs). The only call of a fill's claim that keeps a block is `OnceLock::initialize`'s build of `TABLES`. -/
def FillJobSpec [Host] (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ T tbs y vt a Fresh d0 Ready c,
    ClaimOf T (fillJob kind y.data vt a.height).tasks c → ∀ σ lines,
    SpecOrStop (fillJob kind y.data vt a.height).entry
      (fun m ↦ ClaimPre S (fillJob kind y.data vt a.height) cell (FillInv kind y a Fresh d0) (FillJ kind y a) Ready c m ∧
        HeapPre S σ T tbs off lines gPowBlocks m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, FillJ kind y a p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
      (fun m m' ↦ ∃ σ' lines', ClaimPost S (fillEff kind a) (FillSame kind y a Fresh d0) σ σ' T lines lines' c m m' ∧
        RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' gPowBlocks m'.dmem ∧
        (∀ b ∈ σ'.live, (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) →
          b ∈ gPowBlocks m'.dmem ∨ ∃ i < T, b = lineBlock (lines' i)) ∧
        ∀ b ∈ gPowBlocks m.dmem, b ∈ gPowBlocks m'.dmem)

/-- `FillJobSpec` gives the pool's `JobSpec` of each fill's job. -/
theorem FillJobSpec.jobSpec [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64} (h : FillJobSpec rt S off cell)
    {v : TableVtable} {kind : TableKind} (hk : (v, kind) ∈ tableKinds) (T : Nat) (tbs : Nat → BitVec 64) (y : FillEnv)
    (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem) (Ready : Claim → DataMem → Prop) :
    JobSpec rt S T tbs off (fillJob kind y.data vt a.height) cell (FillInv kind y a Fresh d0) (FillJ kind y a) Ready
      (fillEff kind a) (FillSame kind y a Fresh d0) gPowBlocks := fun c hc σ lines m hm ↦
  (h v kind hk T tbs y vt a Fresh d0 Ready c hc σ lines m hm).mono fun _ h' ↦
    h'.imp_left fun ⟨hpc, hsp, σ', lines', h1, h2, h3, _, _⟩ ↦ ⟨hpc, hsp, σ', lines', h1, h2, h3⟩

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
`WORKER_ID` at `cell`, its block of thread-local storage at `tb` (`IN_TASK` at `tb + addrOf inTaskDtpoffLabel`, the
`tls_index` at `inTaskTlsIndexLabel`) and `SCRATCH` at its `@DTPOFF` `off`: under the contracts of the jobs' trampolines (`g_powers`', the pad
tail's, the memory image's, the bytecode counters', `Sj` bytes of stack, below `drain`'s `drainFrame`; the memory
image's closure, called directly, taking `8` more), of `run`'s `lanes` closure and `linear` (`Sl`), of `block_lanes_into` (`Sb`), of the tables'
`n_committed_columns`, `padding` (`Sp`) and `fill` (`Sf`), and of `ipnsort` (`Ss`), each call taking `8` more; and of
the runtime (`Contracts`, `Sj` bytes: the allocator, `__tls_get_addr`, the futex wake and the pool's `drain`). -/
def BuildSpec [Host] (rt : Runtime) (S Sj Sl Sb Sp Sf Ss : Nat) (cell tb : BitVec 64) (off : Nat)
    (start stop : Int64) (loc : BuildLoc) : Prop :=
  Sb + 8 ≤ S → Sj + drainFrame + 8 ≤ S → Sp + 8 ≤ S → Sf + 8 ≤ S → Ss + 8 ≤ S →
    Contracts rt Sj tb cell off →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    TableFillSpec rt Sf cell tb off → IpnsortSpec rt Ss →
    ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop start stop (BuildPre rt S σ T pool wp cell tb sc loc a)
        (BuildPost rt S σ T pool wp cell tb sc loc a)

end ProverAsm.Contract.Layout

end
