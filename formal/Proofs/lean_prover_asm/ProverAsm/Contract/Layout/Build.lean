module

public import ProverAsm.Contract.Layout.X64
public import ProverAsm.Model.Witness.Columns.Model
public import ProverAsm.Model.Witness.Tables.Model
public import ProverAsm.Model.KeccakGkr.Witness.Model
public import ProverAsm.Runtime.GPowersSite
public import ProverAsm.Witness.X64.Lanes.Contract
public import ProverX64V3Clmul.Pool.GPowers.Model
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.Stages

/-!
# `layout::build` as a fragment of `cpu::prove_execution`, x86-64 `x86v3clmul`

The contract of `crate::stage!("Build witness", || build(program, &exec, layout, keccak_blocks))` and the
`drop(exec)` after it (`cpu/mod.rs:229` to `231`, `cpu/layout.rs:214`), inlined into `cpu::prove_execution`, as a
fragment of `ProverX64V3Clmul.Prove.CpuProveExecution.code` from `.LBB325_19` (directive `118`, assembly line
100361), where `LayoutOfFragSpec` leaves it, to the call of `drop_glue::<Trace>` on the moved execution's trace
(directive `2656`, line 102975): the execution, moved to `480(%rsp)` (`memcpy` of 296 bytes), its pages and its
unconstrained reads' buffer freed, its trace at `536(%rsp)` with its heap blocks (`traceBlocks`) still live, which
that call frees (`DropTraceSpec`, stated here).

- **Arguments** (`BuildArgs`): the execution, its memory image (`cpu::Memory`, `CellsAt`), its trace (`Trace`, its
  rows in chunks of `2^14`, `RowsAt`), the bytecode counts, `counts`, `cycles` and `mem_used`; the program's
  instructions (`isa::Op`, `OpAt`); the `KECCAK` steps' lanes (`keccak::Blocks`); the `Layout` at `2432(%rsp)`
  (`Bus.Callees.LayoutAt`, any layout: `LayoutOfFragSpec`'s `Ok` exit leaves `layout_of`'s there). The bytes they
  are read from (`inputs`) determine them and are none of the runtime's, the stack's, the frame's, the pool's or a
  scratch's.
- **Result**: `cpu::layout::Witness` at `1824(%rsp)`, its stack and the `KECCAK` output and input words' buffers in
  fresh heap blocks; for some chunk size of the memory image's dispatch, if the model's `Columns.build` of the run
  (`BuildArgs.run`) at the layout (`BuildArgs.stackLayout`), with the tables' columns of the model's
  `TableKind.fill` (`tableFill`), is a witness, the `Witness` holds it (`Stages.WitnessAt`): its stack and words,
  the layout, `log_mem`, the reduction's `n_log`, depth and steps. The model's `build` is none where the Rust
  panics (an `assert!`, an index) and where it leaves a slot unwritten; at the verifier's layout of a run it is a
  witness at every chunk size (`Columns.build_eq`, with the specification's columns, which `tableFill` gives (`FillsTables`) on
every column with a window: `Model.Witness.Tables.Check`). The execution's memory pages, their `Vec`, the unconstrained
  reads' and the blocks' buffers are freed (`taken`).
- **Callees** whose contracts are hypotheses: lane B's (`GPowersJobSpec`, the trampoline of `g_powers`' dispatch at
  directive `271`, which `gPowersTrampoline_spec` proves from its placement; `LanesSpec` and `LinearSpec` (proved: `linear_spec`, `cody/prover-fv/b-kwlinear` `980e4e320a`), from which
  `run_jobSpec` proves the trampoline of `write_committed`'s `run` dispatch at directive `1933` and its serial call at
  `2008`), and `block_lanes_into` (`BlockLanesIntoSpec`, directive `1828`, the padding block's lanes, stated here: no
  branch states it). The other callees' contracts, and `BuildSpec`, which takes them all and the runtime's
  (`Contracts`), are `Contract.Layout.BuildCallees`'. The inlined dispatches' `Mutex::lock_contended` is not
  called: the pool is set up between two dispatches (`PoolReady`), its locks free.
-/

@[expose] public section

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Build.X64 LeanVM.Protocol.Verifier
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables tlsIndexRegions RodataSafe)

/-! ## The inputs in memory -/

/-- A `u32` at `a`. -/
def U32At (d : DataMem) (a : BitVec 64) (n : Nat) : Prop := ProverAsm.Runtime.WordAt d a 4 n

/-- `cpu::execute::Cell` at `a`, 32 bytes: the word at `0`, the count (a `u32`) at `24`. -/
def CellAt (d : DataMem) (a : BitVec 64) (c : ProverAsm.Model.Witness.Columns.Cell) : Prop :=
  BytesAt d a c.word.toBytes ∧ U32At d (off a 24) c.count

/-- `cpu::Memory` at `a`, 32 bytes: its pages, a `Vec<Box<[Cell; 2^16]>>`, at `0`, its buffer at `buf` holding the
pages' addresses `pages`, none of them null (a `Box`'s), and its length at `24`. None of its bytes wraps around: the
struct's 32, the buffer's 8-byte words (`movq (%r8,%rdi,8), %rdi`, assembly line 171131) and each page's `2^16` cells of 32 bytes (`movzwl
%si, %esi; shll $5, %esi`, lines 171138 and 171139, `DerefTable`'s fill). -/
def CellsAt (d : DataMem) (a : BitVec 64) (mem : ProverAsm.Model.Witness.Columns.Memory) (pages : Nat → BitVec 64)
    (buf : BitVec 64) : Prop :=
  NoWrap a 32 ∧ UsizeAt d (off a 24) mem.len ∧ VecAt d a buf mem.pages.size ∧ NoWrap buf (8 * mem.pages.size) ∧
    ∀ p (h : p < mem.pages.size), mem.pages[p].size = 2 ^ 16 ∧ UsizeAt d (off buf (8 * p)) (pages p).toNat ∧
      (pages p).toNat ≠ 0 ∧
      NoWrap (pages p) (32 * 2 ^ 16) ∧
      ∀ i < 2 ^ 16, CellAt d (off (pages p) (32 * i)) (mem.pages[p].getD i ProverAsm.Model.Witness.Columns.Cell.unwritten)

/-- `cpu::trace::Rows<T>` at `a`, 32 bytes: its chunks, a `Vec<Vec<T>>`, at `0`, and its length at `24`; row `i`
is entry `i mod 2^14` of chunk `i / 2^14`, `size` bytes an entry, as `rowAt` says. None of the bytes a row's read
goes through wraps around: the struct's 32 (`Trace`'s rows `32` apart), the chunk's 24-byte `Vec` header
(`leaq (%rbx,%rbx,2), %rdx` then `movq 16(%rcx,%rdx,8), %rsi`, assembly lines 165056 and 165058, `KeccakTable`'s fill)
and the row's `size` bytes (`imulq $176, %rax, %r15`, line 165065, a `Krow`'s). -/
def RowsAt {α : Type} (size : Nat) (rowAt : DataMem → BitVec 64 → α → Prop) (d : DataMem) (a : BitVec 64)
    (rows : Array α) : Prop :=
  NoWrap a 32 ∧ UsizeAt d (off a 24) rows.size ∧ ∃ cp nc, VecAt d a cp nc ∧ ∀ i (h : i < rows.size), i / 2 ^ 14 < nc ∧
    NoWrap (off cp (24 * (i / 2 ^ 14))) 24 ∧
    ∃ p len, VecAt d (off cp (24 * (i / 2 ^ 14))) p len ∧ i % 2 ^ 14 < len ∧
      NoWrap (off p (size * (i % 2 ^ 14))) size ∧ rowAt d (off p (size * (i % 2 ^ 14))) rows[i]

/-- `Xrow`, 24 bytes: `pc`, `fp`, `ra`, `rb`, `rc`, `bytecode_read`, `u32`s in that order. -/
def XrowAt (d : DataMem) (a : BitVec 64) (r : ProverAsm.Model.Witness.Tables.Xrow) : Prop :=
  U32At d a r.pc ∧ U32At d (off a 4) r.fp ∧ U32At d (off a 8) r.ra ∧ U32At d (off a 12) r.rb ∧
    U32At d (off a 16) r.rc ∧ U32At d (off a 20) r.bytecodeRead

/-- `Srow`, 16 bytes: `pc`, `fp`, `r`, `bytecode_read`. -/
def SrowAt (d : DataMem) (a : BitVec 64) (r : ProverAsm.Model.Witness.Tables.Srow) : Prop :=
  U32At d a r.pc ∧ U32At d (off a 4) r.fp ∧ U32At d (off a 8) r.r ∧ U32At d (off a 12) r.bytecodeRead

/-- `Drow`, 24 bytes: `pc`, `fp`, `r1`, `r2`, `r3`, `bytecode_read`. -/
def DrowAt (d : DataMem) (a : BitVec 64) (r : ProverAsm.Model.Witness.Tables.Drow) : Prop :=
  U32At d a r.pc ∧ U32At d (off a 4) r.fp ∧ U32At d (off a 8) r.r1 ∧ U32At d (off a 12) r.r2 ∧
    U32At d (off a 16) r.r3 ∧ U32At d (off a 20) r.bytecodeRead

/-- `Jrow`, 24 bytes: `pc`, `fp`, `rc`, `rd`, `rf`, `bytecode_read`. -/
def JrowAt (d : DataMem) (a : BitVec 64) (r : ProverAsm.Model.Witness.Tables.Jrow) : Prop :=
  U32At d a r.pc ∧ U32At d (off a 4) r.fp ∧ U32At d (off a 8) r.rc ∧ U32At d (off a 12) r.rd ∧
    U32At d (off a 16) r.rf ∧ U32At d (off a 20) r.bytecodeRead

/-- `Krow`, 176 bytes, as the pinned compiler orders it: `placed` (four `u64`s) at `0`, `r` (thirty `u32`s,
`ROW_CELLS`) at `32`, `fill` at `152`, `pc`, `fp`, `bytecode_read` at `160`, `164`, `168`. -/
def KrowAt (d : DataMem) (a : BitVec 64) (r : ProverAsm.Model.Witness.Tables.Krow) : Prop :=
  r.placed.size = 4 ∧ (∀ j < 4, ProverAsm.Runtime.WordAt d (off a (8 * j)) 8 (r.placed.getD j 0).toNat) ∧
    r.r.size = 30 ∧ (∀ j < 30, U32At d (off a (32 + 4 * j)) (r.r.getD j 0)) ∧
    ProverAsm.Runtime.WordAt d (off a 152) 8 r.fill.toNat ∧ U32At d (off a 160) r.pc ∧ U32At d (off a 164) r.fp ∧
    U32At d (off a 168) r.bytecodeRead

/-- `cpu::trace::Trace` at `a`, 224 bytes: the six tables' rows at `0`, `32`, …, `160`, `bytecode_count` (a
`Vec<u32>`) at `192`, `counts` at `216`. -/
def TraceAt (d : DataMem) (a : BitVec 64) (tr : ProverAsm.Model.Witness.Tables.Trace) (bytecodeCount : Array Nat)
    (counts : Nat) : Prop :=
  RowsAt 24 XrowAt d a tr.xor ∧ RowsAt 24 XrowAt d (off a 32) tr.mul ∧ RowsAt 16 SrowAt d (off a 64) tr.set ∧
    RowsAt 24 DrowAt d (off a 96) tr.deref ∧ RowsAt 24 JrowAt d (off a 128) tr.jump ∧
    RowsAt 176 KrowAt d (off a 160) tr.keccak ∧
    (∃ p, VecAt d (off a 192) p bytecodeCount.size ∧
      ∀ i (h : i < bytecodeCount.size), U32At d (off p (4 * i)) bytecodeCount[i]) ∧
    UsizeAt d (off a 216) counts

/-- A `bool` byte. -/
def boolByte (b : Bool) : UInt8 := if b then 1 else 0

/-- The heap block a `Vec` at `a` owns, `elem` bytes an entry: its buffer and capacity's bytes, none at capacity
`0` (the dangling pointer). -/
def ownedBlock (d : DataMem) (a : BitVec 64) (elem : Nat) : List (BitVec 64 × Nat) :=
  let cap := wordOf d a 8
  if cap = 0 then [] else [(BitVec.ofNat 64 (wordOf d (off a 8) 8), elem * cap)]

/-- The heap blocks a `Rows<T>` at `a` owns, `size` bytes a row: its chunks' `Vec`'s buffer and each chunk's. -/
def rowsBlocks (d : DataMem) (a : BitVec 64) (size : Nat) : List (BitVec 64 × Nat) :=
  let cp := BitVec.ofNat 64 (wordOf d (off a 8) 8)
  ownedBlock d a 24 ++ (List.range (wordOf d (off a 16) 8)).flatMap fun i ↦ ownedBlock d (off cp (24 * i)) size

/-- The heap blocks the `Trace` at `a` owns: its six tables' rows' and its bytecode counts'. -/
def traceBlocks (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  rowsBlocks d a 24 ++ rowsBlocks d (off a 32) 24 ++ rowsBlocks d (off a 64) 16 ++ rowsBlocks d (off a 96) 24 ++
    rowsBlocks d (off a 128) 24 ++ rowsBlocks d (off a 160) 176 ++ ownedBlock d (off a 192) 4

/-- `isa::KeccakFlags`, 7 bytes: `in_odd`, `out_odd`, `val`, `state`, `two`, then `place` (an `Option<u8>`, its
tag, then the byte offset `2c`). -/
def KeccakFlagsAt (d : DataMem) (a : BitVec 64) (f : KeccakFlags) : Prop :=
  BytesAt d a [boolByte f.odd, boolByte f.outOdd, boolByte f.val, boolByte f.state, boolByte f.two] ∧
    match f.place with
    | none => BytesAt d (off a 5) [0]
    | some c => BytesAt d (off a 5) [1, UInt8.ofNat (2 * c.val)]

/-- `isa::DerefMode`'s byte: `Cell`, `Pc`, `Fp`. -/
def derefModeByte : DerefMode → UInt8
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- `isa::Op` at `a`, 48 bytes: the variant's byte at `0` (`Xor`, `Mul`, `Set`, `Deref`, `Jump`, `Keccak` in that
order); a ternary's offsets at `4`, `8`, `12`; `Set`'s offset at `4` and word at `8`; `Deref`'s mode at `1`;
`Keccak`'s flags at `1`, its four message offsets at `8`, `tail`, `b8`, `cap`, `out` at `24` to `36`, its two value
offsets at `40` (`-Zprint-type-sizes` of the pinned build). All 48 bytes are mapped and do not wrap around, whatever
the variant: the `JUMP` fill's `unreachable!` on another variant (`.LBB426_123`, assembly lines 168712 to 168730)
copies the whole `Op` (`vmovdqu (%rax), %ymm0; vmovups 16(%rax), %ymm1`) to `Debug`-format it for `panic_fmt`. -/
def OpAt (d : DataMem) (a : BitVec 64) (op : ProverAsm.Model.Witness.Tables.Op) : Prop :=
  Mapped d a 48 ∧ NoWrap a 48 ∧
    match op with
    | .xor x y z => BytesAt d a [0] ∧ U32At d (off a 4) x ∧ U32At d (off a 8) y ∧ U32At d (off a 12) z
    | .mul x y z => BytesAt d a [1] ∧ U32At d (off a 4) x ∧ U32At d (off a 8) y ∧ U32At d (off a 12) z
    | .set o k => BytesAt d a [2] ∧ U32At d (off a 4) o ∧ BytesAt d (off a 8) k.toBytes
    | .deref o1 o2 o3 mode => BytesAt d a [3, derefModeByte mode] ∧ U32At d (off a 4) o1 ∧ U32At d (off a 8) o2 ∧
        U32At d (off a 12) o3
    | .jump oc od of => BytesAt d a [4] ∧ U32At d (off a 4) oc ∧ U32At d (off a 8) od ∧ U32At d (off a 12) of
    | .keccak mm tail b8 cap out x flags => BytesAt d a [5] ∧ KeccakFlagsAt d (off a 1) flags ∧
        (∀ j : Fin 4, U32At d (off a (8 + 4 * j.val)) (mm j)) ∧ U32At d (off a 24) tail ∧ U32At d (off a 28) b8 ∧
        U32At d (off a 32) cap ∧ U32At d (off a 36) out ∧ ∀ j : Fin 2, U32At d (off a (40 + 4 * j.val)) (x j)

/-- `isa::Program` at `a`: its instructions, `compiled.prog` (a `Vec<Op>`), at `0`. -/
def ProgAt (d : DataMem) (a : BitVec 64) (prog : Array ProverAsm.Model.Witness.Tables.Op) : Prop :=
  ∃ p, VecAt d a p prog.size ∧ ∀ i (h : i < prog.size), OpAt d (off p (48 * i)) prog[i]

/-- `keccak::Blocks` at `a` (a `Vec<[u64; 25]>`, its buffer at `buf`): the lanes of each `KECCAK` step. -/
def BlocksAt (d : DataMem) (a buf : BitVec 64) (blocks : Array KeccakState) : Prop :=
  VecAt d a buf blocks.size ∧
    ∀ x (h : x < blocks.size), ∀ l (hl : l < 25), ProverAsm.Runtime.WordAt d (off buf (200 * x + 8 * l)) 8
      (blocks[x][l]).toNat

/-! ## The arguments and the model -/

/-- The build's arguments: the execution's memory image (its pages at `pages`, their `Vec`'s buffer `pagesBuf` of
`pagesCap` entries), its unconstrained reads (none; their buffer `urBuf` of `urCap` entries), its trace, bytecode
counts, `counts`, `cycles` and `mem_used`; the program's instructions; the steps' lanes (their buffer `blocksBuf`
of `blocksCap` entries); the layout; and the bytes all of them are read from (`inputs`). -/
structure BuildArgs where
  mem : ProverAsm.Model.Witness.Columns.Memory
  pages : Nat → BitVec 64
  pagesBuf : BitVec 64
  pagesCap : Nat
  urBuf : BitVec 64
  urCap : Nat
  trace : ProverAsm.Model.Witness.Tables.Trace
  bytecodeCount : Array Nat
  counts : Nat
  cycles : Nat
  memUsed : Nat
  prog : Array ProverAsm.Model.Witness.Tables.Op
  blocks : Array KeccakState
  blocksBuf : BitVec 64
  blocksCap : Nat
  layout : ProverAsm.Model.Layout.LayoutRs
  inputs : BitVec 64 → Prop

namespace BuildArgs

variable (a : BuildArgs)

/-- What `build` reads of the execution and the steps (`Columns.Run`). -/
def run : ProverAsm.Model.Witness.Columns.Run :=
  ⟨a.mem, a.memUsed, a.prog.size, a.counts, a.bytecodeCount, a.trace.keccak.size, a.blocks⟩

/-- What `build` reads of the layout (`Columns.StackLayout`). -/
def stackLayout : ProverAsm.Model.Witness.Columns.StackLayout :=
  ⟨a.layout.placements, a.layout.shape.mu, a.layout.shape.nLanes, a.layout.taus.toList⟩

/-- The heap blocks the fragment frees: the memory's pages and their `Vec`'s buffer, the unconstrained reads'
buffer and the steps' buffer (a `Vec` of no capacity owns none). -/
def taken : List (BitVec 64 × Nat) :=
  (List.range a.mem.pages.size).map (fun p ↦ (a.pages p, 32 * 2 ^ 16)) ++
    (if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]) ++
    (if a.urCap = 0 then [] else [(a.urBuf, 4 * a.urCap)]) ++
    (if a.blocksCap = 0 then [] else [(a.blocksBuf, 200 * a.blocksCap)])

end BuildArgs

/-- The committed states of the steps `blocks` at `steps` instances, as `place` leaves them and the `KECCAK`
table's fill reads them (`keccak_inputs`): slot `k` of instance `x` at `k·steps + x`. -/
def keccakInputsOf (blocks : Array KeccakState) (steps : Nat) : Array K :=
  Array.ofFn (n := qkeccakSlots * steps) fun i ↦
    (ProverAsm.Model.Witness.Columns.stateSlotsAt blocks (i.val % steps)).toArray.getD (i.val / steps) 0

/-- **The `KECCAK` fill's input lanes cover its height**: `keccakInputsOf blocks steps` holds `25` lanes (at least)
per instance, as the fill's `FillInv` asks (`25 · height ≤ inputs.size`, `height = steps`). -/
theorem keccakInputsOf_size (blocks : Array KeccakState) (steps : Nat) :
    25 * steps ≤ (keccakInputsOf blocks steps).size := by
  simp only [keccakInputsOf, Array.size_ofFn, qkeccakSlots, keccakSegments, keccakDepth]
  omega

/-- **The tables' columns**, `build`'s `fill` input: column `i` of table `t` as `tables::fill_table` writes it,
the model's `TableKind.fill` of the table on `FillCtx::new(trace, mem, gpow, prog, keccak_inputs, 2^taus[t],
padding)` into the windows `build` hands the table: the table's height for every column, but none (`&mut []`, which
`FillCtx::runs` does not write) for the `KECCAK` input lanes, local columns `keccakIn` to `keccakOut - 1`, which
`q_keccak`'s states carry (no placement of their own, no spare slot: `spare_local` skips them). As
`Model.Witness.Tables.Check` checks it against the specification's columns. -/
def tableFill (tr : ProverAsm.Model.Witness.Tables.Trace) (mem : ProverAsm.Model.Witness.Columns.Memory)
    (gpow : Array K) (prog : Array ProverAsm.Model.Witness.Tables.Op) (inputs : Array K) (taus : List Nat)
    (t i : Nat) : Array K :=
  match ProverAsm.Model.Witness.Tables.tables[t]? with
  | none => #[]
  | some kind =>
    let h := 2 ^ taus.getD t 0
    let ctx : ProverAsm.Model.Witness.Tables.FillCtx :=
      ⟨tr, fun c ↦ (mem.cell c).word, gpow, prog, inputs, h, kind.padding⟩
    let out := Array.ofFn (n := kind.nCommittedColumns) fun c ↦
      if kind = .keccak ∧ keccakIn ≤ c.val ∧ c.val < keccakOut then #[] else Array.replicate h 0
    (kind.fill ctx out).getD i #[]

/-- The tables' columns of the build's arguments. -/
def BuildArgs.fill (a : BuildArgs) : Nat → Nat → Array K :=
  let steps := 2 ^ a.layout.taus.toList.getD opKeccak 0
  tableFill a.trace a.mem (ProverAsm.Model.Witness.Columns.gPowers a.run.span) a.prog
    (keccakInputsOf a.blocks steps) a.layout.taus.toList

/-! ## `keccak_gkr::witness::block_lanes_into` -/

/-- `keccak_gkr::witness::block_lanes_into`. -/
def blockLanesIntoLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness16block_lanes_into"

/-- The words `block_lanes_into` returns: `STATE_LANES · (ROUNDS / depth) · BLOCK`. -/
def blockLanesWords (depth : Nat) : Nat := 25 * (24 / depth) * 512

/-- `block_lanes_into(depth, &[], None)`'s entry state, as the pinned tier specializes it (the inputs constant-folded
to none). It has two call sites: `write_committed`'s padding block (`block_lanes`, slot `None`, assembly line
102124, in the build fragment, the slot at `1344(%rsp)`, in `prove_execution`'s frame) and `Witness::padding`
(`Some(slot)`, line 41637); this contract states the first. With `S` bytes of stack: RSP `8` modulo `16`, the direction
flag clear; the runtime at `σ`; the result's 24 bytes at RDI; `depth` in RSI, dividing `24`; the slot's
`Option<Slot>` at RDX, 24 bytes mapped (the entry reads all three words, `.LBB207_5`), `None` (its tag word `0`); its constants, `linear`'s and the round constants at their
labels (`TablesAt`: off the stack and not wrapping, as `ι` reads `RC[r - 1]` across the rounds while the stack is
written), none of the runtime's. -/
def BlockLanesIntoPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (depth : Nat) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ (reg m .rsi).toNat = depth ∧ 0 < depth ∧
    depth ∣ 24 ∧ UsizeAt m.dmem (reg m .rdx) 0 ∧ Mapped m.dmem (reg m .rdx) 24 ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    Regions σ m S [(reg m .rdi, 24), (reg m .rdx, 24)] ∧
    TablesAt m S (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
      ProverAsm.Statement.Keccak.keccakFTables) ∧
    ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧
    ∀ r ∈ tableRegions (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)],
      ∀ i < r.2, ¬ σ.own (off r.1 i)

/-- `block_lanes_into`'s return: at the result a `Vec<u64>` of `blockLanesWords depth` words in a fresh heap
block, word `i` the model's padding block's committed lanes (`blockLanesInto` of no inputs, no slot: slot `s` of
instance `j` at `512 s + j`); memory changed only in the result and the runtime's; the result's block the only new
live one (`σ'.live = (ptr, 8 cap) :: σ.live`: on the path to `retq`, assembly line 44108, the function allocates
the result (`malloc`, line 43480) and two 102400-byte buffers (`calloc`, lines 43493 and 43500), which it frees
before it returns (`free`, lines 44091 and 44093); its callees, the `block` closure and `linear`, call no allocator);
the runtime given nothing (`NoGift`: the result's 24 bytes are the caller's). -/
def BlockLanesIntoPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (depth : Nat) (m m' : MachineData) :
    Prop :=
  let col := (ProverAsm.Model.KeccakGkr.Witness.blockLanesInto depth #[] none ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col
  ∃ σ' ptr cap, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧
    σ'.live = (ptr, 8 * cap) :: σ.live ∧ m'.df = false ∧
    VecAt m'.dmem (reg m .rdi) ptr (blockLanesWords depth) ∧ UsizeAt m'.dmem (reg m .rdi) cap ∧
    Fresh S σ σ' m m' ptr (8 * cap) ∧
    ∀ i < blockLanesWords depth, ProverAsm.Runtime.WordAt m'.dmem (off ptr (8 * i)) 8 (col i).toNat

/-- **`block_lanes_into`'s contract.** -/
def BlockLanesIntoSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ depth, SpecOrStop (Kraken.label! blockLanesIntoLabel) (BlockLanesIntoPre rt S σ depth)
    (BlockLanesIntoPost rt S σ depth)

/-! ## `g_powers`' trampoline -/

/-- **`g_powers`' trampoline meets the pool's contract** with `S` bytes of stack, on every pool and job: the
conclusion of lane B's `gPowersTrampoline_spec` (`ProverX64V3Clmul.Pool.GPowers.Trampoline`). -/
def GPowersJobSpec [Host] (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ T tbs data vt e v base n Ready, JobSpec rt S T tbs off (gPowersJob data vt n) cell (GPowersInv data e v base n)
    (GPowersJ data e v base n) Ready (gPowersEff ProverX64V3Clmul.Pool.GPowers.gWord base n) Eq (fun _ ↦ [])

/-! ## The fragment -/

/-- Where the build's arguments and result are at the fragment's start: the program, the execution, the steps'
`Blocks`, the `Layout`, the `Witness` it writes, the trace it leaves for `drop_glue::<Trace>`; the enclosing frame's slots it clobbers (`frame`); the registers
and slots live at `stop` with their values (`regs`, `slots`); what it reads of the state before it beyond its
arguments (`liveIn`); and the enclosing frame's size from RSP (`frameBytes`). `proveBuildLoc` is
`prove_execution`'s. -/
structure BuildLoc where
  program : MachineData → BitVec 64
  exec : MachineData → BitVec 64
  blocks : MachineData → BitVec 64
  layout : MachineData → BitVec 64
  witness : MachineData → BitVec 64
  trace : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs
  slots : LiveSlots
  liveIn : MachineData → Prop
  frameBytes : Nat

/-- The execution at `e` (`cpu::Execution`, 296 bytes, `Stages.ExecutionAt`'s offsets) holds the arguments: the
memory image at `0`, no unconstrained read (a `Vec<u32>` at `32`, its buffer `urBuf`), the trace at `56`,
`cycles` at `280`, `mem_used` at `288`. -/
def ExecAt (d : DataMem) (e : BitVec 64) (a : BuildArgs) : Prop :=
  CellsAt d e a.mem a.pages a.pagesBuf ∧ UsizeAt d e a.pagesCap ∧
    UsizeAt d (off e 32) a.urCap ∧ UsizeAt d (off e 40) a.urBuf.toNat ∧ UsizeAt d (off e 48) 0 ∧
    TraceAt d (off e 56) a.trace a.bytecodeCount a.counts ∧ UsizeAt d (off e 280) a.cycles ∧
    UsizeAt d (off e 288) a.memUsed

/-- The arguments hold in `d`: the execution, the program, the steps (their `Vec`'s capacity `blocksCap`), the
layout. -/
def BuildArgs.At (a : BuildArgs) (loc : BuildLoc) (m : MachineData) (d : DataMem) : Prop :=
  ExecAt d (loc.exec m) a ∧ ProgAt d (loc.program m) a.prog ∧ BlocksAt d (loc.blocks m) a.blocksBuf a.blocks ∧
    UsizeAt d (loc.blocks m) a.blocksCap ∧ LayoutAt d (loc.layout m) a.layout

/-- What the fragment reads while it writes, the caller's heap objects: the execution's 296 bytes, the steps'
`Blocks`' 24, the program's `Vec<Op>` header's 24 (its buffer word, read by the tables' loop at directive
`2049`) and its instructions, 48 bytes each at the header's buffer word (the tables' fills read them, after the
fragment frees the `Blocks`' buffer). -/
def buildReads (loc : BuildLoc) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(loc.exec m, 296), (loc.blocks m, 24), (loc.program m, 24),
    (BitVec.ofNat 64 (wordOf m.dmem (off (loc.program m) 8) 8), 48 * wordOf m.dmem (off (loc.program m) 16) 8)]

/-- The vtables the fragment and its callees read after a call that allocates or dispatches, with their sizes
(`vtableRegions`): the jobs' it and the tables' fills publish (`dispatchVtables`, 48 bytes each); the five distinct
`dyn Table` vtables of `tables()` (`Arith`'s serves `XOR` and `MUL`), 56 bytes each (the pinned assembly's
`.size .Lanon.fa7bb112913a791c48da4d7d7df50f96.256, 56`, line 450907, and the same for `.258` to `.261`; the `fill`
slot at `48`); `TABLES`' initializer's, 40 bytes (`.size .Lanon.956c2138a7bb8df15f36d286a72196fe.0, 40`, line 447334;
`Once::call` reads its `call_mut` slot at `32`). -/
def buildVtables : List (Label × Nat) :=
  dispatchVtables (buildJobVtables ++ tableFillVtables) ++
    [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel].map (·, 56) ++
    [(gPowInitVtableLabel, 40)]

/-- **The layout's shifts fit in 64 bits**: Rust's `<<` on `usize` drops the bits shifted out and masks the count
by `63` without a panic, so the model's powers of two are the machine's only where these hold. `split_stack`'s
length `n_lanes << (mu - LOG_BATCH)` (`mu < 70`, the length below `2^64`), `build`'s steps
`1 << taus[KECCAK]` (`cpu/layout.rs:224`) and each placed column's window `1 << p.variables`
(`witness.rs:76`): their counts below `64`. -/
def ShiftsFit (L : ProverAsm.Model.Layout.LayoutRs) : Prop :=
  L.shape.mu < 70 ∧ L.shape.nLanes * 2 ^ (L.shape.mu - 6) < 2 ^ 64 ∧ L.taus.toList.getD opKeccak 0 < 64 ∧
    ∀ c p, L.placements.getD c none = some p → p.variableCount < 64

/-- **Each table's placed columns are over its height**: a placed column `i` of table `t` has `taus[t]` variables
(`stacked_placements` at `column_kappas`), so `split_stack` hands it `2^{taus[t]}` slots, the height its fill
asserts. -/
def TableVars (L : ProverAsm.Model.Layout.LayoutRs) : Prop :=
  ∀ t < 6, ∀ i < tableWidths.getD t 0, ∀ p, L.placements.getD (globalColumnBases.getD t 0 + i) none = some p →
    p.variableCount = L.taus.toList.getD t 0

/-- **`split_stack` carves the stack**: along the placed columns sorted by index (`placedOrder`) each placement's
index is the slots placed before it and its `2^variables` slots fit in the committed length (`carve` succeeds), so
`split_stack`'s `assert_eq!(p.index, placed)` and `split_at_mut` do not panic. -/
def CarveOk (L : ProverAsm.Model.Layout.LayoutRs) : Prop :=
  ∃ qLen r, ProverAsm.Model.Witness.Columns.committedLen L.shape.mu L.shape.nLanes = some qLen ∧
    ProverAsm.Model.Witness.Columns.carve qLen (ProverAsm.Model.Witness.Columns.placedOrder L.placements)
      (Array.replicate L.placements.length ProverAsm.Model.Witness.Columns.Win.empty) 0 = some r

/-- **Each cell's count is below the powers `build` tabulates**: `values(page, i)` reads `gpow[cell.count]`
(`g_powers(span)`, `span` at least the run's `counts`), a bounds-checked index that panics past the end. The run's
cells are read at most `counts` times, which the trace model gives the caller. -/
def CountsBelowSpan (a : BuildArgs) : Prop :=
  ∀ i < a.mem.len, (a.mem.cell i).count < a.run.span

/-- **Each bytecode counter is below the run's `counts`**: the counters' fill reads `gpow[tr.bytecode_count[i]]`
(`g_powers(span)`, `span` at least `counts`), a bounds-checked index that panics past the end. `execute` sets `counts`
past every counter (`crates/prover/lean_vm_core/src/cpu/execute.rs:918`), which the trace model gives the caller. -/
def BytecodeCountsBelow (a : BuildArgs) : Prop :=
  ∀ i (h : i < a.bytecodeCount.size), a.bytecodeCount[i] < a.counts

/-- **The bytecode counters' window is within `bytecode_count`**: `split_stack` hands the column
`BYTECODE_FINAL_COUNTERS` `2^variables` slots when placed (none when not), and the counters' fill reads
`tr.bytecode_count[i]` for each slot `i`, a bounds-checked index that panics past the end. `layout_of` sizes the
column by the bytecode (`Model.Layout.layoutOf`'s `bytecodeBlock logBytecode`), and `execute` keeps a counter per
`pc` (`crates/prover/lean_vm_core/src/cpu/execute.rs:480`). -/
def BytecodeWindowFits (a : BuildArgs) : Prop :=
  ∀ p, a.layout.placements.getD bytecodeFinalCounters none = some p → 2 ^ p.variableCount ≤ a.bytecodeCount.size

/-- A table's trace rows' count. -/
def fillRows (kind : ProverAsm.Model.Witness.Tables.TableKind) (tr : ProverAsm.Model.Witness.Tables.Trace) : Nat :=
  match kind with
  | .arith isXor => (if isXor then tr.xor else tr.mul).size
  | .set => tr.set.size
  | .deref => tr.deref.size
  | .jump => tr.jump.size
  | .keccak => tr.keccak.size

/-- **Each table's rows fit its height**: table `t`'s fill asserts its trace rows at most its height `2^{taus[t]}`
(`assert!(n_rows <= n)`, `crates/prover/lean_vm_core/src/tables.rs:163`), which panics otherwise. `layout_of` sizes
each table's height from its rows (`taus[t] = max (log2Ceil rows[t]) floor`), so the caller has it from the rows it
passed. -/
def RowsFitTaus (a : BuildArgs) : Prop :=
  ∀ t < 6, fillRows (ProverAsm.Model.Witness.Tables.tables.getD t .set) a.trace ≤ 2 ^ a.layout.taus.toList.getD t 0

/-- The heap block of the `Vec` at `a` in `d`, `elem` bytes an entry: its buffer and its capacity's bytes. -/
def vecBlock (d : DataMem) (a : BitVec 64) (elem : Nat) : BitVec 64 × Nat :=
  (BitVec.ofNat 64 (wordOf d (off a 8) 8), elem * wordOf d a 8)

/-- **The block `b` is on no worker's scratch line** in `d`, read through each worker's cell (its line's capacity at
`+8`, its buffer at `+16`), so with no name for the lines: what `T` workers with thread blocks `tbs` hold, `SCRATCH`
at `@DTPOFF` `off`. -/
def OffLinesAt (d : DataMem) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (b : BitVec 64 × Nat) : Prop :=
  ∀ i < T, ∀ (n : Nat) (p : BitVec 64), ProverAsm.Runtime.WordAt d (scratchCell (tbs i) off + 8#64) 8 n →
    ProverAsm.Runtime.WordAt d (scratchCell (tbs i) off + 16#64) 8 p.toNat →
    ∀ q, InRange b.1 b.2 q → ¬ InRange p (lineBytes * n) q

/-- **The block `b` is off the workers' scratches** in `d`: on no scratch line (`OffLinesAt`) and apart from every
worker's cell. -/
def OffScratchAt (d : DataMem) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (b : BitVec 64 × Nat) : Prop :=
  OffLinesAt d T tbs off b ∧ ∀ i < T, ∀ q, InRange b.1 b.2 q → ¬ InRange (scratchCell (tbs i) off) scratchCellBytes q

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

/-- The blocks `bl` hold no byte of the pool's memory (`PoolMem` of the pool at `pool`, its workers' array at `wp`,
`T` workers, in `d`). Lane B's `prove_execution` discharges it for live blocks none of the pool's (the `Pool`, the
workers' array, the started workers' thread blocks, which `PoolReady`'s `PoolLive` makes live) from `LiveApart`. -/
def BlocksOffPool (pool wp : BitVec 64) (T : Nat) (d : DataMem) (bl : List (BitVec 64 × Nat)) : Prop :=
  ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → ¬ PoolMem pool wp T d q

/-- The fragment's entry state, with `S` bytes of stack, the direction flag clear and RSP `0` modulo `16`; the
enclosing frame (`FragmentFrame`, with the pool's memory and the statics a dispatch reads apart from it and from
what the fragment writes: the frame's slots, the blocks it frees and `IN_TASK`, and from what it reads while it
writes: the execution's 296 bytes, the steps' `Blocks`, the vtables (`buildVtables`) and the `tls_index`; and from
`g_pow`'s `TABLES`, which `g_powers`' dispatch may build: its own static, `.data._RNvNvNtCsd8h9mZOP97a_3isa7program5g_pow6TABLES`
in the pinned assembly (line 447506, 56 bytes), apart from the `.bss` statics `TOPOLOGY` and `POOL`, from
`GLOBAL_PANIC_COUNT` and from the thread-local `WORKER_ID`); the runtime at `σ`, the pool set up with the workers' scratches `sc`, the
thread's `tls_index` at `inTaskTlsIndexLabel` (offset `0`, local-dynamic) and its `IN_TASK` at
`tb + addrOf inTaskDtpoffLabel` clear; the
live-ins; the arguments, determined by the bytes `inputs` (the same in any memory that agrees on them), which are
none of the runtime's, the stack's, the frame's (but the `Layout`'s 208 bytes, which the fragment copies out of the
frame before it writes there), the pool's, a scratch's, the GOT's, the read-only data's or the thread-local word's; the blocks the fragment frees and the execution's
trace's blocks (`traceBlocks`, which the fragment moves to `loc.trace` and leaves live) live; they, the execution's
296 bytes, the steps' `Blocks` and the program's header and instructions (`buildReads`), the vtables (`buildVtables`) and the `tls_index`
(`tlsIndexRegions`), read after the fragment's allocations and dispatches, the tables and the constants it and its
callees read (`rod`: the tables, the round constants, `g_powers`' constant), and `IN_TASK`, which it reads and
writes, pairwise apart, off the stack,
none of the runtime's (`Regions`), apart from the frame and, with `TABLES`, from the scratches (`ScratchPre`), so that at `stop`
the runtime owns none of the trace and its blocks (`DispatchRt`'s bound) and `drop_glue::<Trace>`'s `Regions`
holds; the read-only data of the fragment and its callees (`buildTables`, `blockLanesTables`, `runRodata`, `linear`'s, the
round constants, `keccakFTables`, the tables' fills' and `KeccakTable::padding`'s (`tableFillTables`,
`keccakPaddingTables`), off the stack as `TablesAt` holds them, and `g_powers`' trampoline's constant); the vtables of the
jobs it and the tables' fills publish, of the tables and of `TABLES`' initializer; `g_pow`'s `TABLES` built or not (`GPowTablesAt`), it
and its buffers (`gPowBlocks`) off the stack and apart from the frame, `buildReads`, the blocks, the vtables and the `tls_index`,
`TABLES` apart from the runtime's GOT slots, `TABLES` and its buffers apart from the workers' scratches; no thread has panicked, and the counter is
apart from the scratches, the read-only data and `TABLES` (`PanicFree`, `rd`: `ro` but the counter); the read-only data, `TABLES` and
the counter none of the runtime's or the pool's (`RodataSafe`, the vtables and the `tls_index` among them); the layout has a placement
for each of the `N_COLUMNS` columns (`nColumnsRs`, `crates/verifier/src/layout.rs`), as `layout_of`'s
(`stackedPlacementsRs`) has, so that the windows `split_stack` hands out are `N_COLUMNS`; and no placement for
the `KECCAK` input lanes (global columns `91` to `115`), which `q_keccak`'s states carry, so that `split_stack`
hands them the empty window, as `layout_of`'s leaves them (`stacked_blocks` keeps no column on a slot of
`q_keccak`, `crates/verifier/src/layout.rs:819`; `Model.Layout.layoutOf_keccakInputs_none`): the tables' fill
writes no input lane, as `tableFill` says; the layout's shifts fit in 64 bits (`ShiftsFit`): `split_stack`'s
length, `build`'s steps and each placed column's window are the model's powers of two (its `committedLen`,
`2^taus[KECCAK]`, `2^variables`); each table's placed columns are over its height (`TableVars`), so that each
window a table's fill gets is empty or of the table's height; `split_stack` carves the stack along the placed columns
sorted by index (`CarveOk`), so that its assertions hold; the counters' window is within `bytecode_count`
(`BytecodeWindowFits`), so that its index `bytecode_count[i]` does not panic; each cell's count is below `build`'s
`span` (`CountsBelowSpan`), so that the memory image's `gpow[cell.count]` does not panic; each bytecode counter is
below `counts` (`BytecodeCountsBelow`), so that the counters' `gpow[bytecode_count[i]]` does not panic; the fills'
read-only data placed as `Table::fill` asks (`FillRodataPlaced`, a fact of the placed image); each table's trace rows
at most its height (`RowsFitTaus`), so that its fill's `assert!(n_rows <= n)` does not panic; `TABLES`' buffers
and the trace's heap blocks hold no byte of the pool's memory (`BlocksOffPool`); and the layout's
placements' buffer (the block of its `Vec` at `72`), which `split_stack` reads after the fragment has written its
frame, is data memory that does not wrap around and holds inputs off the frame. -/
def BuildPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (loc : BuildLoc) (a : BuildArgs)
    (m : MachineData) : Prop :=
  let ts := buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++
    keccakPaddingTables
  let vt := vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]
  let ro := tableRegions ts ++ vt ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
    (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), (addrOf gPowTablesLabel, 56)]
  let rd := tableRegions ts ++ vt ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
    (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)]
  let rod := tableRegions ts ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), (addrOf gPowersConst, 16)]
  let tbs := traceBlocks m.dmem (off (loc.exec m) 56)
  let rs := buildReads loc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ tbs ++ (vt ++ rod)
  let pb := vecBlock m.dmem (off (loc.layout m) 72) 24
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧
    FragmentFrame σ pool wp cell T sc S loc.frameBytes (loc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads loc m ++
      vt ++ [(addrOf gPowTablesLabel, 56)]) m ∧
    RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ loc.liveIn m ∧
    Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16 ∧ ProverAsm.Runtime.WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    a.At loc m m.dmem ∧ (∀ d, (∀ p, a.inputs p → d.get? p = m.dmem.get? p) → a.At loc m d) ∧
    (∀ p, a.inputs p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧
      (InRange (rspOf m) loc.frameBytes p → InRange (loc.layout m) 208 p) ∧
      ¬ PoolMem pool wp T m.dmem p ∧ ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧ ¬ InRegions ro p ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 p) ∧
    (∀ b ∈ a.taken ++ tbs, b ∈ σ.live) ∧ Regions σ m S rs ∧
    RegionsApart [(rspOf m, loc.frameBytes)] rs ∧
    ScratchPre T sc (rs ++ [(addrOf gPowTablesLabel, 56)] ++ gPowBlocks m.dmem) ∧
    TablesAt m S (ts ++ ProverAsm.Statement.Keccak.keccakFTables) ∧ ProverAsm.Statement.TranscriptTier.RcAt m.dmem ∧
    ProverAsm.Runtime.WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord ∧ (addrOf gPowersConst).toNat % 16 = 0 ∧
    VtablesAt m.dmem buildJobVtables ∧ TableVtablesAt m.dmem ∧ VtablesAt m.dmem tableFillVtables ∧
    GPowInitVtableAt m.dmem ∧
    GPowTablesAt σ m.dmem ∧ OffStack m S (addrOf gPowTablesLabel) 56 ∧
    RegionsApart [(addrOf gPowTablesLabel, 56)] ((rspOf m, loc.frameBytes) :: rs) ∧
    PanicFree S (rd ++ sc.regions T) m ∧ RodataSafe σ pool wp T m.dmem ro ∧
    a.layout.placements.length = ProverAsm.Model.Layout.Verifier.nColumnsRs ∧
    (∀ c, 91 ≤ c → c < 116 → a.layout.placements.getD c none = none) ∧
    (∀ b ∈ gPowBlocks m.dmem, OffStack m S b.1 b.2) ∧
    RegionsApart (gPowBlocks m.dmem) ((rspOf m, loc.frameBytes) :: (rs ++ [(addrOf gPowTablesLabel, 56)])) ∧
    GotApart (addrOf gPowTablesLabel) 56 ∧ ShiftsFit a.layout ∧ TableVars a.layout ∧ CarveOk a.layout ∧
    BytecodeWindowFits a ∧ CountsBelowSpan a ∧ BytecodeCountsBelow a ∧ FillRodataPlaced ∧ RowsFitTaus a ∧
    BlocksOffPool pool wp T m.dmem (gPowBlocks m.dmem) ∧ BlocksOffPool pool wp T m.dmem tbs ∧
    Mapped m.dmem pb.1 pb.2 ∧ NoWrap pb.1 pb.2 ∧ ∀ p, InRange pb.1 pb.2 p → a.inputs p ∧ ¬ InRange (rspOf m) loc.frameBytes p

/-- The heap blocks of a `Witness` at `w` in `d`: the stack's buffer, the two `Vec<Vec<F64>>`s' buffers, and
each of their `36` output words' and `27` input words' buffers. -/
def witnessBlocks (d : DataMem) (w : BitVec 64) : List (BitVec 64 × Nat) :=
  let outs := (vecBlock d (off w 24) 24).1
  let ins := (vecBlock d (off w 48) 24).1
  [vecBlock d w 8, vecBlock d (off w 24) 24, vecBlock d (off w 48) 24] ++
    (List.range keccakOutputWords).map (fun k ↦ vecBlock d (off outs (24 * k)) 8) ++
    (List.range keccakInputWords).map (fun k ↦ vecBlock d (off ins (24 * k)) 8)

/-- The build's result: the `Witness` at `loc.witness`, its buffers heap blocks handed out during the fragment and
live at its end, each byte the runtime's or unmapped at the start or in one of the workers' scratch lines at the
start (`sc.blocks T`, the lines `PoolReady`'s `TlsScratch` holds at the fragment's entry): a dispatch before the
buffers' `malloc`s may regrow a worker's line and free the old one (`DispatchRt`), and `malloc` may then hand out
its bytes, even as the same block; for some chunk size of the
memory image's dispatch, if the model's `build` of the run at the layout with the tables' columns of `tableFill`
is a witness `w` (it is none where the Rust's `assert!`s fail, which panic, and where a slot is left unwritten),
the `Witness` holds it (`Stages.WitnessAt`: `w`'s stack and words, the
layout, `log_mem` the memory's log-size, the reduction's `n_log`, depth `KECCAK_DEPTH` and steps the `KECCAK`
rows). RSP is as at the start, the
direction flag clear, the live registers and slots hold their values; the runtime after the dispatches
(`DispatchRt`, the blocks the fragment frees `taken`): its invariant, every live block but the scratches' lines and
`taken` still live, the pool ready for the next dispatch with the scratches' new lines, and the runtime owning
nothing new but what was unmapped, `taken` and the old lines; `IN_TASK` is clear; `g_pow`'s `TABLES` built or not;
memory changed only where code that dispatches may write, in `IN_TASK`, in the frame's slots, in the freed blocks
and, when it was not built at the start, in `TABLES`; the execution's trace at `loc.trace` (`TraceAt`), its heap blocks (`traceBlocks`)
live, and the trace's 224 bytes and its blocks pairwise apart, off the stack, none of the runtime's (`Regions`),
for `drop_glue::<Trace>` (`DropTraceSpec`) to free. -/
def BuildPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (loc : BuildLoc) (a : BuildArgs) (m m' : MachineData) : Prop :=
  ∃ σ' chunk, 0 < chunk ∧ rspOf m' = rspOf m ∧ m'.df = false ∧ RegsAt loc.regs m m' ∧ SlotsAt (loc.slots m) m'.dmem ∧
    (∃ lines', DispatchRt rt σ σ' pool wp cell T sc a.taken lines' m m') ∧ Kept m.dmem m'.dmem ∧
    ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨
      InRegions (loc.frame m) p ∨ InRegions a.taken p ∨
        (¬ TablesBuilt m.dmem ∧ InRange (addrOf gPowTablesLabel) 56 p)) ∧
    (∀ b ∈ witnessBlocks m'.dmem (loc.witness m),
      Handed S σ σ' (InRegions (sc.blocks T)) m m' b.1 b.2 ∧ b ∈ σ'.live) ∧
    TraceAt m'.dmem (loc.trace m) a.trace a.bytecodeCount a.counts ∧
    (∀ b ∈ traceBlocks m'.dmem (loc.trace m), b ∈ σ'.live) ∧
    Regions σ' m' S ((loc.trace m, 224) :: traceBlocks m'.dmem (loc.trace m)) ∧
    ∀ w, ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w →
      ProverAsm.Statement.WitnessAt (fun _ ↦ True) m'.dmem (loc.witness m) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList)) (fun d p ↦ LayoutAt d p a.layout)
        a.mem.len.log2 (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) keccakDepth
        a.trace.keccak.size

/-- `core::ptr::drop_glue::<cpu::trace::Trace>`. -/
def dropTraceLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace5TraceEBH_"

/-- `drop_glue::<Trace>`'s entry state (RDI the trace), with `S` bytes of stack: the runtime at `σ`; a `Trace`
there (`TraceAt`: each `Rows`' chunks within their buffer); its 224 bytes mapped; they and its heap blocks
(`traceBlocks`) pairwise apart (so no block twice, and none holds the trace), off the stack, none of the runtime's
(`Regions`); each block live, mapped and not wrapping; the direction flag clear. -/
def DropTracePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let bs := traceBlocks m.dmem (reg m .rdi)
  RtPre rt S σ m ∧ m.df = false ∧ (∃ tr bc n, TraceAt m.dmem (reg m .rdi) tr bc n) ∧
    Mapped m.dmem (reg m .rdi) 224 ∧ Regions σ m S ((reg m .rdi, 224) :: bs) ∧
    ∀ b ∈ bs, b ∈ σ.live ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2

/-- `drop_glue::<Trace>`'s return: the runtime takes the trace's blocks back (each erased from the live list),
memory changed only in them, the runtime's memory and the stack; the direction flag clear. -/
def DropTracePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let bs := traceBlocks m.dmem (reg m .rdi)
  ∃ σ', RtPost rt S σ σ' (InRegions bs) m m' ∧ σ'.live = bs.foldl List.erase σ.live ∧ m'.df = false

/-- **`drop_glue::<Trace>`'s contract**: the call that ends the build fragment (`proveBuildLoc`'s `stop`, RDI
`536(%rsp)`). -/
def DropTraceSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! dropTraceLabel) (DropTracePre rt S σ) (DropTracePost rt S σ)

/-- **`layout::build` and `drop(exec)` inlined into `cpu::prove_execution`**, from `.LBB325_19` (directive `118`,
assembly line 100361) to the call of `drop_glue::<Trace>` (directive `2656`, line 102975), with the state
`LayoutOfFragSpec`'s `Ok` exit leaves:

- arguments: `program` in R12, `exec` at `192(%rsp)`, `keccak_blocks` in RBX, the `Layout` at `2432(%rsp)`;
- result: the trace at `536(%rsp)` (the execution's, moved with it to `480`, line 102948); the `Witness` at `1824(%rsp)` (lines 102919 to 102937: `q` at `1824`, the words at `1848` and `1872`,
  the layout moved to `1896`, `log_mem` at `2104`, the reduction at `2112`);
- clobbered slots: the frame but `472(%rsp)` (`&public_input`, which the transcript reads later);
- live at `stop`: RBP the program (line 102887, read at 103279); slots `136` `log_inv_rate` (R13, line 100364),
  `224` the program (line 100367), `448` `mem_used` (line 102946), `920` the allocation bound `2^63 - 8` (line
  100414, `proveCommitLoc`'s live-in), `1696` RBP, the program's `log2` (line 100363), `1816` the result (R14, line
  100468), `2152` `cycles` (line 100469);
- live-in: `112(%rsp)` the program's length (`proveLayoutOfLoc`'s `Ok` slot, read at line 100404);
- the frame: `prove_execution`'s `2888` bytes. -/
def proveBuildLoc : BuildLoc where
  program m := reg m .r12
  exec m := BitVec.ofNat 64 (frameWord m 192)
  blocks m := reg m .rbx
  layout m := frameAt m 2432
  witness m := frameAt m 1824
  trace m := frameAt m 536
  frame m := [(0, 472), (480, 2408)].map fun r ↦ (frameAt m r.1, r.2)
  regs := [(.rbp, fun m ↦ reg m .r12)]
  slots m := [(frameAt m 136, 8, (reg m .r13).toNat), (frameAt m 224, 8, (reg m .r12).toNat),
    (frameAt m 448, 8, wordOf m.dmem (off (BitVec.ofNat 64 (frameWord m 192)) 288) 8),
    (frameAt m 920, 8, 2 ^ 63 - 8), (frameAt m 1696, 8, (reg m .rbp).toNat), (frameAt m 1816, 8, (reg m .r14).toNat),
    (frameAt m 2152, 8, wordOf m.dmem (off (BitVec.ofNat 64 (frameWord m 192)) 280) 8)]
  liveIn m := frameWord m 112 = wordOf m.dmem (off (reg m .r12) 16) 8
  frameBytes := 2888

end ProverAsm.Contract.Layout

end
