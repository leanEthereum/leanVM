module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# The witness build's read-only data and vtables, x86-64 `x86v3clmul`

What the code of `layout::build`, inlined into `cpu::prove_execution` (`ProverAsm.Contract.Layout.Build`), and its
callees read of the pinned tier's read-only data (`formal/Bridge/rustc_prover/shim/asm/prover-x86v3clmul.s`), as
`TablesAt` takes it, and the vtables it calls through:

- `buildTables`: `prove_execution`'s own constants in the build (`.LCPI325_0`, `.LCPI325_1`), `GLOBAL_COLUMN_BASES`,
  the two `Arith` tables' `is_xor` bytes (the `&dyn Table` data `tables()` hands out), and the 32 zero bytes whose
  address the bytecode counters' path takes;
- `blockLanesTables`: `keccak_gkr::witness::block_lanes_into`'s and its `block` closure's transpose constants;
- `runRodata`: `witness::run`'s trampoline's and its `lanes` closure's, which the serial path calls directly;
- `buildJobVtables`: the five jobs the build publishes, each with the trampoline its `call` slot holds;
- `tableVtables`: the five `dyn Table` vtables of `tables::tables()`, each with the functions at its
  `n_committed_columns` (`24`), `padding` (`40`) and `fill` (`48`) slots.
-/

namespace ProverAsm.Statement.Build.X64

open NativeRustcX64 LeanVM.Protocol.KeccakHash ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## The read-only data -/

/-- The transpose's `vpshufb` mask, which `keccak_gkr`'s `block` closures read with `vmovdqa` (32-byte
aligned): `.LCPI207_4`, `.LCPI209_4`, `.LCPI213_4`, `.LCPI214_4`. -/
def transposeMask : List UInt8 :=
  [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28, 29, 22, 23, 30, 31, 22, 23,
    30, 31]

/-- The transpose's swap masks for `j = 4, 2, 1` (`vpbroadcastq`) and its 16-bit mask for `j = 8`
(`vpbroadcastw`). -/
def swapMask1 : List UInt8 := wordBytes 0x0f0f0f0f0f0f0f0f
def swapMask2 : List UInt8 := wordBytes 0x3333333333333333
def swapMask3 : List UInt8 := wordBytes 0x5555555555555555
def swapMask8 : List UInt8 := [255, 0]

/-- `block_lanes_into`'s and its `block` closure's constants (`.LCPI207_*`, `.LCPI209_*`). -/
def blockLanesTables : List (Label × List UInt8) :=
  [(".LCPI207_4", transposeMask), (".LCPI207_1", swapMask1), (".LCPI207_2", swapMask2), (".LCPI207_3", swapMask3),
    (".LCPI207_5", swapMask8)] ++
  [(".LCPI209_4", transposeMask), (".LCPI209_1", swapMask1), (".LCPI209_2", swapMask2), (".LCPI209_3", swapMask3),
    (".LCPI209_5", swapMask8)]

/-- `witness::run`'s trampoline's and its `lanes` closure's constants (`.LCPI213_*`, `.LCPI214_*`). -/
def runRodata : List (Label × List UInt8) :=
  [(".LCPI213_4", transposeMask), (".LCPI213_1", swapMask1), (".LCPI213_2", swapMask2), (".LCPI213_3", swapMask3),
    (".LCPI213_5", swapMask8)] ++
  [(".LCPI214_4", transposeMask), (".LCPI214_1", swapMask1), (".LCPI214_2", swapMask2), (".LCPI214_3", swapMask3),
    (".LCPI214_5", swapMask8)]

/-- `GLOBAL_COLUMN_BASES`, each table's first global column (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.222`, six
`usize`s), which the column fill indexes. -/
def globalColumnBasesLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222"

/-- `prove_execution`'s constants in the build and the data it reads: `.LCPI325_0`, the reduction's nibble table
(`vmovdqa`, 16-byte aligned, the serial `g_powers` path's multiplication by `g`); `.LCPI325_1`, the words `8, 0`
(`vbroadcasti128`); `GLOBAL_COLUMN_BASES` (`6, 21, 36, 44, 59, 73`); the `Arith` tables' `is_xor` bytes, `1` for
`XOR` and `0` for `MUL` (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.255`, `.Lanon.d74135bdccc798679365a46b1d65ca28.126`);
and the 32 zero bytes `.Lanon.fa7bb112913a791c48da4d7d7df50f96.178` (assembly line 102660). -/
def buildTables : List (Label × List UInt8) :=
  [(".LCPI325_0", nibbleReduceBytes), (".LCPI325_1", wordBytes 8 ++ List.replicate 8 0),
    (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap wordBytes),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", [1]), (".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0]),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.178", List.replicate 32 0)]

/-! ## The jobs' vtables -/

/-- The vtable of `g_powers`' `chunks_mut` job (lane B's `gPowersTrampoline`). -/
def gPowersVtableLabel : Label := ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.7"

/-- The vtable of `split_stack`'s pad-tail `chunks_mut` job. -/
def splitStackVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.18"

/-- The vtable of `witness::run`'s `for_each` job (lane B's `runTrampoline`). -/
def runVtableLabel : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.20"

/-- The vtable of the memory image's `for_each_chunk` job (`build::{closure#5}::{closure#2}`). -/
def memoryImageVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.35"

/-- The vtable of the bytecode counters' `parallel::fill` job. -/
def bytecodeCountersVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.17"

/-- The vtables of the jobs the build publishes, with their trampolines (the `call` slots' functions). -/
def buildJobVtables : List (Label × Label) :=
  [(gPowersVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB4_10chunks_mutB13_NCNCNvB22_8g_powers00E0E0E0B24_"),
   (splitStackVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB4_10chunks_mutB13_NCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul7witness11split_stacks1_0E0E0E0B3v_"),
   (runVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"),
   (memoryImageVtableLabel, "_RNCNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout5builds3_0s0_0B9_"),
   (bytecodeCountersVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB4_10chunks_mutB13_NCINvB4_12for_each_mutB13_NCINvB4_4fillB13_NCNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout5builds3_0s1_0E0E0E0E0E0B4g_")]

/-! ## The tables' vtables -/

/-- The offsets of `Table::n_committed_columns`, `Table::padding` and `Table::fill` in a `dyn Table` vtable, after
the drop, size and alignment words and `count_columns` (`32`), which the build does not call. -/
def tableNCommitted : Nat := 24
def tablePadding : Nat := 40
def tableFill : Nat := 48

/-- A `dyn Table` vtable: its label and the functions at its `n_committed_columns`, `padding` and `fill` slots. -/
structure TableVtable where
  vtable : Label
  nCommitted : Label
  padding : Label
  fill : Label

/-- `Arith`'s (`XOR` and `MUL`) vtable. -/
def arithVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.256"

/-- `Arith`'s (`XOR` and `MUL`) vtable and its functions. -/
def arithVtable : TableVtable where
  vtable := arithVtableLabel
  nCommitted := "_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5ArithNtB4_5Table19n_committed_columns"
  padding := "_RNvYNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tables5ArithNtB4_5Table7paddingB6_"
  fill := "_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5ArithNtB4_5Table4fill"

/-- `SetTable`'s vtable. -/
def setVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.258"

/-- `SetTable`'s vtable and its functions. -/
def setVtable : TableVtable where
  vtable := setVtableLabel
  nCommitted := "_RNvXs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_8SetTableNtB5_5Table19n_committed_columns"
  padding := "_RNvYNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tables8SetTableNtB4_5Table7paddingB6_"
  fill := "_RNvXs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_8SetTableNtB5_5Table4fill"

/-- `DerefTable`'s vtable. -/
def derefVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.259"

/-- `DerefTable`'s vtable and its functions. -/
def derefVtable : TableVtable where
  vtable := derefVtableLabel
  nCommitted := "_RNvXs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_10DerefTableNtB5_5Table19n_committed_columns"
  padding := "_RNvYNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tables10DerefTableNtB4_5Table7paddingB6_"
  fill := "_RNvXs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_10DerefTableNtB5_5Table4fill"

/-- `JumpTable`'s vtable. -/
def jumpVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.260"

/-- `JumpTable`'s vtable and its functions. -/
def jumpVtable : TableVtable where
  vtable := jumpVtableLabel
  nCommitted := "_RNvXs2_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_9JumpTableNtB5_5Table19n_committed_columns"
  padding := "_RNvYNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tables9JumpTableNtB4_5Table7paddingB6_"
  fill := "_RNvXs2_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_9JumpTableNtB5_5Table4fill"

/-- `KeccakTable`'s vtable. -/
def keccakVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.261"

/-- `KeccakTable`'s vtable and its functions. -/
def keccakVtable : TableVtable where
  vtable := keccakVtableLabel
  nCommitted := "_RNvXs3_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_11KeccakTableNtB5_5Table19n_committed_columns"
  padding := "_RNvXs3_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_11KeccakTableNtB5_5Table7padding"
  fill := "_RNvXs3_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_11KeccakTableNtB5_5Table4fill"

/-- The vtables of `tables::tables()`, `[XOR, MUL, SET, DEREF, JUMP, KECCAK]` (assembly lines 102333 to 102350):
`Arith`'s for both `XOR` and `MUL`; only `KeccakTable` overrides `Table::padding`. -/
def tableVtables : List TableVtable := [arithVtable, arithVtable, setVtable, derefVtable, jumpVtable, keccakVtable]

/-- The vtables of `tables()` hold their functions (`VtableSlotAt` at each of the three slots). -/
def TableVtablesAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ v ∈ tableVtables, VtableSlotAt d (addrOf v.vtable) tableNCommitted (Kraken.label! v.nCommitted) ∧
    VtableSlotAt d (addrOf v.vtable) tablePadding (Kraken.label! v.padding) ∧
    VtableSlotAt d (addrOf v.vtable) tableFill (Kraken.label! v.fill)

end

end ProverAsm.Statement.Build.X64
