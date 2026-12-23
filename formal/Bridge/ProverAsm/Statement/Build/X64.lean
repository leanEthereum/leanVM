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
  `n_committed_columns` (`24`), `padding` (`40`) and `fill` (`48`) slots;
- `tableFillTables`, `keccakPaddingTables`: what the tables' `fill` and `KeccakTable::padding` and their callees read
  (`clmul`'s and the `KECCAK` fill's constants, `F64::inv`'s, `FROBENIUS`, `verifier::keccak`'s word windows);
- `tableFillVtables`: the jobs the tables' fills publish (`FillCtx::runs`' `for_each_chunk`), each with its trampoline;
- `gPowTablesLabel`: `isa::program::g_pow`'s `TABLES`, the `OnceLock` a fill's `FillCtx::g_at` builds the first time
  an index is past `gpow`.
-/

namespace ProverAsm.Statement.Build.X64

open NativeRustcX64 LeanVM.Protocol.KeccakHash ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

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

/-- `Cell::UNWRITTEN`, 32 zero bytes (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.178`, assembly line 102660), whose
address the memory image and the tables' fills take for a cell of no page. -/
def unwrittenCellLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178"
def unwrittenCellTables : List (Label × List UInt8) := [(unwrittenCellLabel, List.replicate 32 0)]

/-- `prove_execution`'s constants in the build and the data it reads: `.LCPI325_0`, the reduction's nibble table
(`vmovdqa`, 16-byte aligned, the serial `g_powers` path's multiplication by `g`); `.LCPI325_1`, the words `8, 0`
(`vbroadcasti128`); `GLOBAL_COLUMN_BASES` (`6, 21, 36, 44, 59, 73`); the `Arith` tables' `is_xor` bytes, `1` for
`XOR` and `0` for `MUL` (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.255`, `.Lanon.d74135bdccc798679365a46b1d65ca28.126`);
and `Cell::UNWRITTEN` (`unwrittenCellTables`). -/
def buildTables : List (Label × List UInt8) :=
  [(".LCPI325_0", nibbleReduceBytes), (".LCPI325_1", wordBytes 8 ++ List.replicate 8 0),
    (globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap wordBytes),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", [1]), (".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0])] ++
    unwrittenCellTables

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

/-! ## What the tables' fills and paddings read -/

/-- `verifier::field::clmul`'s constants (`.LCPI1155_*`, assembly lines 455011 to 455082), which the fills' `F64`
products call it for: the byte reversal and nibble masks of its table lookups and the four 2-bit masks of its
interleaved products. -/
def clmulTables : List (Label × List UInt8) :=
  [(".LCPI1155_0", [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]), (".LCPI1155_1", List.replicate 16 15),
    (".LCPI1155_2", [0, 128, 64, 192, 32, 160, 96, 224, 16, 144, 80, 208, 48, 176, 112, 240]),
    (".LCPI1155_3", [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]),
    (".LCPI1155_4", [0x22, 0x22, 0x22, 0x11].flatMap (List.replicate 8)),
    (".LCPI1155_5", [0x11, 0x11, 0x11, 0x44].flatMap (List.replicate 8)),
    (".LCPI1155_6", [0x22, 0x11, 0x44, 0x22].flatMap (List.replicate 8)),
    (".LCPI1155_7", [0x44, 0x44, 0x11, 0x44].flatMap (List.replicate 8)),
    (".LCPI1155_8", [0x44, 0x22, 0x88, 0x11].flatMap (List.replicate 8)),
    (".LCPI1155_9", [0x11, 0x88, 0x22, 0x88].flatMap (List.replicate 8)),
    (".LCPI1155_10", [0x88, 0x44, 0x44, 0x22].flatMap (List.replicate 8)), (".LCPI1155_11", List.replicate 8 0x88),
    (".LCPI1155_12", [0x22, 0x11, 0x44, 0x88].flatMap (List.replicate 8))]

/-- The `KECCAK` fill's `runs` closure's constants (`.LCPI420_*`): its lanes' byte rotations by one (`vpshufb`, 32-byte
aligned), then `clmul`'s constants, which it inlines. -/
def keccakRunsTables : List (Label × List UInt8) :=
  [(".LCPI420_0", [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14, 23, 16, 17, 18, 19, 20, 21, 22, 31, 24, 25, 26, 27, 28, 29, 30]),
    (".LCPI420_1", [1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 19, 20, 21, 22, 23, 16, 25, 26, 27, 28, 29, 30, 31, 24]),
    (".LCPI420_2", [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]), (".LCPI420_3", List.replicate 16 15),
    (".LCPI420_4", [0, 128, 64, 192, 32, 160, 96, 224, 16, 144, 80, 208, 48, 176, 112, 240]),
    (".LCPI420_5", [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]),
    (".LCPI420_6", [0x22, 0x22, 0x22, 0x11].flatMap (List.replicate 8)),
    (".LCPI420_7", [0x11, 0x11, 0x11, 0x44].flatMap (List.replicate 8)),
    (".LCPI420_8", [0x22, 0x11, 0x44, 0x22].flatMap (List.replicate 8)),
    (".LCPI420_9", [0x44, 0x44, 0x11, 0x44].flatMap (List.replicate 8)),
    (".LCPI420_10", [0x44, 0x22, 0x88, 0x11].flatMap (List.replicate 8)),
    (".LCPI420_11", [0x11, 0x88, 0x22, 0x88].flatMap (List.replicate 8)),
    (".LCPI420_12", [0x88, 0x44, 0x44, 0x22].flatMap (List.replicate 8)), (".LCPI420_13", List.replicate 8 0x88),
    (".LCPI420_14", [0x22, 0x11, 0x44, 0x88].flatMap (List.replicate 8))]

/-- A `keccak::Window`, 32 bytes: `slot`, `from`, `len`, `to`, `usize`s in that order. -/
def windowBytes (w : LeanVM.Protocol.Verifier.Window) : List UInt8 :=
  [w.slot, w.fromBit, w.len, w.toBit].flatMap fun v ↦ wordBytes v.toUInt64

/-- A `keccak::WordWindows<N, 2>` of the `n` words' windows `ws`: each word's two windows (the unused ones zero), then
each word's window count. -/
def wordWindowsBytes (n : Nat) (ws : Nat → List LeanVM.Protocol.Verifier.Window) : List UInt8 :=
  (List.range n).flatMap (fun w ↦ (ws w).flatMap windowBytes ++ List.replicate (32 * (2 - (ws w).length)) 0) ++
    (List.range n).flatMap fun w ↦ wordBytes (ws w).length.toUInt64

/-- `verifier::keccak::OUTPUT_WINDOWS` and `INPUT_WINDOWS`, the specification's `outputWordWindows` and
`inputWordWindows`. -/
def outputWindowsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak14OUTPUT_WINDOWS"
def inputWindowsLabel : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak13INPUT_WINDOWS"

/-- The `KECCAK` fill's and padding's word windows. -/
def keccakWindowsTables : List (Label × List UInt8) :=
  [(outputWindowsLabel, wordWindowsBytes LeanVM.Protocol.Verifier.keccakOutputWords
      LeanVM.Protocol.Verifier.outputWordWindows),
    (inputWindowsLabel, wordWindowsBytes LeanVM.Protocol.Verifier.keccakInputWords
      LeanVM.Protocol.Verifier.inputWordWindows)]

/-- What the five tables' `fill`s and their callees read: `clmul`'s constants, the `KECCAK` fill's, `JUMP`'s and
`F64::inv`'s reduction table (`.LCPI426_0`, `.LCPI747_0`), `FROBENIUS` (`F64::inv`), the word windows. The round
constants, which the `KECCAK` fill's `keccak_f` reads, are `keccakFTables`'. -/
def tableFillTables : List (Label × List UInt8) :=
  clmulTables ++ keccakRunsTables ++ [(".LCPI426_0", nibbleReduceBytes), (".LCPI747_0", nibbleReduceBytes)] ++
    frobeniusTables ++ keccakWindowsTables

/-- `KeccakTable::padding`'s constants: the zero state's permutation's first 24 lanes (`.LCPI418_1`, `_0`, `_2` to `_5`,
four lanes each, 32-byte aligned; the 25th a `movabsq`). It also reads `OUTPUT_WINDOWS` (`keccakWindowsTables`). -/
def keccakPaddingTables : List (Label × List UInt8) :=
  [(".LCPI418_0", [87, 208, 83, 98, 5, 78, 40, 139, 212, 111, 142, 127, 45, 164, 151, 255, 196, 71, 70, 164, 160, 229,
      254, 144, 118, 46, 25, 214, 12, 218, 91, 140]),
    (".LCPI418_1", [231, 221, 225, 64, 121, 143, 37, 241, 138, 71, 192, 51, 249, 204, 213, 132, 238, 169, 90, 166, 30,
      38, 152, 213, 77, 73, 128, 111, 48, 71, 21, 189]),
    (".LCPI418_2", [156, 5, 25, 27, 247, 166, 48, 173, 100, 252, 143, 208, 183, 90, 147, 48, 53, 214, 23, 35, 63, 169,
      90, 235, 3, 33, 113, 13, 38, 230, 166, 169]),
    (".LCPI418_3", [95, 85, 207, 219, 22, 124, 165, 129, 38, 200, 71, 3, 205, 49, 184, 67, 159, 86, 165, 17, 26, 47,
      242, 1, 97, 174, 217, 33, 90, 99, 229, 5]),
    (".LCPI418_4", [242, 112, 201, 140, 242, 254, 190, 100, 17, 102, 196, 123, 149, 112, 54, 97, 203, 14, 208, 79, 85,
      90, 124, 184, 200, 50, 207, 28, 138, 232, 62, 140]),
    (".LCPI418_5", [20, 38, 58, 174, 34, 121, 12, 148, 228, 9, 197, 162, 36, 249, 65, 24, 194, 101, 4, 231, 38, 53,
      245, 22, 59, 161, 48, 127, 233, 68, 246, 117])]

/-- The vtables of the jobs the five tables' fills publish (`FillCtx::runs`' `for_each_chunk`). -/
def arithFillVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.34"
def setFillVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.31"
def derefFillVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.33"
def jumpFillVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.32"
def keccakFillVtableLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.30"

/-- The fills' jobs' vtables, with their trampolines. -/
def tableFillVtables : List (Label × Label) :=
  [(arithFillVtableLabel,
    "_RNCINvMNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_7FillCtx4runsKjf_NCINvB4_4colsKB1a_NtNtNtB7_3cpu5trace4XrowNCNvXs_B5_NtB5_5ArithNtB5_5Table4fill0E0Es0_0B7_"),
   (setFillVtableLabel,
    "_RNCINvMNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_7FillCtx4runsKj8_NCINvB4_4colsKB1a_NtNtNtB7_3cpu5trace4SrowNCNvXs0_B5_NtB5_8SetTableNtB5_5Table4fill0E0Es0_0B7_"),
   (derefFillVtableLabel,
    "_RNCINvMNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_7FillCtx4runsKjf_NCINvB4_4colsKB1a_NtNtNtB7_3cpu5trace4DrowNCNvXs1_B5_NtB5_10DerefTableNtB5_5Table4fill0E0Es0_0B7_"),
   (jumpFillVtableLabel,
    "_RNCINvMNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_7FillCtx4runsKje_NCNvXs2_B5_NtB5_9JumpTableNtB5_5Table4fills0_0Es0_0B7_"),
   (keccakFillVtableLabel,
    "_RNCINvMNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_7FillCtx4runsKj89_NCNvXs3_B5_NtB5_11KeccakTableNtB5_5Table4fill0Es0_0B7_")]

/-- `isa::program::g_pow`'s `TABLES`, an `OnceLock<[Vec<K>; 2]>` (`.data`, 56 bytes): the two `Vec`s at `0` and `24`,
the `Once`'s state (a `u32`) at `48`. The pinned `std`'s futex `Once` encodes `INCOMPLETE` as `3` (the static's initial
bytes, assembly line 447508) and `COMPLETE` as `0` (`OnceLock::get`'s fast path reads the tables when the state is `0`,
`testl %eax, %eax`, line 32483; `initialize` returns at once on `0`, line 35273); `RUNNING` and `QUEUED`, the other
values, are an initialization in progress. -/
def gPowTablesLabel : Label := "_RNvNvNtCsd8h9mZOP97a_3isa7program5g_pow6TABLES"

/-- The vtable `OnceLock::initialize` hands `Once::call` for `TABLES` (40 bytes), and the closure at its `call_mut`
slot (`32`), which builds the tables. -/
def gPowInitVtableLabel : Label := ".Lanon.956c2138a7bb8df15f36d286a72196fe.0"
def gPowInitLabel : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockAINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt1a_8verifier5field1KEj2_E10initializeNCINvB1a_11get_or_initNCNvNtCsd8h9mZOP97a_3isa7program5g_pow0E0zE0E0B3w_"

/-- The `TABLES` initializer's vtable holds its closure. -/
def GPowInitVtableAt [Kraken.Labels] (d : DataMem) : Prop :=
  VtableSlotAt d (addrOf gPowInitVtableLabel) 32 (Kraken.label! gPowInitLabel)

/-- **`g_pow`'s `TABLES` in memory**, its buffers `Live`: its 56 bytes mapped, not wrapping around and 8-byte aligned
(`.data`, `.p2align 3`; the `Once` word at `48` is an aligned atomic word, `DrainSpecLinearizable`'s `L`), and either
not built (the `Once` state `3`) or built (state `0`): the powers `g^i` and `g^(2^16·i)` (`g = 2`), `i < 2^16`, in two
`Vec<K>`s whose buffers are `Live`. A job whose claims may build it takes `Live` the buffers apart from its bytes (`Contract.Layout.FillRel`). -/
def GPowTablesMem [Kraken.Labels] (Live : BitVec 64 × Nat → Prop) (d : DataMem) : Prop :=
  let a := addrOf gPowTablesLabel
  Mapped d a 56 ∧ NoWrap a 56 ∧ a.toNat % 8 = 0 ∧
    (WordAt d (a + 48#64) 4 3 ∨ WordAt d (a + 48#64) 4 0 ∧
      ∀ k < 2, ∃ (buf : BitVec 64) (cap : Nat), UsizeAt d (off a (24 * k)) cap ∧ UsizeAt d (off a (24 * k + 8)) buf.toNat ∧
        UsizeAt d (off a (24 * k + 16)) (2 ^ 16) ∧ 2 ^ 16 ≤ cap ∧ Live (buf, 8 * cap) ∧
        KsAt d buf ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)))

/-- **`g_pow`'s `TABLES` built** in memory `d`: its `Once` word (at `48`) is `COMPLETE`, `0` in the pinned std's
futex `Once` (`INCOMPLETE` is `3`, the static's initial value in `.data`, `POISONED` `2`, `RUNNING` `1`; a waiter
sets the `QUEUED` bit `4`). Every other state, incomplete, running, queued or poisoned, is not built: a statement
that allows writes to `TABLES`' buffers only while it is not built (`TableFillPost`) only widens its writes there.
Not lane B's `TableBuilt` (`ProverX64V3Clmul.Hints`), which is `bounded_dlog`'s `TABLE`, another static. -/
def TablesBuilt [Kraken.Labels] (d : DataMem) : Prop :=
  wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0

instance [Kraken.Labels] (d : DataMem) : Decidable (TablesBuilt d) :=
  Nat.decEq _ _

/-- `TABLES`' buffers in memory `d`, once built (`TablesBuilt`): each `Vec`'s buffer and capacity's bytes. -/
def gPowBlocks [Kraken.Labels] (d : DataMem) : List (BitVec 64 × Nat) :=
  let a := addrOf gPowTablesLabel
  if TablesBuilt d then
    (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d (off a (24 * k + 8)) 8), 8 * wordOf d (off a (24 * k)) 8)
  else []

/-- `gPowBlocks` by its `Once` word. -/
theorem gPowBlocks_eq [Kraken.Labels] (d : DataMem) : gPowBlocks d =
    if wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 then
      (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8)
    else [] := rfl

/-- **`TABLES`' buffers built by a call are new**: when `TABLES` was not built at the call's entry `m`, none of its
buffers at the return `m'` was live at the entry (`σ`): a claim that builds it allocates them. -/
def GPowBuiltFresh [Kraken.Labels] (σ : RtState) (m m' : DataMem) : Prop :=
  ¬ TablesBuilt m → ∀ b ∈ gPowBlocks m', b ∉ σ.live

/-- **`g_pow`'s `TABLES`** with the runtime at `σ`, its 56 bytes mapped and none of the runtime's: either not built
(the `Once` state `3`, as the static starts) or built (state `0`): the powers `g^i` and `g^(2^16·i)` (`g = 2`),
`i < 2^16`, in two `Vec<K>`s whose buffers are live heap blocks. A fill builds it the first time `FillCtx::g_at` is
asked for an index past `gpow` (a `DEREF`'s `o2`), and reads it after. The predicate holds before and after a call,
never mid-initialization: the initializing thread writes the tables, then stores `COMPLETE` with release ordering
(`Once::call`'s state swap), the linearization point, as for the Merkle flags' `OnceLock`
(`Contract.Commit.Merkle`'s `OnceLock<Box<[AtomicBool]>>`); a thread that reads `0` with acquire ordering sees the
tables, and one that reads `RUNNING` or `QUEUED` waits on the futex until the swap. So no call sees `RUNNING` or
`QUEUED`, and the state is `3` or `0`: `Once::call` linearizes (`TCB-runtime.md`, "`Once::call` linearizes";
`OnceCallSpec`). -/
def GPowTablesAt [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  (∀ i < 56, ¬ σ.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i)) ∧ GPowTablesMem (· ∈ σ.live) d

end

end ProverAsm.Statement.Build.X64
