module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Bus.Layout
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# More read-only tables of the x86-64 prover pin

The table lists that the inventory (`StatementX64/Rodata.lean`) joins and that no contract of `Statement/` states
yet, each entry a label and the bytes the pinned assembly holds under it. `Bus.tablesRodataAll` and
`Commit.X64.commitTablesAll` hold `Bus.tablesRodata` and `Commit.X64.commitTables`, which the contracts state, and
what else the same code reads.
-/

@[expose] public section

namespace ProverAsm.Statement.Build.X64

open NativeRustcX64 LeanVM.Protocol.KeccakHash ProverAsm.Statement ProverAsm.Statement.Commit

/-- What `tables::tables()` and its callers read beside the vtables: `GLOBAL_COLUMN_BASES` (`6, 21, 36, 44, 59,
73`) and the `Arith` tables' `is_xor` bytes, `1` for `XOR` (`.Lanon.fa7bb112913a791c48da4d7d7df50f96.255`) and `0`
for `MUL` (`.Lanon.d74135bdccc798679365a46b1d65ca28.126`), the `&dyn Table` data `tables()` hands out. -/
def tablesDataTables : List (Label × List UInt8) :=
  [(globalColumnBasesLabel, [6, 21, 36, 44, 59, 73].flatMap wordBytes),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.255", [1]), (".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0])]

/-- `cpu::layout::layout_of`'s constants (`.LCPI327_*`): `table_log_heights`'
(`_0` to `_5`: the sign bits, the leading-zero nibble table and its mask, `64`, the de Bruijn-like byte table of the
16-byte `vmovdqa`), `stacked_blocks`' and `column_kappas`' vector lanes (`_6` to `_17`) and `committed_lanes`' (`_18`
to `_21`). -/
def layoutOfConsts : List (Label × List UInt8) :=
  [(".LCPI327_0", wordBytes 0x8000000000000000), (".LCPI327_1", wordBytes 0x8000000000000001),
    (".LCPI327_2", [4, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
    (".LCPI327_3", List.replicate 32 15), (".LCPI327_4", wordBytes 64),
    (".LCPI327_5", [0, 27, 54, 45, 108, 119, 90, 65, 216, 195, 238, 245, 180, 175, 130, 153]),
    (".LCPI327_6", [28, 29, 30, 31].flatMap wordBytes), (".LCPI327_7", [24, 25, 26, 27].flatMap wordBytes),
    (".LCPI327_8", [20, 21, 22, 23].flatMap wordBytes), (".LCPI327_9", [16, 17, 18, 19].flatMap wordBytes),
    (".LCPI327_10", [12, 13, 14, 15].flatMap wordBytes), (".LCPI327_11", [8, 9, 10, 11].flatMap wordBytes),
    (".LCPI327_12", [4, 5, 6, 7].flatMap wordBytes), (".LCPI327_13", [0, 1, 2, 3].flatMap wordBytes),
    (".LCPI327_14", wordBytes 0x8000000000000049), (".LCPI327_15", wordBytes 0x8000000000000056),
    (".LCPI327_16", wordBytes 0xffffffffffffff4d), (".LCPI327_17", wordBytes 0x7fffffffffffffa8),
    (".LCPI327_18", (List.range 32).map fun i ↦ (32 - i).toUInt8), (".LCPI327_19", wordBytes 32),
    (".LCPI327_20", wordBytes 63), (".LCPI327_21", wordBytes 1)]

/-- The slices the tables' `count_columns` return, which `layout_of` reads word by word:
`SetTable`'s `[6, 7]` (`.515`), `Arith`'s and `DerefTable`'s `[11, 12, 13, 14]` (`.517`), `JumpTable`'s
`[8, 9, 10, 11]` (`.518`), `KeccakTable`'s `106` to `136` (`.519`). -/
def countColumnsTables : List (Label × List UInt8) :=
  [(".Lanon.fa7bb112913a791c48da4d7d7df50f96.515", [6, 7].flatMap wordBytes),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.517", [11, 12, 13, 14].flatMap wordBytes),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.518", [8, 9, 10, 11].flatMap wordBytes),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.519", (List.range 31).flatMap fun i ↦ wordBytes (106 + i).toUInt64)]

/-- `cpu::layout::offset_coords`' constant (`.LCPI469_0`, read by `vmovaps`):
the words `8, 8, 0, 8`. -/
def offsetCoordsTables : List (Label × List UInt8) := [(".LCPI469_0", [8, 8, 0, 8].flatMap wordBytes)]

/-- What `layout_of`'s own code and its callees but `verifier::layout::tables` and `stack_offsets` read: its
constants, `tables::tables()`' data, the `count_columns` slices and `offset_coords`' constant. -/
def layoutOfTables : List (Label × List UInt8) :=
  layoutOfConsts ++ tablesDataTables ++ countColumnsTables ++ offsetCoordsTables

/-- The constants of `verifier::keccak::weights_of` (`.LCPI1159_*`), the inlined `E · K` product's: the masks
of the four classes of bit positions, the byte reversal and the nibble tables of its bit reversal. -/
def weightsOfRodata : List (Label × List UInt8) :=
  let c0 : UInt8 := 0x11; let c1 : UInt8 := 0x22; let c2 : UInt8 := 0x44; let c3 : UInt8 := 0x88
  [(".LCPI1159_0", [c1, c0].flatMap (List.replicate 8)),
    (".LCPI1159_1", [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8]), (".LCPI1159_2", List.replicate 16 15),
    (".LCPI1159_3", [0, 128, 64, 192, 32, 160, 96, 224, 16, 144, 80, 208, 48, 176, 112, 240]),
    (".LCPI1159_4", [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15]),
    (".LCPI1159_5", [c3, c1].flatMap (List.replicate 8)), (".LCPI1159_6", [c0, c2].flatMap (List.replicate 8)),
    (".LCPI1159_9", List.replicate 16 c3),
    (".LCPI1159_7", [c2, c3, c1, c0].flatMap (List.replicate 8)),
    (".LCPI1159_8", [c0, c1, c3, c2].flatMap (List.replicate 8))]

/-- What `weights_of` and the two window functions read: its constants and the word windows. -/
def weightsOfTables : List (Label × List UInt8) := weightsOfRodata ++ keccakWindowsTables

end ProverAsm.Statement.Build.X64

namespace ProverAsm.Statement.Bus

open NativeRustcX64

/-- `leaf::BusForm::scaled`'s constant: `.LCPI334_0`, the lookup of `F192`'s reduction. -/
def scaledTables : List (Label × List UInt8) := [(".LCPI334_0", reduceNibbles)]

/-- What the four `format!` loops of `verifier::layout::keccak_columns` read: the template `"{}_{}"`, the prefix
`"in"`, and the templates `"out_{}"`, `"inw_{}"` and `"cnt_{}"`, each a literal piece and one argument. -/
def keccakColumnsTables : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.39", [0xc0, 0x01, 0x5f, 0xc0, 0x00]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.284", [0x69, 0x6e]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.69", [0x04, 0x6f, 0x75, 0x74, 0x5f, 0xc0, 0x00]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.70", [0x04, 0x69, 0x6e, 0x77, 0x5f, 0xc0, 0x00]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.71", [0x04, 0x63, 0x6e, 0x74, 0x5f, 0xc0, 0x00])]

/-- What `verifier::layout::tables` reads, with its `format!` loops' strings. -/
def tablesRodataAll : List (Label × List UInt8) := tablesRodata ++ keccakColumnsTables

end ProverAsm.Statement.Bus

namespace ProverAsm.Statement.Commit.X64

open NativeRustcX64

/-- `ZERO_STATE`, the zero Keccak state whose address `MerkleBuilder::absorb` passes to
`hash_many_from_state_uninit`. -/
def zeroStateTable : Label × List UInt8 :=
(".Lanon.8452a034753561ef8dfe2924a1481160.226", List.replicate 200 0)

/-- The read-only data `MerkleBuilder::absorb` and its callees read: `ZERO_STATE` and
`hash_many_from_state_uninit`'s tables. -/
def absorbTables : List (Label × List UInt8) := zeroStateTable :: Keccak.hashManyTables

/-- `commit_keeping`'s read-only data with that of `absorb`, but for the round constants (`Keccak.rcLabel`), which its
contract states apart. -/
def commitTablesAll : List (Label × List UInt8) :=
  commitTables ++ absorbTables.filter (·.1 ≠ Keccak.rcLabel)

end ProverAsm.Statement.Commit.X64
