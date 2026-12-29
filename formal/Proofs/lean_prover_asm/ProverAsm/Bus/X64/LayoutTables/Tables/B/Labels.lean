module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phases A to C: the read-only tables they read

Phases A to C read read-only data the walker resolves only through label regions, which a cut has from `tables`'
entry on (a label region cannot be new at an edge), until phase D's entry drops them. Phase B reads `KECCAK_HEAD`'s
table of `&str`s (`keccakHeadLabel`) and its 18 names (the inlined `cols(KECCAK_HEAD, ["o_x0", "o_x1"])` compares
them with `"o_x0"` and `"o_x1"`, themselves two of the names), the `place` columns (`.LCPI1172_3`, `.LCPI1172_4`),
the operands' iterator's bounds (`.LCPI1172_5`), the cells' lanes in the even and odd layouts (`.LCPI1172_6` to
`.LCPI1172_21`) and `VALUE_AT` (`.Lanon….287`); phase C's padding loop reads `OUTPUT_WINDOWS`.

`labsB` lists them (label, ghost from 60 on, bytes), `cutG`'s `labs`; `labWB` their words, the regions from 10 on.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- `VALUE_AT`'s entry in `tablesRodata`. -/
def valueAtRodata : List (Label × List UInt8) := [(valueAtLabel, wordsLE [42, 62])]


/-- The 32-byte tables B reads (`.LCPI1172_3` to `.LCPI1172_21`), each in `tablesRodata`. -/
def lcpiB : List (Label × List UInt8) := (tablesRodata.drop 3).take 19

theorem lcpiB_labels : lcpiB.map (·.1) =
    [".LCPI1172_3", ".LCPI1172_4", ".LCPI1172_5", ".LCPI1172_6", ".LCPI1172_7", ".LCPI1172_8", ".LCPI1172_9",
      ".LCPI1172_10", ".LCPI1172_11", ".LCPI1172_12", ".LCPI1172_13", ".LCPI1172_14", ".LCPI1172_15", ".LCPI1172_16",
      ".LCPI1172_17", ".LCPI1172_18", ".LCPI1172_19", ".LCPI1172_20", ".LCPI1172_21"] := by
  decide +kernel

/-- The tables a label region holds the bytes of: the names, the 32-byte tables, `VALUE_AT`, `OUTPUT_WINDOWS`. -/
def bytesB : List (Label × List UInt8) :=
  keccakHeadNames ++ lcpiB ++ valueAtRodata ++ [(outputWindowsLabel, outputWindowsBytes)]

theorem bytesB_sub : ∀ t ∈ bytesB, t ∈ tablesRodataI := by
  simp only [bytesB, List.mem_append]
  rintro t (((h | h) | h) | h)
  · exact keccakHeadNames_rodata.1 t h
  all_goals decide +revert +kernel

/-- B's label regions (label, ghost, bytes): `KECCAK_HEAD`'s table (ghost 60), then `bytesB` (ghosts from 61). -/
def labsB : List (Label × Nat × Nat) :=
  (keccakHeadLabel, 60, 16 * keccakHeadNames.length) :: bytesB.zipIdx.map fun (t, j) => (t.1, 61 + j, t.2.length)

/-- The little-endian value of the bytes `bs`. -/
def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- A table's words in region `r`: 8-byte words when its length is a multiple of 8, else its bytes. -/
def tabW (r : Nat) (bs : List UInt8) : List Write :=
  if bs.length % 8 = 0 then
    (List.range (bs.length / 8)).map fun w => ⟨r, 8 * w, 8, .lit (leNat ((bs.drop (8 * w)).take 8))⟩
  else bs.zipIdx.map fun (b, i) => ⟨r, i, 1, .lit b.toNat⟩

/-- The words of B's label regions, the regions from 10 on: `KECCAK_HEAD`'s pairs (a name's label and its length),
then each table's (`tabW`). -/
def labWB : List Write :=
  (keccakHeadNames.zipIdx.flatMap fun (t, i) =>
      [⟨10, 16 * i, 8, .label t.1⟩, ⟨10, 16 * i + 8, 8, .lit t.2.length⟩]) ++
    bytesB.zipIdx.flatMap fun (t, j) => tabW (11 + j) t.2

end

end ProverAsm.Bus.X64.LayoutTables.Tables
