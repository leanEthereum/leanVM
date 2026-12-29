module

public import Bridge.ProverAsm.Statement.Bus.Layout
public import ProverX64V3Clmul.Execute.FormatContract

/-!
# What `tables` needs of the linked image besides `layoutImage`

- `LayoutLinked`: two addresses are not null, and two objects do not reach the top of the address space. A Rust
  reference is never null, so rustc uses `0` for the empty case of an `Option` of an iterator, and an iterator holds
  the address after its last element. No clause of `LinkOk` or `FileAt` says this. It is a premise, and the linked image
  has to give it.
- `fmtTemplates`: the templates of `tables`' own `format!` calls, which the shared `tablesRodata` does not list.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Bus

@[expose] public section

/-- The prefix `"in"` of the names of the input lanes. -/
def inPrefixLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.284"

/-- **The linked addresses that the proof of `tables` needs**: `KECCAK_HEAD` and the prefix `"in"` are not at the null
address, the 288 bytes of `KECCAK_HEAD` end strictly below `2 ^ 64`, and the first 32 bytes of `String`'s `fmt::Write`
table, which `layoutImage` and `formatImage` list in pieces, do not wrap around. -/
def LayoutLinked [Kraken.Labels] : Prop :=
  (Kraken.label! inPrefixLabel).toBitVec ≠ 0 ∧ (Kraken.label! keccakHeadLabel).toBitVec ≠ 0 ∧
    (Kraken.label! keccakHeadLabel).toBitVec.toNat + 288 < 2 ^ 64 ∧
    NoWrap (addrOf strWriteVtLabel) 32

/-- The templates of `keccak_columns`' four `format!` loops: `"{}_{}"` (`.Lanon….39`), the
prefix `"in"` (`.Lanon….284`), and `"out_{}"`, `"inw_{}"` and `"cnt_{}"` (`.Lanon….69` to `.71`), each a literal piece
of 4 bytes and one argument. The shared `tablesRodata` does not list them. -/
def fmtTemplates : List (Label × List UInt8) :=
  [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.39", [0xc0, 0x01, 0x5f, 0xc0, 0x00]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.284", [0x69, 0x6e]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.69", [0x04, 0x6f, 0x75, 0x74, 0x5f, 0xc0, 0x00]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.70", [0x04, 0x69, 0x6e, 0x77, 0x5f, 0xc0, 0x00]),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.71", [0x04, 0x63, 0x6e, 0x74, 0x5f, 0xc0, 0x00])]

/-- The constants that `tables` itself reads: the shared list and the templates. -/
def tablesRodataI : List (Label × List UInt8) := tablesRodata ++ fmtTemplates

end

end ProverAsm.Bus.X64.LayoutTables
