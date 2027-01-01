module

public import NativeRustcVm.Bus.Rep
public import NativeVm.Model.Tables

/-!
# The table sumcheck's result in memory

`table_phase` (`Bridge/rustc_vm/vm/src/tables.rs`) writes each table's point and evaluations into an array
`[TableEvalW; N_TABLES]` (`#[repr(C)]`, `tableEvalBytes` bytes each), the model's `tablePhase` result
`Array (Array EW × Array EW)`:

| offset | field | holds |
|---|---|---|
| `0` | `point` | `Buf<EW, 30>` (`728` bytes): the table's point, its first log-height coordinates |
| `728` | `values` | `Buf<EW, WIDTH_CAP>`: the table's evaluations |

`keccak_phase` reads `KECCAK`'s entry, and `tableColumnClaims` reads every table's.

`table_phase` reads besides the tables' log-heights, six words (`HeightsAt`: the layout's
`table_log_heights`, each at most `30`), and the bus's forms (`NativeRustcVm.Bus.FormsAt`).
-/

namespace NativeRustcVm.Tables

open NativeVm.Model NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVm.Transcript (off)

@[expose] public section

/-- `TABLE_POINT_CAP`: a table's point holds at most `30` coordinates. -/
def tablePointCap : Nat := 30

/-- `WIDTH_CAP`: the widest table, `KECCAK`'s. -/
def widthCap : Nat := 191

/-- The offset of a `TableEvalW`'s `values`. -/
def valuesOff : Nat := 8 + 24 * tablePointCap

/-- A `TableEvalW`'s bytes. -/
def tableEvalBytes : Nat := valuesOff + (8 + 24 * widthCap)

/-- The bytes of the `N_TABLES` entries. -/
def tableEvalsBytes : Nat := nTables * tableEvalBytes

theorem tableEvalBytes_eq : tableEvalBytes = lit% tableEvalBytes := rfl
theorem tableEvalsBytes_eq : tableEvalsBytes = lit% tableEvalsBytes := by decide +kernel

/-- The `TableEvalW` at `p` holds the table's point `e.1` and evaluations `e.2`. -/
def TableEvalAt (d : Mem 64) (p : BitVec 64) (e : Array EW × Array EW) : Prop :=
  BufEWAt d p tablePointCap e.1.toList ∧
    BufEWAt d (p + BitVec.ofNat 64 valuesOff) widthCap e.2.toList

/-- **The table sumcheck's result**: the `N_TABLES` entries from `p` hold the tables' points and
evaluations, `evals`. -/
def TableEvalsAt (d : Mem 64) (p : BitVec 64) (evals : Array (Array EW × Array EW)) : Prop :=
  evals.size = nTables ∧
    ∀ i (h : i < evals.size), TableEvalAt d (p + BitVec.ofNat 64 (tableEvalBytes * i)) evals[i]

/-- The tables' log-heights at `a`: six words, each at most `30` (`table_log_heights`). -/
def HeightsAt (d : Mem 64) (a : BitVec 64) (heights : Array Nat) : Prop :=
  heights.size = nTables ∧ (∀ h ∈ heights, h ≤ 30) ∧
    WordsAt d a (heights.toList.map Nat.toUInt64)

/-- The rows `table_terms` walks: each table, its log-height, its forms, its weight. -/
def tableRows (heights : Array Nat) (forms : Array (Array FormW)) (weights : Array EW) :
    Array (TableW × Nat × Array FormW × EW) :=
  tablesW.zip (heights.zip (forms.zip weights))

end

public section

/-- The layout's log-heights. -/
theorem _root_.NativeRustcVm.Layout.LayoutWAt.heightsAt {d : Mem 64} {a : BitVec 64}
    {L : LayoutW} (h : LayoutWAt d a L) : HeightsAt d (off a 32) L.tableLogHeights :=
  ⟨h.heights_size, h.heights_le, h.heights⟩
end

end NativeRustcVm.Tables
