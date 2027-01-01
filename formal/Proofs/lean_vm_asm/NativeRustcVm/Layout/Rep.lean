module

public import NativeRustcVm.Arrays.Read
public import NativeRustcVm.Transcript.Rep
public import NativeVm.Literal
public import NativeVm.Model.Claims

/-!
# The layout, the forms and the column claims in memory

The crate's `#[repr(C)]` structs of `layout.rs` and `stack.rs` (offsets: `offset_of!`) represent
the model's values (`NativeVm/Model/Layout.lean`, `Claims.lean`):

| struct | bytes | fields | represents |
|---|---|---|---|
| `TermW` | `32` | `degree` `0`, `cols[2]` `2`, `coeff` `8` | `TermW` (`TermWAt`): the monomial's columns, at most two |
| `FormBuf` | `20008` | `len` `0`, `terms[625]` `8` | `FormW` (`FormBufAt`), at most `formCap` terms |
| `PlacementAt` | `24` | `present` `0`, `variable_count` `8`, `index` `16` | `Option Placement` (`PlacementWAt`) |
| `LayoutW` | `6320` | `log_memory` `0`, `log_bytecode` `8`, `stack_log` `16`, `stack_lanes` `24`, `table_log_heights[6]` `32`, `rows[6]` `80`, `placements[258]` `128` | `LayoutW` (`LayoutWAt`) |
| `ColumnClaimW` | `904` | `column` `0`, `point: Buf<EW, 36>` `8`, `value` `880` | `ColumnClaimW` (`ColumnClaimAt`) |
| `ClaimsW = Buf<ColumnClaimW, 160>` | `144648` | `len` `0`, `items` `8` | `Array ColumnClaimW` (`ClaimsWAt`) |
| `EqClaimW` | `800` | `z: Buf<EW, 32>` `0`, `value` `776` | the stack claim `⟨.eq z, value⟩` (`EqClaimAt`) |

The Rust's `LayoutW` keeps the tables' row counts in place of the model's bus blocks, which are
`busBlocks` of the heights and those rows (`LayoutWAt.rows`). A term's unused `cols` words, a
`none` placement's coordinates and the entries past a buffer's count are unconstrained.
-/

namespace NativeRustcVm.Layout

open NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVm.Transcript (off)

@[expose] public section

/-! ## Sizes -/

/-- `TermW`'s bytes. -/
def termBytes : Nat := 32
/-- `FORM_CAP`: the most terms of a `FormBuf`. -/
def formCap : Nat := 625
/-- The forms of every bus tuple, the length of `FORMS`. -/
def formCount : Nat := 651
/-- `FORMS`' bytes: `16` a span. -/
def formSpansBytes : Nat := 16 * formCount
/-- The terms of every form, the length of `TERMS`. -/
def termCount : Nat := 1602
/-- `FormBuf`'s bytes. -/
def formBufBytes : Nat := 8 + termBytes * formCap
/-- `PlacementAt`'s bytes. -/
def placementBytes : Nat := 24
/-- `COLUMN_COUNT`. -/
def columnCountW : Nat := lit% columnCount
/-- `LayoutW`'s bytes. -/
def layoutBytes : Nat := 128 + placementBytes * columnCountW
/-- `LayoutW.placements`' bytes. -/
def placementsBytes : Nat := placementBytes * columnCountW
/-- The `[usize; COLUMN_COUNT]` `column_kappas` returns and `placements_of` reads. -/
def kappasBytes : Nat := 8 * columnCountW
/-- `POINT_CAP`: a column claim's point. -/
def pointCap : Nat := 36
/-- `CLAIM_CAP`: the most column claims. -/
def claimCap : Nat := 160
/-- `ColumnClaimW.value` begins after the column and the point buffer. -/
def columnClaimValueOff : Nat := 8 + (8 + 24 * pointCap)
/-- `ColumnClaimW`'s bytes. -/
def columnClaimBytes : Nat := columnClaimValueOff + 24
/-- `ClaimsW`'s bytes. -/
def claimsBytes : Nat := 8 + columnClaimBytes * claimCap
/-- `STACK_CAP`: a point on the stack. -/
def stackCap : Nat := 32
/-- `EqClaimW`'s bytes. -/
def eqClaimBytes : Nat := 8 + 24 * stackCap + 24

theorem formBufBytes_eq : formBufBytes = lit% formBufBytes := rfl
theorem layoutBytes_eq : layoutBytes = lit% layoutBytes := rfl
theorem kappasBytes_eq : kappasBytes = lit% kappasBytes := rfl
theorem claimsBytes_eq : claimsBytes = lit% claimsBytes := rfl

/-! ## Numbers -/

/-- Numbers as `usize` words. -/
def natWords (xs : Array Nat) : List UInt64 := xs.toList.map Nat.toUInt64

/-! ## Forms -/

/-- **A term** at `a`: its degree at byte `0`, up to two columns at byte `2`, its coefficient
at byte `8`. The two padding bytes are unconstrained. -/
structure TermWAt (d : Mem 64) (a : BitVec 64) (t : TermW) : Prop where
  degree_le : t.cols.size ≤ 2
  degree : BytesAt d a (shortBytes t.cols.size)
  cols_lt : ∀ i (h : i < t.cols.size), t.cols[i] < 2 ^ 16
  cols : ∀ i (h : i < t.cols.size), BytesAt d (off a (2 + 2 * i)) (shortBytes t.cols[i])
  coeff : EWAt d (off a 8) t.coeff

/-- The terms from `a`, end to end (a `&[TermW]` slice, or a `FormBuf`'s entries). -/
def TermsAt (d : Mem 64) (a : BitVec 64) (f : FormW) : Prop :=
  ∀ i (h : i < f.size), TermWAt d (off a (termBytes * i)) f[i]

/-- **A form** at `a`: at most `formCap` terms, the count, then the terms
from byte `8`. -/
structure FormBufAt (d : Mem 64) (a : BitVec 64) (f : FormW) : Prop where
  len_le : f.size ≤ formCap
  len : WordAt d a f.size.toUInt64
  terms : TermsAt d (off a 8) f

/-! ## The layout -/

/-- **A placement** at `a` (`PlacementAt`, 24 bytes): `present` `0` for `none`; `1`, then the
variable count and the index, for `some`. -/
def PlacementWAt (d : Mem 64) (a : BitVec 64) : Option Placement → Prop
  | none => WordAt d a 0
  | some p => WordAt d a 1 ∧ p.variableCount < 2 ^ 64 ∧ p.index < 2 ^ 64 ∧
      WordAt d (off a 8) p.variableCount.toUInt64 ∧ WordAt d (off a 16) p.index.toUInt64

/-- **The layout** at `a` represents `L`: the log-sizes (at most `30`, as `buildLayout` checks),
the stack's log-size and committed lanes, the tables' log-heights (at most `30`), row counts
(at most `2 ^ 30`), and the global columns' placements. -/
structure LayoutWAt (d : Mem 64) (a : BitVec 64) (L : LayoutW) : Prop where
  log_memory_le : L.logMemory ≤ 30
  log_memory : WordAt d a L.logMemory.toUInt64
  log_bytecode_le : L.logBytecode ≤ 30
  log_bytecode : WordAt d (off a 8) L.logBytecode.toUInt64
  stack_log_lt : L.stackLog < 2 ^ 64
  stack_log : WordAt d (off a 16) L.stackLog.toUInt64
  stack_lanes_lt : L.stackLanes < 2 ^ 64
  stack_lanes : WordAt d (off a 24) L.stackLanes.toUInt64
  heights_size : L.tableLogHeights.size = nTables
  heights_le : ∀ h ∈ L.tableLogHeights, h ≤ 30
  heights : WordsAt d (off a 32) (L.tableLogHeights.toList.map Nat.toUInt64)
  rows : ∃ rows : Array Nat, rows.size = nTables ∧ (∀ r ∈ rows, r ≤ 2 ^ 30) ∧
    WordsAt d (off a 80) (rows.toList.map Nat.toUInt64) ∧
    busBlocks L.tableLogHeights rows = (L.push, L.pull, L.count)
  placements_size : L.placements.size = columnCountW
  placements : ∀ c (h : c < L.placements.size),
    PlacementWAt d (off a (128 + placementBytes * c)) L.placements[c]

/-! ## The claims -/

/-- **A column claim** at `a` (`ColumnClaimW`, 904 bytes): the column, the point (a
`Buf<EW, 36>`), the value. -/
structure ColumnClaimAt (d : Mem 64) (a : BitVec 64) (c : ColumnClaimW) : Prop where
  column_lt : c.column < 2 ^ 64
  column : WordAt d a c.column.toUInt64
  point : BufEWAt d (off a 8) pointCap c.point.toList
  value : EWAt d (off a columnClaimValueOff) c.value

/-- **The column claims** at `a` (`ClaimsW`, a `Buf<ColumnClaimW, 160>`, 144648 bytes): at most
`claimCap`, the count, then claim `i` at byte `8 + columnClaimBytes * i`. -/
structure ClaimsWAt (d : Mem 64) (a : BitVec 64) (cs : Array ColumnClaimW) : Prop where
  len_le : cs.size ≤ claimCap
  len : WordAt d a cs.size.toUInt64
  claims : ∀ i (h : i < cs.size), ColumnClaimAt d (off a (8 + columnClaimBytes * i)) cs[i]

/-- **An equality claim** at `a` (`EqClaimW`, 800 bytes): the stack claim `⟨.eq z, value⟩`, `z`
a `Buf<EW, 32>`, the value at byte `776`. -/
def EqClaimAt (d : Mem 64) (a : BitVec 64) (z : Array EW) (value : EW) : Prop :=
  BufEWAt d a stackCap z.toList ∧ EWAt d (off a (8 + 24 * stackCap)) value

end

end NativeRustcVm.Layout
