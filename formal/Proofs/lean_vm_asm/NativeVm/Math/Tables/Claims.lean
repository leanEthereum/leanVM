module

public import NativeVm.Math.Tables.Rows
public import NativeVm.Math.Layout
public meta import NativeVm.Math.Layout
public meta import NativeVm.Math.Tables.Rows

/-!
# The tables' column claims
-/

@[expose] public section

namespace NativeVm.Math.Tables

open NativeVm.Model LeanVM.Parameters

/-- A table's claims on its committed columns. -/
abbrev tableClaimsOf (base : Nat) (pt vals : Array EW) : Array ColumnClaimW :=
  (vals.zipIdx.map fun (value, column) ↦ ⟨base + column, pt, value⟩).filter
    fun c ↦ !isVirtualColumn c.column

/-- The virtual-column table agrees with its index range. -/
theorem isVirtualColumn_eq_virtualF (c : Nat) : isVirtualColumn c = NativeVm.Math.Layout.virtualF c := by
  by_cases hc : c < columnCount
  · rw [isVirtualColumn_eq hc, NativeVm.Math.Layout.keccakVirtual_eq c
      (by simpa only [NativeVm.Math.Layout.columnCount_eq] using hc)]
  · have hs : keccakVirtualTable.size = columnCount := by simp [keccakVirtualTable]
    have h' : ¬ c < keccakVirtualTable.size := by simpa only [hs] using hc
    rw [NativeVm.Math.Layout.columnCount_eq] at hc
    simp [isVirtualColumn, Array.getElem?_eq_none (Nat.le_of_not_gt h'), NativeVm.Math.Layout.virtualF,
      show ¬ c < 179 by omega]

/-- How many of a table's columns in `[base, base + width)` are committed. -/
def committedWidth (base width : Nat) : Nat :=
  ((List.range' 0 width).filter fun c ↦ !NativeVm.Math.Layout.virtualF (base + c)).length

/-- The count of committed claims of a table, independent of the evaluations' values. -/
theorem tableClaimsOf_size (base : Nat) (pt vals : Array EW) :
    (tableClaimsOf base pt vals).size = committedWidth base vals.size := by
  rw [← Array.length_toList, tableClaimsOf, Array.toList_filter, Array.toList_map, List.filter_map,
    List.length_map, Array.toList_zipIdx, committedWidth, ← Array.length_toList (xs := vals),
    ← List.zipIdx_map_snd 0 vals.toList, List.filter_map, List.length_map]
  simp only [Function.comp_def, isVirtualColumn_eq_virtualF]

/-- The tables' widths after dropping virtual columns. -/
def committedWidths : List Nat :=
  (globalColumnBasesW.toList.zip widths).map fun (base, width) ↦ committedWidth base width

theorem globalColumnBasesW_eq : globalColumnBasesW = #[6, 21, 36, 44, 59, 73] := by native_decide

theorem committedWidths_eq : committedWidths = [15, 15, 8, 15, 14, 74] := by
  rw [committedWidths, globalColumnBasesW_eq]
  native_decide

/-- The first `t` tables' column claims. -/
def claimsPrefix (ev : Array (Array EW × Array EW)) (t : Nat) : Array ColumnClaimW :=
  (((globalColumnBasesW.zip ev).extract 0 t).flatMap fun (base, point, values) ↦
    values.zipIdx.map fun (value, column) ↦ ⟨base + column, point, value⟩).filter
    fun c ↦ !isVirtualColumn c.column

theorem claimsPrefix_six {ev : Array (Array EW × Array EW)} (hev : ev.size = 6) :
    claimsPrefix ev 6 = tableColumnClaims ev := by
  rw [claimsPrefix, Array.extract_eq_self_of_le (by rw [Array.size_zip, hev, globalColumnBasesW_eq]; native_decide)]
  rfl

theorem claimsPrefix_zero (ev : Array (Array EW × Array EW)) : claimsPrefix ev 0 = #[] := by
  simp [claimsPrefix]

theorem claimsPrefix_succ {ev : Array (Array EW × Array EW)} (hev : ev.size = 6) {t : Nat} (ht : t < 6) :
    claimsPrefix ev (t + 1) = claimsPrefix ev t ++ tableClaimsOf (globalColumnBasesW[t]'(by rw [globalColumnBasesW_eq]; exact ht))
      (ev.getD t (#[], #[])).1 (ev.getD t (#[], #[])).2 := by
  have hzip : t < (globalColumnBasesW.zip ev).size := by
    rw [Array.size_zip, hev, globalColumnBasesW_eq]
    exact ht
  rw [claimsPrefix, Array.extract_succ_right (by omega) hzip, Array.flatMap_push,
    Array.filter_append (by simp), Array.getElem_zip]
  simp [claimsPrefix, tableClaimsOf, Array.getD_eq_getD_getElem?, hev, ht]

theorem claimsPrefix_size {ev : Array (Array EW × Array EW)} (hev : ev.size = 6)
    (hwid : ∀ t < 6, (ev.getD t (#[], #[])).2.size = widths.getD t 0) :
    ∀ t ≤ 6, (claimsPrefix ev t).size = (committedWidths.take t).sum := by
  intro t ht
  induction t with
  | zero => simp [claimsPrefix_zero]
  | succ t ih =>
    rw [claimsPrefix_succ hev (by omega), Array.size_append, ih (by omega), tableClaimsOf_size, hwid t (by omega)]
    have ht' : t < 6 := by omega
    have hwidth : committedWidth (globalColumnBasesW[t]'(by rw [globalColumnBasesW_eq]; exact ht'))
        (widths.getD t 0) = committedWidths.getD t 0 := by
      interval_cases t <;> rfl
    rw [hwidth]
    have hs : ∀ t < 6, (committedWidths.take (t + 1)).sum =
        (committedWidths.take t).sum + committedWidths.getD t 0 := by
      rw [committedWidths_eq]
      native_decide
    rw [hs t ht']

theorem globalColumnBasesW_get {t : Nat} (ht : t < 6) :
    globalColumnBasesW[t]'(by rw [globalColumnBasesW_eq]; exact ht) = 6 + (widths.take t).sum := by
  simp only [globalColumnBasesW_eq]
  interval_cases t <;> rfl

theorem committedWidths_prefix_le {t : Nat} (ht : t ≤ 6) : (committedWidths.take t).sum ≤ 141 := by
  rw [committedWidths_eq]
  interval_cases t <;> native_decide

theorem committedWidths_prefix_six : (committedWidths.take 6).sum = 141 := by
  rw [committedWidths_eq]
  native_decide

theorem widths_prefix_succ {t : Nat} (ht : t < 6) :
    (widths.take (t + 1)).sum = (widths.take t).sum + widths.getD t 0 := by
  interval_cases t <;> native_decide

/-- Phase 4 returns one claim per committed table column. -/
theorem tableColumnClaims_size {ev : Array (Array EW × Array EW)} (hev : ev.size = 6)
    (hwid : ∀ t < 6, (ev.getD t (#[], #[])).2.size = widths.getD t 0) :
    (tableColumnClaims ev).size = 141 := by
  rw [← claimsPrefix_six hev, claimsPrefix_size hev hwid 6 le_rfl, committedWidths_prefix_six]

end NativeVm.Math.Tables
