module

public import NativeVm.Math.Tables.Rows
public import NativeRustcVm.Rodata
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVm.MemLemmas
public import NativeRustcVm.Sumcheck.RoundPoly
public meta import NativeVm.Math.Tables.Rows
public meta import NativeRustcVm.Rodata

/-!
# `table_terms`: the model's side

`TABLES` as words (`tablesWords`, four per table: opcode, width, padding span), each table's
width the model's (`tw_width`); the widths at most `137`; the fold over the first `i + 1` rows
from the first `i` (`foldlM_take_succ`); the elements a slice's prefix reads (`ewsOf_take`).
-/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeVm.Model NativeRustcVm

@[expose] public section

/-- A `TABLES` entry's four words. -/
def tableWords (t : Data.Table) : List UInt64 :=
  [t.opcode.toUInt64, t.width.toUInt64, t.padding.start.toUInt64, t.padding.len.toUInt64]

/-- `TABLES` as words. -/
def tablesWords : List UInt64 := Data.tables.flatMap tableWords

/-- Table `i`. -/
abbrev tb (i : Nat) : TableW := tablesW.getD i default

end

public section

theorem tables_bytes : Data.Item.bytes .tables = tablesWords.flatMap wordBytes := by
  simp only [Data.Item.bytes, tablesWords, List.flatMap_assoc]
  congr 1

theorem tablesWords_length : tablesWords.length = 24 := by native_decide

theorem tw_width {i : Nat} (hi : i < 6) :
    (tablesWords.getD (4 * i + 1) 0).toNat = (tb i).width := by
  rw [NativeVm.Math.Tables.tablesW_width hi]
  interval_cases i <;> native_decide

theorem width_le {i : Nat} (hi : i < 6) : (tb i).width ≤ 137 := by
  rw [NativeVm.Math.Tables.tablesW_width hi]
  interval_cases i <;> native_decide

/-- **The fold over the first `i + 1` elements**: the first `i`'s, then element `i`. -/
theorem foldlM_take_succ {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : β → α → m β) (b : β) (L : List α) {i : Nat} (hi : i < L.length) :
    (L.take (i + 1)).foldlM f b = (L.take i).foldlM f b >>= fun acc ↦ f acc L[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.foldlM_append]
  simp

/-- The whole fold from a prefix's. -/
theorem foldlM_take_drop {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : β → α → m β) (b : β) (L : List α) (i : Nat) :
    L.foldlM f b = (L.take i).foldlM f b >>= fun acc ↦ (L.drop i).foldlM f acc := by
  conv_lhs => rw [← List.take_append_drop i L]
  rw [List.foldlM_append]

/-- A prefix of a slice. -/
theorem ewsOf_take (d : Mem 64) (a : BitVec 64) (n h : Nat) :
    ewsOf d a (min h n) = (ewsOf d a n).take h := by
  unfold ewsOf
  rw [← List.map_take, List.take_range]

end

end NativeRustcVmX64.Tables.TableTerms
