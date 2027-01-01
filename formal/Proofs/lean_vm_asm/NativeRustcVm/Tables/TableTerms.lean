module

public import NativeVm.Math.Tables.Rows
public import NativeRustcVm.Tables.Rep
public import NativeRustcVm.Rodata
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVm.MemLemmas
public import NativeRustcVm.Sumcheck.RoundPoly

/-!
# `table_terms`: the model's side

`TABLES` as words (`tablesWords`, four per table: opcode, width, padding span), each table's
width the model's (`tw_width`); the widths at most `191`. The model's rows (`rowsL`) and its fold
over the first `i` (`preRun`): over `i + 1` from `i` (`preRun_succ`), one table (`step_run`), the
whole run as the fold over the six rows (`run_full`). The elements a slice's prefix reads
(`ewsOf_take`).
-/

namespace NativeRustcVm.Tables.TableTerms

open NativeVm.Model NativeRustcVm

@[expose] public section

/-- A `TABLES` entry's four words. -/
def tableWords (t : Data.Table) : List UInt64 :=
  [t.opcode.toUInt64, t.width.toUInt64, t.padding.start.toUInt64, t.padding.len.toUInt64]

/-- `TABLES` as words. -/
def tablesWords : List UInt64 := Data.tables.flatMap tableWords

/-- Table `i`. -/
abbrev tb (i : Nat) : TableW := tablesW.getD i default

/-- The rows. -/
def rowsL (heights : Array Nat) (forms : Array (Array FormW)) (weights : Array EW) :
    List (TableW × Nat × Array FormW × EW) :=
  (tableRows heights forms weights).toList

/-- The accumulator. -/
abbrev Acc : Type := EW × Array (Array EW × Array EW)

/-- The fold over the first `i` rows. -/
def preRun (heights : Array Nat) (forms : Array (Array FormW)) (weights fp point : Array EW)
    (i : Nat) (s : TState) : Option (Acc × TState) :=
  (((rowsL heights forms weights).take i).foldlM (tableTermsStep fp point) (0, #[])).run s

end

public section

theorem tables_bytes : Data.Item.bytes .tables = tablesWords.flatMap wordBytes := by
  simp only [Data.Item.bytes, tablesWords, List.flatMap_assoc]
  congr 1

theorem tablesWords_length : tablesWords.length = 24 := by decide

theorem tw_width {i : Nat} (hi : i < 6) :
    (tablesWords.getD (4 * i + 1) 0).toNat = (tb i).width := by
  rw [NativeVm.Math.Tables.tablesW_width hi]
  interval_cases i <;> decide +kernel

theorem width_le {i : Nat} (hi : i < 6) : (tb i).width ≤ lit% widthCap := by
  rw [NativeVm.Math.Tables.tablesW_width hi]
  interval_cases i <;> decide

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

/-! ## The model's fold, table by table -/

section
variable {heights : Array Nat} {forms : Array (Array FormW)} {weights fp point : Array EW}

theorem rowsL_length (hh : heights.size = 6) (hf : forms.size = 6) (hw : weights.size = 6) :
    (rowsL heights forms weights).length = 6 :=
  NativeVm.Math.Tables.rows_length hh hf hw

theorem rowsL_get (hh : heights.size = 6) (hf : forms.size = 6) (hw : weights.size = 6) {i : Nat}
    (hi : i < (rowsL heights forms weights).length) :
    (rowsL heights forms weights)[i] =
      (tb i, heights.getD i 0, forms.getD i #[], weights.getD i 0) :=
  NativeVm.Math.Tables.rows_get hh hf hw hi

/-- **The fold over the first `i + 1` rows.** -/
theorem preRun_succ (hh : heights.size = 6) (hf : forms.size = 6) (hw : weights.size = 6)
    {i : Nat} (hi : i < 6) (s : TState) :
    preRun heights forms weights fp point (i + 1) s =
      (preRun heights forms weights fp point i s).bind fun p ↦
        (tableTermsStep fp point p.1
          (tb i, heights.getD i 0, forms.getD i #[], weights.getD i 0)).run p.2 := by
  have hl : i < (rowsL heights forms weights).length := by rw [rowsL_length hh hf hw]; exact hi
  unfold preRun
  rw [foldlM_take_succ _ _ _ hl, StateT.run_bind, rowsL_get hh hf hw hl]
  rfl

/-- **One table**: its evaluations read, then the sum and the entry. -/
theorem step_run (f : EW) (o : Array (Array EW × Array EW)) (t : TableW) (h : Nat)
    (fs : Array FormW) (w : EW) (si : TState) :
    (tableTermsStep fp point (f, o) (t, h, fs, w)).run si =
      ((readScalars t.width).run si).map fun p ↦
        ((f + w * dot fp (fs.map (·.evaluate p.1)), o.push (point.extract 0 h, p.1)), p.2) := by
  rw [NativeVm.Math.Tables.tableTermsStep_eq, StateT.run_bind]
  cases (readScalars t.width).run si <;> rfl

/-- **The whole run**: the fold over the six rows. -/
theorem run_full (hh : heights.size = 6) (hf : forms.size = 6) (hw : weights.size = 6)
    (s : TState) :
    (tableTerms fp point (tableRows heights forms weights)).run s =
      preRun heights forms weights fp point 6 s := by
  rw [NativeVm.Math.Tables.tableTerms_eq, preRun,
    List.take_of_length_le (by rw [rowsL_length hh hf hw])]
  rfl

/-- A failed prefix: the whole fold fails. -/
theorem preRun_none (hh : heights.size = 6) (hf : forms.size = 6) (hw : weights.size = 6)
    {i : Nat} {s : TState} (h : preRun heights forms weights fp point i s = none) :
    preRun heights forms weights fp point 6 s = none := by
  unfold preRun at h ⊢
  rw [List.take_of_length_le (by rw [rowsL_length hh hf hw]), foldlM_take_drop _ _ _ i,
    StateT.run_bind, h]
  rfl

end

/-- A prefix of a slice. -/
theorem ewsOf_take (d : Mem 64) (a : BitVec 64) (n h : Nat) :
    ewsOf d a (min h n) = (ewsOf d a n).take h := by
  unfold ewsOf
  rw [← List.map_take, List.take_range]

end

end NativeRustcVm.Tables.TableTerms
