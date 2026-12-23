module

public import NativeVm.Model.Tables
public meta import NativeVm.Model.Layout

/-!
# `tableColumnClaims` table by table

Table `i`'s claims (`claimsOf`: its values on its global columns, at its point); the claims of the
tables before `i` and the first `j` columns of table `i` (`pre`), omitting virtual columns.
`pre_succ` and `pre_next` give the two loop steps; `pre_six` gives all committed claims.
-/

namespace NativeRustcVm.Tables

open NativeVm.Model

@[expose] public section

/-- A table's claims: its values on the columns from `b`, at its point. -/
def cf (b : Nat) (e : Array EW × Array EW) : List ColumnClaimW :=
  (e.2.zipIdx.map fun (v, col) ↦ (⟨b + col, e.1, v⟩ : ColumnClaimW)).toList

/-- Table `i`'s claims. -/
def claimsOf (ev : Array (Array EW × Array EW)) (i : Nat) : List ColumnClaimW :=
  cf (globalColumnBasesW.getD i 0) (ev.getD i (#[], #[]))

/-- The committed claims before column `j` of table `i`. -/
def pre (ev : Array (Array EW × Array EW)) (i j : Nat) : List ColumnClaimW :=
  ((List.range i).flatMap (claimsOf ev) ++ (claimsOf ev i).take j).filter
    fun c ↦ !isVirtualColumn c.column

end

public section

variable {ev : Array (Array EW × Array EW)}

theorem bases_eq : globalColumnBasesW = #[6, 21, 36, 44, 59, 73] := by native_decide

private theorem rawTableColumnClaims_eq (h : ev.size = 6) :
    (rawTableColumnClaims ev).toList = (List.range 6).flatMap (claimsOf ev) := by
  rcases ev with ⟨l⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [a, b, c, d, e, f], _ =>
    simp [rawTableColumnClaims, claimsOf, cf, bases_eq, List.range_succ]

theorem length_claimsOf (i : Nat) : (claimsOf ev i).length = (ev.getD i (#[], #[])).2.size := by
  simp [claimsOf, cf]

theorem getElem_claimsOf (i j : Nat) (hj : j < (claimsOf ev i).length) :
    (claimsOf ev i)[j] = ⟨globalColumnBasesW.getD i 0 + j, (ev.getD i (#[], #[])).1,
      (ev.getD i (#[], #[])).2[j]'(by rw [length_claimsOf] at hj; exact hj)⟩ := by
  simp [claimsOf, cf]

theorem pre_zero : pre ev 0 0 = [] := rfl

theorem pre_succ (i j : Nat) (hj : j < (claimsOf ev i).length) :
    pre ev i (j + 1) = if isVirtualColumn (globalColumnBasesW.getD i 0 + j)
      then pre ev i j else pre ev i j ++ [(claimsOf ev i)[j]] := by
  unfold pre
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.append_assoc, List.filter_append, List.filter_cons, List.filter_nil]
  rw [show (claimsOf ev i)[j].column = globalColumnBasesW.getD i 0 + j by rw [getElem_claimsOf]]
  cases isVirtualColumn (globalColumnBasesW.getD i 0 + j) <;> simp

theorem pre_next (i : Nat) : pre ev i (claimsOf ev i).length = pre ev (i + 1) 0 := by
  simp [pre, List.range_succ]

theorem pre_six (h : ev.size = 6) : pre ev 6 0 = (tableColumnClaims ev).toList := by
  simp [pre, tableColumnClaims, rawTableColumnClaims_eq h]

private theorem length_pre_le_end {i j : Nat} :
    (pre ev i j).length ≤ (pre ev (i + 1) 0).length := by
  rw [← pre_next, pre, pre, List.take_length, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  apply Nat.add_le_add_left
  calc
    _ ≤ (((claimsOf ev i).take j ++ (claimsOf ev i).drop j).filter
        fun c ↦ !isVirtualColumn c.column).length := by
      rw [List.filter_append, List.length_append]
      exact Nat.le_add_right _ _
    _ = _ := by rw [List.take_append_drop]

theorem length_pre_mono {i i' : Nat} (h : i ≤ i') : (pre ev i 0).length ≤ (pre ev i' 0).length := by
  induction i', h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ n _ ih =>
    exact le_trans ih length_pre_le_end

theorem length_pre_lt {i j : Nat} (hi : i < 6) (hj : j < (claimsOf ev i).length)
    (h : ev.size = 6) (hn : isVirtualColumn (globalColumnBasesW.getD i 0 + j) = false) :
    (pre ev i j).length < (tableColumnClaims ev).size := by
  have h1 : (pre ev i j).length < (pre ev i (j + 1)).length := by
    rw [pre_succ i j hj, hn]
    simp
  have h2 := length_pre_le_end (ev := ev) (i := i) (j := j + 1)
  have h3 := length_pre_mono (ev := ev) (show i + 1 ≤ 6 by omega)
  rw [pre_six h] at h3
  simp only [Array.length_toList] at h3
  omega

end

end NativeRustcVm.Tables
