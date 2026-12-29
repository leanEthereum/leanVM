module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Model
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.FormAdd

/-!
# `Flushes::memory_if_any`: the counter

The counter after `i` flags (`cnt`): `Form::default() + col(count, 0)`, then for each flag `prod(flag, count, 1)` and
`prod(flag, count, 0)` added. After all the flags it is the model's `FormRs.sum` (`sum_eq`); it is sorted, not empty and
has at most `2 i + 1` terms.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open LeanVM.Parameters ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Placed (add_ne_nil add_ne_nil_left)

set_option Elab.async false

@[expose] public section

/-- The counter after a flag. -/
def addFlag (count : Nat) (a : FormRs) (flag : Nat) : FormRs := (a.add (prod flag count 1)).add (prod flag count 0)

/-- **The counter after the first `i` flags.** -/
def cnt (count : Nat) (fl : List Nat) (i : Nat) : FormRs :=
  (fl.take i).foldl (addFlag count) (({} : FormRs).add (col count 0))

theorem cnt_zero (count : Nat) (fl : List Nat) : cnt count fl 0 = ({} : FormRs).add (col count 0) := rfl

theorem cnt_succ (count : Nat) {fl : List Nat} {i : Nat} (hi : i < fl.length) :
    cnt count fl (i + 1) = addFlag count (cnt count fl i) fl[i] := by
  unfold cnt
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

/-- **The counter after all the flags** is the model's. -/
theorem sum_eq (count : Nat) (fl : List Nat) :
    FormRs.sum (col count 0 :: fl.flatMap fun flag => [prod flag count 1, prod flag count 0]) =
      cnt count fl fl.length := by
  unfold cnt FormRs.sum
  rw [List.take_length, List.foldl_cons]
  generalize ({} : FormRs).add (col count 0) = a
  induction fl generalizing a with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    exact ih _

theorem cnt_sorted (count : Nat) (fl : List Nat) : ∀ i, (cnt count fl i).Sorted := fun i => by
  unfold cnt
  generalize fl.take i = l
  have h0 : (({} : FormRs).add (col count 0)).Sorted := FormRs.add_sorted FormRs.empty_sorted _
  generalize ({} : FormRs).add (col count 0) = a at h0
  induction l generalizing a with
  | nil => exact h0
  | cons f fs ih => exact ih _ (FormRs.add_sorted (FormRs.add_sorted h0 _) _)

theorem cnt_ne (count : Nat) (fl : List Nat) : ∀ i, (cnt count fl i).terms ≠ [] := fun i => by
  unfold cnt
  generalize fl.take i = l
  have h0 : (({} : FormRs).add (col count 0)).terms ≠ [] := add_ne_nil _ (by simp [col, FormRs.term])
  generalize ({} : FormRs).add (col count 0) = a at h0
  induction l generalizing a with
  | nil => exact h0
  | cons f fs ih => exact ih _ (add_ne_nil_left (add_ne_nil_left h0 _) _)

theorem cnt_len (count : Nat) (fl : List Nat) : (cnt count fl fl.length).terms.length ≤ 2 * fl.length + 1 := by
  unfold cnt
  rw [List.take_length]
  have h0 : (({} : FormRs).add (col count 0)).terms.length ≤ 1 :=
    (Tables.FormRs.add_length_le _ _).trans (by simp [col, FormRs.term])
  generalize ({} : FormRs).add (col count 0) = a at h0
  suffices h : ∀ (l : List Nat) (a : FormRs), (l.foldl (addFlag count) a).terms.length ≤
      a.terms.length + 2 * l.length by
    have := h fl a
    omega
  intro l
  induction l with
  | nil => exact fun a => by simp
  | cons f fs ih =>
    intro a
    rw [List.foldl_cons, List.length_cons]
    have h1 := ih (addFlag count a f)
    have h2 : (addFlag count a f).terms.length ≤ _ :=
      Tables.FormRs.add_length_le (a.add (prod f count 1)) (prod f count 0)
    have h3 := Tables.FormRs.add_length_le a (prod f count 1)
    have h4 : (prod f count 1).terms.length = 1 ∧ (prod f count 0).terms.length = 1 := ⟨rfl, rfl⟩
    omega

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
