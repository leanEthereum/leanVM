/-
  LeanVM.Guest.CoreMode.SliceK

  A slice of a list's parts between two cuts (`Bridge.slice`, `Bridge.sliceOk`) by the recursors, for the kernel: what
  a long function's windows over its code chunks and advice parts read.
-/

module

public import LeanVM.Guest.Bridge.ProgAlSlice
import LeanVM.Guest.Bridge.AlignRun

/-!
# Slices by the recursors

The kernel walks `slice`'s `List.drop`, `take`, `flatten` and `++`, and `sliceOk`'s lengths, by their compiled
recursion; a window reads them by the recursors instead (`sliceK_eq`, `sliceOkK_eq`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Core LeanVM.Guest.Bridge
open LeanVM.Guest.Exec (natSeq natSeq_eq)

@[expose] public section

/-- `l.drop n`, by the recursors. -/
noncomputable def dropK {α : Type} (l : List α) (n : ℕ) : List α :=
  List.rec (motive := fun _ ↦ ℕ → List α) (fun _ ↦ [])
    (fun a as r n ↦ Nat.rec (motive := fun _ ↦ List α) (a :: as) (fun m _ ↦ r m) n) l n

/-- `l.take n`, by the recursors. -/
noncomputable def takeK {α : Type} (l : List α) (n : ℕ) : List α :=
  List.rec (motive := fun _ ↦ ℕ → List α) (fun _ ↦ [])
    (fun a _ r n ↦ Nat.rec (motive := fun _ ↦ List α) [] (fun m _ ↦ a :: r m) n) l n

/-- `l.length + n`, by the recursor, the count evaluated at each element. -/
noncomputable def lenK {α : Type} (l : List α) (n : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n) (fun _ _ r n ↦ natSeq (Nat.succ n) r) l n

/-- What a slice cuts from: the parts it spans whole, then the last one's prefix. -/
noncomputable def sliceBody {α : Type} (L : List (List α)) (a b : PCut) : List α :=
  Core.appR (Core.flatR (takeK (dropK L a.1) (Nat.sub b.1 a.1))) (takeK (getR L b.1 []) b.2)

/-- `slice`, by the recursors. -/
noncomputable def sliceK {α : Type} (L : List (List α)) (a b : PCut) : List α := dropK (sliceBody L a b) a.2

/-- `sliceOk`, by the recursors. -/
noncomputable def sliceOkK {α : Type} (L : List (List α)) (a b : PCut) : Bool :=
  Nat.ble a.1 b.1 && Nat.ble a.2 (lenK (sliceBody L a b) 0) && Nat.ble b.2 (lenK (getR L b.1 []) 0)

end

public section

theorem dropK_eq {α : Type} : ∀ (l : List α) (n : ℕ), dropK l n = l.drop n
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => dropK_eq l n

theorem takeK_eq {α : Type} : ∀ (l : List α) (n : ℕ), takeK l n = l.take n
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => congrArg (a :: ·) (takeK_eq l n)

theorem lenK_eq {α : Type} : ∀ (l : List α) (n : ℕ), lenK l n = l.length + n
  | [], _ => by simp [lenK]
  | _ :: l, n => by
    show natSeq (Nat.succ n) (lenK l) = _
    rw [natSeq_eq, lenK_eq l]; simp; omega

theorem sliceBody_eq {α : Type} (L : List (List α)) (a b : PCut) :
    sliceBody L a b = ((L.drop a.1).take (b.1 - a.1)).flatten ++ (L.getD b.1 []).take b.2 := by
  simp only [sliceBody, Core.appR_eq, Core.flatR_eq, takeK_eq, dropK_eq, getR_eq]; rfl

theorem sliceK_eq {α : Type} (L : List (List α)) (a b : PCut) : sliceK L a b = slice L a b := by
  rw [sliceK, dropK_eq, sliceBody_eq, slice]

theorem sliceOkK_eq {α : Type} (L : List (List α)) (a b : PCut) : sliceOkK L a b = sliceOk L a b := by
  rw [sliceOkK, sliceOk, lenK_eq, lenK_eq, lenTR_eq, lenTR_eq, sliceBody_eq, getR_eq]

end

end LeanVM.Guest.CoreMode
