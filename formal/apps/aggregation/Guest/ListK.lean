/-
  Guest.ListK

  `List.all`, `List.any`, `List.filter`, `List.find?`, `List.foldl`, `List.range` and `++` on the
  recursor, each equal to its original: the replacements `kernel_copy` makes in its copies (with
  `BytecodeLevel.mapR` for `List.map`).
-/

module

public import Init.Data.List.Basic

/-!
# List functions on the recursor

The kernel evaluates a structural recursion such as `List.all` through its `brecOn` encoding and its matcher, several
steps per element; these forms take one iota step per element. Each is stated equal to its original as functions
(`allK_eq`, …), the form `kernel_copy`'s `replace` takes.
-/

namespace LeanVM.Guest.ListK

universe u v

@[expose] public section

/-- `List.all` on the recursor. -/
noncomputable def allK {α : Type u} (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun a _ r ↦ p a && r) l

/-- `List.any` on the recursor. -/
noncomputable def anyK {α : Type u} (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun a _ r ↦ p a || r) l

/-- `List.filter` on the recursor. -/
noncomputable def filterK {α : Type u} (p : α → Bool) (l : List α) : List α :=
  List.rec (motive := fun _ ↦ List α) [] (fun a _ r ↦ Bool.rec r (a :: r) (p a)) l

/-- `List.find?` on the recursor. -/
noncomputable def findK {α : Type u} (p : α → Bool) (l : List α) : Option α :=
  List.rec (motive := fun _ ↦ Option α) none (fun a _ r ↦ Bool.rec r (some a) (p a)) l

/-- `List.foldl` on the recursor. -/
noncomputable def foldlK {α : Type u} {β : Type v} (f : α → β → α) (init : α) (l : List β) : α :=
  List.rec (motive := fun _ ↦ α → α) (fun a ↦ a) (fun b _ r a ↦ r (f a b)) l init

/-- `++` on lists by the recursor: `xs ++ ys` reads its instance, which `kernel_copy` replaces by
this. -/
@[instance_reducible] noncomputable def appendK {α : Type u} : Append (List α) :=
  ⟨fun xs ys ↦ List.rec (motive := fun _ ↦ List α) ys (fun a _ r ↦ a :: r) xs⟩

/-- `List.range` on the recursor. -/
noncomputable def rangeK (n : Nat) : List Nat :=
  Nat.rec (motive := fun _ ↦ List Nat → List Nat) (fun acc ↦ acc) (fun k r acc ↦ r (k :: acc))
    n []

theorem allK_eq : @allK = @List.all := by
  funext α l p
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (p a && ·) ih

theorem anyK_eq : @anyK = @List.any := by
  funext α l p
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (p a || ·) ih

theorem appendK_eq : @appendK = @List.instAppend := by
  funext α
  show (⟨_⟩ : Append (List α)) = ⟨List.append⟩
  congr 1
  funext xs ys
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) ih

theorem rangeK_eq : @rangeK = @List.range := by
  funext n
  have h : ∀ n acc, Nat.rec (motive := fun _ ↦ List Nat → List Nat) (fun acc ↦ acc)
      (fun k r acc ↦ r (k :: acc)) n acc = List.range.loop n acc := by
    intro n
    induction n with
    | zero => intro acc; rfl
    | succ k ih => intro acc; exact ih (k :: acc)
  exact h n []

theorem filterK_eq : @filterK = @List.filter := by
  funext α p l
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Bool.rec (filterK p l) (a :: filterK p l) (p a) = List.filter p (a :: l)
    rw [ih, List.filter_cons]
    cases p a <;> rfl

theorem findK_eq : @findK = @List.find? := by
  funext α p l
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Bool.rec (findK p l) (some a) (p a) = List.find? p (a :: l)
    rw [ih, List.find?_cons]
    cases p a <;> rfl

theorem foldlK_eq : @foldlK = @List.foldl := by
  funext α β f init l
  induction l generalizing init with
  | nil => rfl
  | cons b l ih => exact ih (f init b)

end

end LeanVM.Guest.ListK
