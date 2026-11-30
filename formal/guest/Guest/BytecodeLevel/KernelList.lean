/-
  Guest.BytecodeLevel.KernelList

  List functions written with the recursor, for the checkers the kernel evaluates.
-/

module

public import Mathlib.Init

/-!
# Lists, by the recursor

The kernel reduces a function defined by structural recursion through its `brecOn` encoding and
its `match`, slower per element than the same function written with `List.rec`:
`List.all`, `List.any`, `List.map`, `List.foldl`, `List.zipIdx`, `List.drop` and `List.dropWhile`
cost the checkers that the kernel evaluates (`decide +kernel`) more than the work they do. `allR`,
`anyR`, `mapR`, `foldlR`, `zipIdxR`, `dropR` and `dropWhileR` are those functions by the recursor,
equal to them (`allR_eq`, …).
`dropR l k` is the tail of `dropR l (k - 1)`, so suffixes of one list read in increasing order cost
the kernel a step each beyond the first, whose terms it caches within a declaration. A checker uses
them in its hot steps, and an equation lemma states the step in the structural form its proofs
read.
-/

namespace LeanVM.Guest.BytecodeLevel

@[expose] public section

variable {α β : Type}

/-- `List.all`, by the recursor. -/
noncomputable def allR (p : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun a _ r ↦ p a && r) l

/-- `List.any`, by the recursor. -/
noncomputable def anyR (p : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun a _ r ↦ p a || r) l

/-- `List.map`, by the recursor. -/
noncomputable def mapR (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ ↦ List β) [] (fun a _ r ↦ f a :: r) l

/-- `List.foldl`, by the recursor. -/
noncomputable def foldlR (f : β → α → β) (b : β) (l : List α) : β :=
  List.rec (motive := fun _ ↦ β → β) (fun b ↦ b) (fun a _ r b ↦ r (f b a)) l b

/-- `List.zipIdx`, by the recursor. -/
noncomputable def zipIdxR (l : List α) (n : Nat) : List (α × Nat) :=
  List.rec (motive := fun _ ↦ Nat → List (α × Nat)) (fun _ ↦ []) (fun a _ r n ↦ (a, n) :: r (n + 1)) l n

/-- `List.drop`, by the recursor on the count. -/
noncomputable def dropR (l : List α) (k : Nat) : List α :=
  Nat.rec (motive := fun _ ↦ List α) l (fun _ r ↦ r.tail) k

/-- `List.dropWhile`, by the recursor. -/
noncomputable def dropWhileR (p : α → Bool) (l : List α) : List α :=
  List.rec (motive := fun _ ↦ List α) [] (fun a as r ↦ cond (p a) r (a :: as)) l

theorem allR_eq (p : α → Bool) : ∀ l : List α, allR p l = l.all p
  | [] => rfl
  | a :: l => by show (p a && allR p l) = _; rw [allR_eq p l]; rfl

theorem anyR_eq (p : α → Bool) : ∀ l : List α, anyR p l = l.any p
  | [] => rfl
  | a :: l => by show (p a || anyR p l) = _; rw [anyR_eq p l]; rfl

theorem mapR_eq (f : α → β) : ∀ l : List α, mapR f l = l.map f
  | [] => rfl
  | a :: l => by show f a :: mapR f l = _; rw [mapR_eq f l]; rfl

theorem foldlR_eq (f : β → α → β) : ∀ (b : β) (l : List α), foldlR f b l = l.foldl f b
  | _, [] => rfl
  | b, a :: l => foldlR_eq f (f b a) l

theorem zipIdxR_eq : ∀ (l : List α) (n : Nat), zipIdxR l n = l.zipIdx n
  | [], _ => rfl
  | a :: l, n => by show (a, n) :: zipIdxR l (n + 1) = _; rw [zipIdxR_eq l (n + 1)]; rfl

theorem dropR_eq (l : List α) : ∀ k : Nat, dropR l k = l.drop k
  | 0 => rfl
  | k + 1 => by show (dropR l k).tail = _; rw [dropR_eq l k, List.tail_drop]

theorem mem_of_mem_dropR {l : List α} {k : Nat} {a : α} (h : a ∈ dropR l k) : a ∈ l :=
  List.mem_of_mem_drop (dropR_eq l k ▸ h)

theorem getD_dropR (l : List α) (a c : Nat) (d : α) : (dropR l a).getD c d = l.getD (a + c) d := by
  rw [dropR_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

theorem dropWhileR_eq (p : α → Bool) : ∀ l : List α, dropWhileR p l = l.dropWhile p
  | [] => rfl
  | a :: l => by
    show cond (p a) (dropWhileR p l) (a :: l) = _
    rw [dropWhileR_eq p l, List.dropWhile_cons]
    cases p a <;> rfl

end
end LeanVM.Guest.BytecodeLevel
