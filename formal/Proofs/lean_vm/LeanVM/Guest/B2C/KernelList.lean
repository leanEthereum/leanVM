/-
  LeanVM.Guest.B2C.KernelList

  List functions written with the recursor, for the checkers the kernel evaluates.
-/

module

public import LeanVM.Guest.ListK
import Mathlib.Init

/-!
# Lists, by the recursor

The kernel reduces a function defined by structural recursion through its `brecOn` encoding and
its `match`, slower per element than the same function written with `List.rec`:
`List.map`, `List.drop` and `==` cost the checkers that the kernel evaluates
(`decide +kernel`) more than the work they do. `mapR`, `dropR` and `natsBeqOn` are those
functions by the recursor, equal to them (`mapR_eq`, …); `ListK` has `List.all`, `List.any` and
`List.foldl`'s.
`dropR l k` is the tail of `dropR l (k - 1)`, so suffixes of one list read in increasing order cost
the kernel a step each beyond the first, whose terms it caches within a declaration. A checker uses
them in its hot steps, and an equation lemma states the step in the structural form its proofs
read.
-/

namespace LeanVM.Guest.B2C

@[expose] public section

universe u v

variable {α : Type u} {β : Type v}

/-- `List.map`, by the recursor. -/
noncomputable def mapR (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ ↦ List β) [] (fun a _ r ↦ f a :: r) l

/-- `l = m.map f` on lists of numbers, by the recursors and `Nat.beq`: a mismatch ends the walk
(`natsBeqOn_eq`). -/
noncomputable def natsBeqOn (f : α → Nat) (l : List Nat) (m : List α) : Bool :=
  List.rec (motive := fun _ ↦ List α → Bool)
    (fun m ↦ List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) m)
    (fun x _ r m ↦ List.rec (motive := fun _ ↦ Bool) false
      (fun v m _ ↦ Bool.rec (motive := fun _ ↦ Bool) false (r m) (Nat.beq x (f v))) m) l m

/-- `l = m` on lists of numbers (`natsBeq_eq`). -/
noncomputable abbrev natsBeq (l m : List Nat) : Bool := natsBeqOn (fun n ↦ n) l m

/-- `List.drop`, by the recursor on the count. -/
noncomputable def dropR (l : List α) (k : Nat) : List α :=
  Nat.rec (motive := fun _ ↦ List α) l (fun _ r ↦ r.tail) k

theorem mapR_eq (f : α → β) : ∀ l : List α, mapR f l = l.map f
  | [] => rfl
  | a :: l => congrArg (f a :: ·) (mapR_eq f l)

/-- Compiled code maps by `List.map`. -/
@[csimp] theorem mapR_eq_map : @mapR.{u, v} = @List.map.{u, v} := by
  funext α β f l; exact mapR_eq f l

theorem natsBeqOn_eq (f : α → Nat) : ∀ (l : List Nat) (m : List α), natsBeqOn f l m = (l == m.map f)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: l, v :: m => by
    show Bool.rec (motive := fun _ ↦ Bool) false (natsBeqOn f l m) (Nat.beq x (f v)) = _
    rw [natsBeqOn_eq f l m, List.map_cons, List.cons_beq_cons]
    cases h : Nat.beq x (f v)
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

theorem natsBeq_eq (l m : List Nat) : natsBeq l m = (l == m) := by
  rw [natsBeq, natsBeqOn_eq, List.map_id']

theorem natsBeq_iff {l m : List Nat} : natsBeq l m = true ↔ l = m := by
  rw [natsBeq_eq, beq_iff_eq]

theorem dropR_eq (l : List α) : ∀ k : Nat, dropR l k = l.drop k
  | 0 => rfl
  | k + 1 => by show (dropR l k).tail = _; rw [dropR_eq l k, List.tail_drop]

theorem getD_dropR (l : List α) (a c : Nat) (d : α) : (dropR l a).getD c d = l.getD (a + c) d := by
  rw [dropR_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

end
end LeanVM.Guest.B2C

namespace LeanVM.Guest.Bridge

@[expose] public section

universe u

/-- `l.drop n`, by the recursor on the count (`dropC_eq`): `dropC l (n + 1)` is the tail of `dropC l n`, a term the
kernel's cache shares between the counts a check reads (a window's pending arms of one `match`). -/
noncomputable def dropC {α : Type u} (l : List α) (n : Nat) : List α :=
  Nat.rec (motive := fun _ ↦ List α) l (fun _ r ↦ List.rec (motive := fun _ ↦ List α) [] (fun _ t _ ↦ t) r) n

/-- `l.getD n d`, by the recursors (`getR_eq`), through `dropC`. -/
noncomputable def getR {α : Type u} (l : List α) (n : Nat) (d : α) : α :=
  List.rec (motive := fun _ ↦ α) d (fun a _ _ ↦ a) (dropC l n)

theorem dropC_eq {α : Type u} (l : List α) : ∀ n, dropC l n = l.drop n
  | 0 => rfl
  | n + 1 => by
    show List.rec (motive := fun _ ↦ List α) [] (fun _ t _ ↦ t) (dropC l n) = _
    rw [dropC_eq l n, ← List.tail_drop]
    cases l.drop n <;> rfl

theorem getR_eq {α : Type u} (l : List α) (n : Nat) (d : α) : getR l n d = l.getD n d := by
  show List.rec (motive := fun _ ↦ α) d (fun a _ _ ↦ a) (dropC l n) = _
  rw [dropC_eq, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop n <;> rfl

/-- Compiled code reads by `List.getD`. -/
@[csimp] theorem getR_eq_getD : @getR.{u} = @List.getD.{u} := by
  funext α l n d; exact getR_eq l n d

end

end LeanVM.Guest.Bridge
