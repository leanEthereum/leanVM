/-
  LeanVM.Guest.Emit.Cuts

  A list cut into consecutive windows of given lengths, and its flattening.
-/

module

public import Init

/-!
# Windows of a list

`windows l ns a` cuts `l` from position `a` into windows of the lengths `ns`, the rest the last
window. A function checked by windows (`Emit/Win.lean`) names its body's and its code's windows so,
each by `take` and `drop`, and `windows_flatten` gives them back whole.
-/

namespace LeanVM.Guest.Emit

@[expose] public section

/-- `l` from position `a` in windows of the lengths `ns`, the rest the last. -/
def windows {α : Type} (l : List α) : List Nat → Nat → List (List α)
  | [], a => [l.drop a]
  | n :: ns, a => (l.drop a).take n :: windows l ns (a + n)

theorem windows_flatten_from {α : Type} (l : List α) (ns : List Nat) (a : Nat) :
    (windows l ns a).flatten = l.drop a := by
  induction ns generalizing a with
  | nil => simp [windows]
  | cons n ns ih =>
    rw [windows, List.flatten_cons, ih, ← List.drop_drop, List.take_append_drop]

/-- **The windows give the list back.** -/
theorem windows_flatten {α : Type} (l : List α) (ns : List Nat) : (windows l ns 0).flatten = l := by
  simp [windows_flatten_from]

end
end LeanVM.Guest.Emit
