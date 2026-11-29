/-
  Aggregation.Guest.CoreMode.LenFlat

  The length of a function's code, its chunks' lengths summed by the recursor: what the kernel evaluates for
  `code.chunks.flatten.length`.
-/

module

/-!
# The code's length, for the kernel

A certificate's code is its chunks flattened (`code.chunks.flatten`), and several checks compare its length with a
number. `List.flatten` and `List.length` are structural, so the kernel builds the flattened list by `append` and
counts it through `brecOn`, several times slower than summing the chunks' lengths by `List.rec` (`lenFlat`,
`lenFlat_eq`). `eq_lenFlat` and `le_lenFlat` state such a check on the flattened list from the sum.
-/

namespace LeanVM.Guest.CoreMode

variable {α : Type}

@[expose] public section

/-- `List.length`, by the recursor. -/
noncomputable def lenR (l : List α) : Nat :=
  List.rec (motive := fun _ ↦ Nat) 0 (fun _ _ n ↦ n.succ) l

/-- **The length of `L.flatten`**: its lists' lengths summed, by the recursor. -/
noncomputable def lenFlat (L : List (List α)) : Nat :=
  List.rec (motive := fun _ ↦ Nat) 0 (fun l _ n ↦ Nat.add (lenR l) n) L

theorem lenR_eq : ∀ l : List α, lenR l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (lenR_eq l)

theorem lenFlat_eq : ∀ L : List (List α), lenFlat L = L.flatten.length
  | [] => rfl
  | l :: L => by
    change lenR l + lenFlat L = _
    rw [lenR_eq, lenFlat_eq L, List.flatten_cons, List.length_append]

theorem eq_lenFlat {n : Nat} {L : List (List α)} (h : n = lenFlat L) : n = L.flatten.length :=
  h.trans (lenFlat_eq L)

theorem le_lenFlat {n : Nat} {L : List (List α)} (h : lenFlat L ≤ n) : L.flatten.length ≤ n :=
  lenFlat_eq L ▸ h

end

end LeanVM.Guest.CoreMode
