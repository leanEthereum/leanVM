/-
  LeanVM.Facts.SubMultiset

  The statement's sub-multiset is Batteries' `List.Subperm`.
-/

module

public import Security.LeanVmGuestSoundness
public import Batteries.Data.List.Basic

@[expose] public section

namespace LeanVM.Node

/-- `IsSubMultiset` is `List.Subperm`. -/
theorem isSubMultiset_iff_subperm {α : Type} {l l' : List α} : IsSubMultiset l l' ↔ l.Subperm l' :=
  Iff.rfl

end LeanVM.Node
