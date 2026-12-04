/-
  Guest.Functions.Tables.VerifyTablesComplete.AComplete

  `verify_tables`' buffers placed: the caller's buffers and its own from an offset.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ARelIn
public import Guest.Functions.Tables.VerifyTablesComplete.Lift

/-!
# `verify_tables`, placed

`VtBases.at B o`: the caller's buffers of `B`, the own buffers from `o`. `forall₂_length_le`: words
fit buffers of their lengths.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

/-- The caller's buffers of `B`, the own buffers from `o`. -/
def VtBases.at (B : VtBases) (o : ℕ) : VtBases := { B with own := o }

theorem forall₂_length_le : ∀ l : List (List E),
    List.Forall₂ (fun c s => c.length ≤ s) l (l.map List.length)
  | [] => .nil
  | _ :: l => .cons le_rfl (forall₂_length_le l)

end
end LeanVM.Guest.Functions.Tables
