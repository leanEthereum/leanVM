/-
  LeanVM.Guest.B1.Digest.PlacedLib

  What the placed completeness of the claim lists' digests shares: the walk through a branch
  between straight runs, `list_split` placed, pure singletons.
-/

module

public import LeanVM.Guest.Memory.LiftPure
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Digest.Interface

/-!
# Placed completeness of the claim lists, the shared part

* `list_split_leafOk`, `list_split_pure`: `list_split` is a leaf without loads, pure on its own.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- An atom other than a load. -/
def noLoad : Atom → Bool
  | .load .. => false
  | _ => true

theorem loads_none {σ : Val} {es : List Ev} (h : ∀ e ∈ es, Lift.EvLeafOk noLoad e) :
    loadAddrs σ es = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun e he => ?_
  have hok := h e he
  cases e with
  | atom a =>
    cases a with
    | load => simp [Lift.EvLeafOk, noLoad] at hok
    | _ => rfl
  | _ => rfl

theorem list_split_leafOk : Lift.Stmt.leafOkList noLoad (fn% «list_split»).body = true :=
  by decide +kernel

theorem list_split_pure : coreProgram.PureIn [fn_idx% «list_split»] :=
  Lift.pureIn_of_leafOk find_list_split list_split_leafOk

end
end LeanVM.Guest.B1.Digest
