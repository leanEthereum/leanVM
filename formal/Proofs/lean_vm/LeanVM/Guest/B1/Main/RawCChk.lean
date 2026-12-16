/-
  LeanVM.Guest.B1.Main.RawCChk

  `main`'s raw-signature loop `main_loop3` and `sp_layer`, which it calls, place nothing (by kernel
  evaluation), for its placed completeness (`main_loop2`'s is `RawAt`'s).
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.Memory.Placed

/-!
# `main_loop3`'s set

`pureOk`, `pureIn_of_ok`: a pure set by evaluation. `raw4_pure`: `main_loop3`, the leanSPHINCS check
inline in it, and `sp_layer`, which it calls, place nothing.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- Every member's body places nothing and calls members only. -/
noncomputable def pureOk (S : List FnId) : Bool :=
  S.all fun g => match coreProgram.find? g with
    | some fn => Stmt.pureList S fn.body
    | none => true

theorem pureIn_of_ok {S : List FnId} (h : pureOk S = true) : coreProgram.PureIn S := by
  intro g hg fn hf
  have h := List.all_eq_true.mp h g hg
  rw [hf] at h
  exact h

theorem raw4_pure : coreProgram.PureIn [fn_idx% «main_loop3», fn_idx% «sp_layer»] :=
  pureIn_of_ok (by decide +kernel)

end
end LeanVM.Guest.B1.Main
