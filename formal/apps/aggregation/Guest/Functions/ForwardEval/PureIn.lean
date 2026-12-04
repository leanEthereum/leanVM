/-
  Guest.Functions.ForwardEval.PureIn

  `Program.PureIn` as a kernel check: a set of functions placing nothing.
-/

module

public import Guest.Memory.Uniform
public import Guest.Functions.Common.Find

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- `Program.PureIn` of the core program, as a check: function `g` read at its position `g - 1`
(`nthR`), so the kernel unfolds no other function. -/
noncomputable def pureInB (S : List FnId) : Bool :=
  S.all fun g ↦ match nthR coreProgram (g - 1) with
    | some fn => fn.id == g && Stmt.pureList S fn.body
    | none => false

theorem pureIn_of_pureInB {S : List FnId} (h : pureInB S = true) : coreProgram.PureIn S := by
  intro g hg fn hf
  have := List.all_eq_true.mp h g hg
  split at this
  · rename_i fn' h1
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [coreProgram_find?_nth h1 this.1, Option.some.injEq] at hf
    exact hf ▸ this.2
  · cases this

end
end LeanVM.Guest.Functions.Tables
