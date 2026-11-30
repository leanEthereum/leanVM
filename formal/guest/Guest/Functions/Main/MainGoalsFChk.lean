/-
  Guest.Functions.Main.MainGoalsFChk

  `main`'s first loops (`main_loop0`, `main_loop1`), checked by kernel evaluation: their places in
  the program, their loop shape, and that they place nothing.
-/

module

public import Guest.Memory.Uniform
public import Guest.Functions.Digest.LoopComplete
public import Guest.Data.NameStrings
import Guest.Functions.Common.Find
import Guest.Functions.Digest.Lists

/-!
# `main`'s first loops, checked

`main_loop0`, `main_loop1` write the hinted duplicate signature claims: each block is
atoms and one heap hint, no load. `mfLoop_pure`: the two place nothing and call only each other.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem mfL1_idx : coreProgram.find? fn_idx% «main_loop0» = some (coreProgram.getD idx% «main_loop0» default) :=
  find_of_idx

set_option maxRecDepth 100000 in
theorem mfL2_idx : coreProgram.find? fn_idx% «main_loop1» = some (coreProgram.getD idx% «main_loop1» default) :=
  find_of_idx

set_option maxRecDepth 100000 in
theorem mfL1_shape : loopShapeF (coreProgram.getD idx% «main_loop0» default) fn_idx% «main_loop0» =
    true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mfL2_shape : loopShapeF (coreProgram.getD idx% «main_loop1» default) fn_idx% «main_loop1» =
    true := by decide +kernel

/-- `main`'s first two loops. -/
def mfLoopSet : List FnId := [fn_idx% «main_loop0», fn_idx% «main_loop1»]

/-- Every member of `mfLoopSet` places nothing and calls members only. -/
noncomputable def mfLoopOk : Bool :=
  mfLoopSet.all fun g => match coreProgram.find? g with
    | some fn => Stmt.pureList mfLoopSet fn.body
    | none => true

set_option maxRecDepth 100000 in
theorem mfLoop_ok : mfLoopOk = true := by decide +kernel

theorem mfLoop_pure : coreProgram.PureIn mfLoopSet := by
  intro g hg fn hf
  have h := List.all_eq_true.mp mfLoop_ok g hg
  rw [hf] at h
  exact h

end
end LeanVM.Guest.Functions.Main
