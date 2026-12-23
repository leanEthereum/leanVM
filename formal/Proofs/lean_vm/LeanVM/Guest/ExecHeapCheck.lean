/-
  LeanVM.Guest.ExecHeapCheck

  The kernel check that every heap hint of the guest's core IR writes at least one word, within
  `2^20` words of its pointer, no more words than its destination holds, through a pointer its
  function's spine pins or as a witness entry.
-/

module

public import LeanVM.Guest.ExecHeapCheckDefs
public import LeanVM.Core.Memory.Atoms

/-!
# The guest's heap hint runs

`heapRuns_core`: every atom of every function of `coreProgram` passes `heapRunB` at its function's
spine, by `heapRunsFn` over ranges of functions, one theorem each, function 40 (`__loop2_main`, the
largest) alone: each declaration's kernel check stays within a few GB.
-/

set_option Elab.async false

namespace LeanVM.Guest

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Core LeanVM.Compiler

@[expose] public section

theorem heapRuns_0 : ((coreProgram.drop 0).take 40).all heapRunsFn = true := by decide +kernel

theorem heapRuns_40 : ((coreProgram.drop 40).take 1).all heapRunsFn = true := by decide +kernel

theorem heapRuns_41 : ((coreProgram.drop 41).take 159).all heapRunsFn = true := by decide +kernel

theorem heapRuns_200 : ((coreProgram.drop 200).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_300 : ((coreProgram.drop 300).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_400 : ((coreProgram.drop 400).take 200).all heapRunsFn = true := by decide +kernel

theorem heapRuns_600 : ((coreProgram.drop 600).take 200).all heapRunsFn = true := by decide +kernel

theorem heapRuns_800 : ((coreProgram.drop 800).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_900 : (coreProgram.drop 900).all heapRunsFn = true := by decide +kernel

/-- **Every heap hint of the guest's core IR runs within its pointer's allocation**, at its function's spine. -/
theorem heapRuns_core :
    coreProgram.all (fun fn ↦ (blockAtoms fn.body).all (heapRunB (Bridge.spine fn.body))) = true := by
  have h := all_range heapRuns_0 <| all_range heapRuns_40 <| all_range heapRuns_41 <| all_range heapRuns_200 <|
    all_range heapRuns_300 <| all_range heapRuns_400 <| all_range heapRuns_600 <| all_range heapRuns_800 heapRuns_900
  rw [List.drop_zero] at h
  exact List.all_eq_true.mpr fun fn hfn ↦ heapRunsFn_sound (List.all_eq_true.mp h fn hfn)

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.heapRuns_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.heapRuns_core
