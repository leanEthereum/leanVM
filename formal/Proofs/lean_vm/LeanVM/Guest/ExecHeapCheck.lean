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
spine, by `heapRunsFn` over ranges of functions, one theorem each (`all_core`, `all_past`).
-/

set_option Elab.async false

namespace LeanVM.Guest

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Core LeanVM.Compiler

@[expose] public section

theorem heapRuns_head : (coreProgram.take bigAt).all heapRunsFn = true := by decide +kernel

theorem heapRuns_big : ((coreProgram.drop bigAt).take 1).all heapRunsFn = true := by decide +kernel

theorem heapRuns_0 : ((past 0).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_1 : ((past 1).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_2 : ((past 2).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_3 : ((past 3).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_4 : ((past 4).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_5 : ((past 5).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_6 : ((past 6).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_7 : ((past 7).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_8 : ((past 8).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_9 : ((past 9).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_10 : ((past 10).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_11 : ((past 11).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_12 : ((past 12).take 100).all heapRunsFn = true := by decide +kernel

theorem heapRuns_rest : (past 13).all heapRunsFn = true := by decide +kernel

/-- **Every heap hint of the guest's core IR runs within its pointer's allocation**, at its function's spine. -/
theorem heapRuns_core :
    coreProgram.all (fun fn ↦ (blockAtoms fn.body).all (heapRunB (Bridge.spine fn.body))) = true := by
  have h := all_core heapRuns_head heapRuns_big <|
    all_past 0 heapRuns_0 <| all_past 1 heapRuns_1 <| all_past 2 heapRuns_2 <| all_past 3 heapRuns_3 <|
    all_past 4 heapRuns_4 <| all_past 5 heapRuns_5 <| all_past 6 heapRuns_6 <| all_past 7 heapRuns_7 <|
    all_past 8 heapRuns_8 <| all_past 9 heapRuns_9 <| all_past 10 heapRuns_10 <| all_past 11 heapRuns_11 <|
    all_past 12 heapRuns_12 heapRuns_rest
  exact List.all_eq_true.mpr fun fn hfn ↦ heapRunsFn_sound (List.all_eq_true.mp h fn hfn)

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.heapRuns_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.heapRuns_core
