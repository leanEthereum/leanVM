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
spine, by `heapRunsFn` over ranges of functions, one theorem each (`range_checks`).
-/

set_option Elab.async false

namespace LeanVM.Guest

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Core LeanVM.Compiler

@[expose] public section

range_checks heapRuns_all : heapRunsFn

/-- **Every heap hint of the guest's core IR runs within its pointer's allocation**, at its function's spine. -/
theorem heapRuns_core :
    coreProgram.all (fun fn ↦ (blockAtoms fn.body).all (heapRunB (Bridge.spine fn.body))) = true :=
  List.all_eq_true.mpr fun fn hfn ↦ heapRunsFn_sound (List.all_eq_true.mp heapRuns_all fn hfn)

end
end LeanVM.Guest

/-- info: 'LeanVM.Guest.heapRuns_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.heapRuns_core
