/-
  LeanVM.Compiler.Complete.ExecDone

  The executor's completeness on the back end's programs from piece A, every other piece proved.
-/

module

public import LeanVM.Compiler.Complete.ExecReduce
public import LeanVM.Compiler.Complete.ExecPrologue
public import LeanVM.Compiler.Complete.ExecTable
public import LeanVM.Compiler.Complete.ExecWords
public import LeanVM.Compiler.Complete.Reserve

/-!
# The executor's completeness, all pieces but A

`program_exec_complete_of_fn`: `ProgramExecCompleteStmt` from `FnTrackedStmt` (piece A, an
instance's tracked run from its callees'), with B `hint_table`, C `reserve_stmt`, D/E
`hint_words`, the prologue `prologue`, F `inst_tracked` and G `tracked_run_of`,
`program_exec_complete_of`.
-/

namespace LeanVM.Compiler.Complete

@[expose] public section

/-- **The executor's completeness on the back end's programs**, from piece A. -/
theorem program_exec_complete_of_fn (hA : FnTrackedStmt) : ProgramExecCompleteStmt :=
  program_exec_complete_of hint_table reserve_stmt hint_words (tracked_run_of hA prologue)

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.program_exec_complete_of_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_exec_complete_of_fn
