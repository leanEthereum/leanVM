/-
  LeanVM.Compiler.Complete.ExecDone

  The executor's completeness on the back end's programs.
-/

module

public import LeanVM.Compiler.Complete.ExecReduce
public import LeanVM.Compiler.Complete.ExecPrologue
public import LeanVM.Compiler.Complete.ExecTable
public import LeanVM.Compiler.Complete.ExecWords
public import LeanVM.Compiler.Complete.Reserve
public import LeanVM.Compiler.Complete.ExecLoop
public import LeanVM.Compiler.Complete.ExecDisp

/-!
# The executor's completeness

`program_exec_complete_of_fn`: `ProgramExecCompleteStmt` from `FnTrackedStmt` (piece A, an
instance's tracked run from its callees'), with B `hint_table`, C `reserve_stmt`, D/E
`hint_words`, the prologue `prologue`, `inst_tracked`, `tracked_run_of` and
`program_exec_complete_of`. `ctl_stmt`: the calls run tracked (`ts_chain_env`, `ts_call`,
`ts_loop`, `ts_disp`, `nxtOf_loop_end`), so piece A holds (`fn_tracked_of`) and
`program_exec_complete`.
-/

namespace LeanVM.Compiler.Complete

@[expose] public section

/-- **The executor's completeness on the back end's programs**, from piece A. -/
theorem program_exec_complete_of_fn (hA : FnTrackedStmt) : ProgramExecCompleteStmt :=
  program_exec_complete_of hint_table reserve_stmt hint_words (tracked_run_of hA prologue)

/-- **The calls run tracked** at every instance in its run. -/
theorem ctl_stmt : CtlStmt := fun _ _ hX hE =>
  ⟨fun _ _ _ _ _ _ _ hm hT => IW.ts_chain_env hX hE head_tracked hm hT,
    fun _ _ hc ht => IW.ts_call hX hE head_tracked IW.enter_stmt hc ht,
    fun _ _ _ _ _ _ _ _ hm => IW.ts_loop hX hE head_tracked IW.enter_stmt hm,
    fun _ _ _ _ _ _ _ _ _ _ hds htb ht => IW.ts_disp hX hE head_tracked hds htb ht,
    fun hlp hu => IW.nxtOf_loop_end hX hE hlp hu⟩

/-- **The executor's completeness on the back end's programs.** -/
theorem program_exec_complete : ProgramExecCompleteStmt :=
  program_exec_complete_of_fn (fn_tracked_of ctl_stmt)

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.program_exec_complete_of_fn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_exec_complete_of_fn

/-- info: 'LeanVM.Compiler.Complete.program_exec_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.program_exec_complete
