/-
  LeanVM.Guest.Compiled.Cpl.ModedAt

  What the executor's completeness asks of each placed function: its hints and modedness, the loop shape, the jump
  tables' slots.
-/

module

public import LeanVM.Guest.Compiled.Cpl.HintsAt
public import LeanVM.Compiler.Kernel.Moded
public import LeanVM.Compiler.Keys
public import LeanVM.Compiler.LoopCheck
public import LeanVM.Guest.Deployed.Data
public import LeanVM.Guest.KernelLit

/-!
# The executor's conditions, entry by entry

`ModedFacts i pf`: entry `i`, placed as `pf`, has hints that are the statement's advice and with which it is moded
(`modedB`), is of the loop shape (`loopFnB`, `loopB`) reads its jump tables within the slots it finds
written (`tablesB`) and calls functions of its group (`keyCallsB`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

/-- The guest's jump tables have `Deployed.Data.jtSlots` slots. -/
kernel_rfl slotsG_size_jt : slotsG.size = Deployed.Data.jtSlots

/-- `__jump_tables` writes `Deployed.Data.jtEarly` of them. -/
kernel_rfl slotsG_early_jt : slotsG.early = Deployed.Data.jtEarly

@[expose] public section

/-- **What the executor's completeness asks of entry `i`**, placed as `pf`. -/
structure ModedFacts (i : ℕ) (pf : Placed) : Prop where
  hinted : ∃ H, HintsOk i pf.fn H ∧ modedB (guestTraced.getD i default) pf (fun p => H.getD p []) = true
  loopFn : Complete.loopFnB loopsG (guestTraced.getD i default) = true
  loop : Complete.loopB loopsG (guestTraced.getD i default) pf = true
  tables : tablesB slotsG (guestTraced.getD i default).core.id pf.fn.body = true
  calls : keyCallsB slotsG.keys (guestTraced.getD i default).core.id pf.fn.body = true

end
end LeanVM.Guest.Compiled.Cpl
