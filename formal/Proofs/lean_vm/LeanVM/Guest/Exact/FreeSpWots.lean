/-
  LeanVM.Guest.Exact.FreeSpWots

  `sp_wots` is exact for free: its body has no computed hint and no call, by one kernel walk.
-/

module

public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreIds
public import LeanVM.Guest.Data.NameStrings

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

public section

/-- `sp_wots`' body has no computed hint and no call, by the kernel. -/
theorem sp_wots_atomsCallees :
    Stmt.atomsCalleesR (fun a => !isComputed a) (fun _ => false) (fn% «sp_wots»).body = true := by
  decide +kernel

theorem sp_wots_exactFree : ExactFreeG fn_idx% «sp_wots» := by
  have hb := Stmt.atomsCalleesR_spec _ sp_wots_atomsCallees
  refine exactFreeG_of_atoms (j := idx% «sp_wots») rfl rfl hb.1 (fun g hg => ?_) (by decide +kernel)
  simpa using List.all_eq_true.mp hb.2 g hg

end
end LeanVM.Guest.Memory
