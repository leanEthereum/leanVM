/-
  LeanVM.Guest.Exact.MainLoop2

  `main_loop2` is exact for free: its body, checked by chunks, has no computed hint and calls only itself.
-/

module

public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreIds
public import LeanVM.Guest.Data.NameStrings

/-!
# `main_loop2`, exact for free

`main_loop2` (leanXMSS's check inline, its hints all witness entries) is too large for `exactFree`'s one kernel
evaluation. Its body has no computed hint and calls only `main_loop2`, by one kernel walk on `Stmt`'s recursor
(`Stmt.atomsCalleesR`), so `exactFreeG_of_atoms` applies.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

/-- `main_loop2`'s body has no computed hint and calls only `main_loop2`, by the kernel. -/
theorem main_loop2_atomsCallees :
    Stmt.atomsCalleesR (fun a => !isComputed a) (Nat.beq · fn_idx% «main_loop2») (fn% «main_loop2»).body = true := by
  decide +kernel

theorem main_loop2_exactFree : ExactFreeG fn_idx% «main_loop2» := by
  have hb := Stmt.atomsCalleesR_spec _ main_loop2_atomsCallees
  have hidx : (calleeIdx (idx% «main_loop2») (fn_idx% «main_loop2»)).isSome = true := by decide +kernel
  exact exactFreeG_of_atoms (j := idx% «main_loop2») rfl rfl hb.1
    (fun g hg => by rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp hb.2 g hg)]; exact hidx) (by decide +kernel)

end
end LeanVM.Guest.Memory
