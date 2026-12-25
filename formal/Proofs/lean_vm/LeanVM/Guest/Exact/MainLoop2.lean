/-
  LeanVM.Guest.Exact.MainLoop2

  `main_loop3` is exact for free: its body, checked by chunks, has no computed hint and calls only itself.
-/

module

public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.CoreRef
import LeanVM.KernelRfl
public import LeanVM.Guest.Data.NameStrings

/-!
# `main_loop3`, exact for free

`main_loop3` (leanXMSS's check inline, its hints all witness entries) is too large for `exactFree`'s one kernel
evaluation. Its body has no computed hint and calls only `main_loop3`, by one kernel walk on `Stmt`'s recursor
(`Stmt.atomsCalleesR`), so `exactFreeG_of_atoms` applies.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core

@[expose] public section

/-- `main_loop3`'s body has no computed hint and calls only `main_loop3`, by the kernel. -/
theorem main_loop3_atomsCallees :
    Stmt.atomsCalleesR (fun a => !isComputed a) (Nat.beq · fn_idx% «main_loop3») (fn% «main_loop3»).body = true := by
  decide +kernel

theorem main_loop3_exactFree : ExactFreeG fn_idx% «main_loop3» := by
  have hb := Stmt.atomsCalleesR_spec _ main_loop3_atomsCallees
  have hidx : (calleeIdx (idx% «main_loop3») (fn_idx% «main_loop3»)).isSome = true := by decide +kernel
  exact exactFreeG_of_atoms (j := idx% «main_loop3») (fn := fn% «main_loop3») (by kernel_rfl) (by kernel_rfl) hb.1
    (fun g hg => by rw [Nat.eq_of_beq_eq_true (List.all_eq_true.mp hb.2 g hg)]; exact hidx) (by decide +kernel)

end
end LeanVM.Guest.Memory
