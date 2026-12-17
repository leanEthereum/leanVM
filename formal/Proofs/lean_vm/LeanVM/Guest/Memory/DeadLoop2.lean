/-
  LeanVM.Guest.Memory.DeadLoop2

  `main_loop2`'s body names no dead value but as a range row's unread second output: `deadB`, by the kernel.
-/

module

public import LeanVM.Guest.Memory.DeadList
import LeanVM.Guest.CoreRef

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core

@[expose] public section

set_option maxRecDepth 100000 in
/-- **`main_loop2`'s body** is `atomDeadOk` throughout. -/
theorem deadBody_loop2 : listDeadOk (deadList (fn_idx% «main_loop2»)) (fn% «main_loop2»).body = true :=
  listDeadB_sound (m := deadMask xDeadIdx) (by decide +kernel) _ (by rw [← deadB.kc_eq]; decide +kernel)

end

end LeanVM.Guest.Memory
