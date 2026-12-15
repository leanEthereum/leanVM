/-
  LeanVM.Guest.Memory.DeadLoop2.P5

  Chunks of `main_loop2`'s body that name no dead value but as a range row's unread second output.
-/

module

public import LeanVM.Guest.Memory.DeadList
import LeanVM.Guest.CoreRef
import LeanVM.Guest.Data.ValNames.main_loop2

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

set_option maxRecDepth 100000

theorem dead2_73 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 365).take 5) = true := by
  decide +kernel

theorem dead2_74 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 370).take 5) = true := by
  decide +kernel

end

end LeanVM.Guest.Memory
