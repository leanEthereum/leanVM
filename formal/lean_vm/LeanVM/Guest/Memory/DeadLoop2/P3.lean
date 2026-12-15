/-
  LeanVM.Guest.Memory.DeadLoop2.P3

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

theorem dead2_44 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 220).take 5) = true := by
  decide +kernel

theorem dead2_45 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 225).take 5) = true := by
  decide +kernel

theorem dead2_46 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 230).take 5) = true := by
  decide +kernel

theorem dead2_47 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 235).take 5) = true := by
  decide +kernel

theorem dead2_48 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 240).take 5) = true := by
  decide +kernel

theorem dead2_49 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 245).take 5) = true := by
  decide +kernel

theorem dead2_50 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 250).take 5) = true := by
  decide +kernel

theorem dead2_51 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 255).take 5) = true := by
  decide +kernel

theorem dead2_52 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 260).take 5) = true := by
  decide +kernel

theorem dead2_53 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 265).take 5) = true := by
  decide +kernel

theorem dead2_54 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 270).take 5) = true := by
  decide +kernel

theorem dead2_55 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 275).take 5) = true := by
  decide +kernel

theorem dead2_56 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 280).take 5) = true := by
  decide +kernel

theorem dead2_57 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 285).take 5) = true := by
  decide +kernel

theorem dead2_58 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 290).take 5) = true := by
  decide +kernel

theorem dead2_59 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 295).take 5) = true := by
  decide +kernel

theorem dead2_60 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 300).take 5) = true := by
  decide +kernel

theorem dead2_61 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 305).take 5) = true := by
  decide +kernel

theorem dead2_62 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 310).take 5) = true := by
  decide +kernel

theorem dead2_63 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 315).take 5) = true := by
  decide +kernel

theorem dead2_64 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 320).take 5) = true := by
  decide +kernel

theorem dead2_65 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 325).take 5) = true := by
  decide +kernel

theorem dead2_66 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 330).take 5) = true := by
  decide +kernel

theorem dead2_67 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 335).take 5) = true := by
  decide +kernel

theorem dead2_68 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 340).take 5) = true := by
  decide +kernel

theorem dead2_69 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 345).take 5) = true := by
  decide +kernel

end

end LeanVM.Guest.Memory
