/-
  LeanVM.Guest.Memory.DeadLoop2.P0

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

theorem dead2_0 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 0).take 5) = true := by
  decide +kernel

theorem dead2_1 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 5).take 5) = true := by
  decide +kernel

theorem dead2_2 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 10).take 5) = true := by
  decide +kernel

theorem dead2_3 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 15).take 5) = true := by
  decide +kernel

theorem dead2_4 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 20).take 5) = true := by
  decide +kernel

theorem dead2_5 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 25).take 5) = true := by
  decide +kernel

theorem dead2_6 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 30).take 5) = true := by
  decide +kernel

theorem dead2_7 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 35).take 5) = true := by
  decide +kernel

theorem dead2_8 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 40).take 5) = true := by
  decide +kernel

theorem dead2_9 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 45).take 5) = true := by
  decide +kernel

theorem dead2_10 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 50).take 5) = true := by
  decide +kernel

theorem dead2_11 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 55).take 5) = true := by
  decide +kernel

theorem dead2_12 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 60).take 5) = true := by
  decide +kernel

theorem dead2_13 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 65).take 5) = true := by
  decide +kernel

theorem dead2_14 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 70).take 5) = true := by
  decide +kernel

theorem dead2_15 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 75).take 5) = true := by
  decide +kernel

theorem dead2_16 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 80).take 5) = true := by
  decide +kernel

theorem dead2_17 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 85).take 5) = true := by
  decide +kernel

theorem dead2_18 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 90).take 5) = true := by
  decide +kernel

theorem dead2_19 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 95).take 5) = true := by
  decide +kernel

theorem dead2_20 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 100).take 5) = true := by
  decide +kernel

theorem dead2_21 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 105).take 5) = true := by
  decide +kernel

theorem dead2_22 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 110).take 5) = true := by
  decide +kernel

theorem dead2_23 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 115).take 5) = true := by
  decide +kernel

theorem dead2_24 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 120).take 5) = true := by
  decide +kernel

theorem dead2_25 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 125).take 5) = true := by
  decide +kernel

theorem dead2_26 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 130).take 5) = true := by
  decide +kernel

theorem dead2_27 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 135).take 5) = true := by
  decide +kernel

theorem dead2_28 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 140).take 5) = true := by
  decide +kernel

theorem dead2_29 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 145).take 5) = true := by
  decide +kernel

theorem dead2_30 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 150).take 5) = true := by
  decide +kernel

theorem dead2_31 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 155).take 5) = true := by
  decide +kernel

theorem dead2_32 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 160).take 5) = true := by
  decide +kernel

theorem dead2_33 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 165).take 5) = true := by
  decide +kernel

theorem dead2_34 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 170).take 5) = true := by
  decide +kernel

theorem dead2_35 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 175).take 5) = true := by
  decide +kernel

theorem dead2_36 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 180).take 5) = true := by
  decide +kernel

theorem dead2_37 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 185).take 5) = true := by
  decide +kernel

theorem dead2_38 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 190).take 5) = true := by
  decide +kernel

theorem dead2_39 :
    listDeadOk (deadList (fn_idx% «main_loop2»)) (((fn% «main_loop2»).body.drop 195).take 5) = true := by
  decide +kernel

end

end LeanVM.Guest.Memory
