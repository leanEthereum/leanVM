/-
  LeanVM.Guest.Memory.DeadLoop3

  `main_loop3`'s body names no dead value but as a range row's unread second output, in chunks of statements for the
  kernel.
-/

module

public import LeanVM.Guest.Memory.DeadList
import LeanVM.Guest.CoreRef
import LeanVM.Guest.Data.ValNames.main_loop3

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

set_option maxRecDepth 100000

theorem dead3_0 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 0).take 20) = true := by
  decide +kernel

theorem dead3_1 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 20).take 20) = true := by
  decide +kernel

theorem dead3_2 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 40).take 20) = true := by
  decide +kernel

theorem dead3_3 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 60).take 20) = true := by
  decide +kernel

theorem dead3_4 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 80).take 20) = true := by
  decide +kernel

theorem dead3_5 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 100).take 20) = true := by
  decide +kernel

theorem dead3_6 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 120).take 20) = true := by
  decide +kernel

theorem dead3_7 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 140).take 20) = true := by
  decide +kernel

theorem dead3_8 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 160).take 20) = true := by
  decide +kernel

theorem dead3_9 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 180).take 20) = true := by
  decide +kernel

theorem dead3_10 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 200).take 20) = true := by
  decide +kernel

theorem dead3_11 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 220).take 20) = true := by
  decide +kernel

theorem dead3_12 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 240).take 20) = true := by
  decide +kernel

theorem dead3_13 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 260).take 20) = true := by
  decide +kernel

theorem dead3_14 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 280).take 20) = true := by
  decide +kernel

theorem dead3_15 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 300).take 20) = true := by
  decide +kernel

theorem dead3_16 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 320).take 20) = true := by
  decide +kernel

theorem dead3_17 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 340).take 20) = true := by
  decide +kernel

theorem dead3_18 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 360).take 20) = true := by
  decide +kernel

theorem dead3_19 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 380).take 20) = true := by
  decide +kernel

theorem dead3_20 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 400).take 20) = true := by
  decide +kernel

theorem dead3_21 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 420).take 20) = true := by
  decide +kernel

theorem dead3_22 :
    listDeadOk (deadList (fn_idx% «main_loop3»)) (((fn% «main_loop3»).body.drop 440).take 20) = true := by
  decide +kernel

/-- **`main_loop3`'s body** is `atomDeadOk` throughout, its 23 chunks of 20 statements checked apart. -/
theorem deadBody_loop3 : listDeadOk (deadList (fn_idx% «main_loop3»)) (fn% «main_loop3»).body = true :=
  listDeadOk_of_drops _ 20 23 _ (by decide +kernel) fun i hi ↦
    match i, hi with
    | 0, _ => dead3_0
    | 1, _ => dead3_1
    | 2, _ => dead3_2
    | 3, _ => dead3_3
    | 4, _ => dead3_4
    | 5, _ => dead3_5
    | 6, _ => dead3_6
    | 7, _ => dead3_7
    | 8, _ => dead3_8
    | 9, _ => dead3_9
    | 10, _ => dead3_10
    | 11, _ => dead3_11
    | 12, _ => dead3_12
    | 13, _ => dead3_13
    | 14, _ => dead3_14
    | 15, _ => dead3_15
    | 16, _ => dead3_16
    | 17, _ => dead3_17
    | 18, _ => dead3_18
    | 19, _ => dead3_19
    | 20, _ => dead3_20
    | 21, _ => dead3_21
    | 22, _ => dead3_22
    | n + 23, h => absurd h (by omega)

end

end LeanVM.Guest.Memory
