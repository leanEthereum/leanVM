/-
  LeanVM.Guest.Memory.DeadLoop2

  `main_loop2`'s body names no dead value but as a range row's unread second output, in chunks of statements for the
  kernel, the chunks in modules of their own (`DeadLoop2/`) that build side by side.
-/

module

public import LeanVM.Guest.Memory.DeadLoop2.P0
public import LeanVM.Guest.Memory.DeadLoop2.P1
public import LeanVM.Guest.Memory.DeadLoop2.P2
public import LeanVM.Guest.Memory.DeadLoop2.P3
public import LeanVM.Guest.Memory.DeadLoop2.P4
public import LeanVM.Guest.Memory.DeadLoop2.P5
import LeanVM.Guest.CoreRef
import LeanVM.Guest.Data.ValNames.main_loop2

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core

@[expose] public section

set_option maxRecDepth 100000

/-- **`main_loop2`'s body** is `atomDeadOk` throughout, its 75 chunks of 5 statements checked apart. -/
theorem deadBody_loop2 : listDeadOk (deadList (fn_idx% «main_loop2»)) (fn% «main_loop2»).body = true :=
  listDeadOk_of_drops _ 5 75 _ (by decide +kernel) fun i hi ↦
    match i, hi with
    | 0, _ => dead2_0
    | 1, _ => dead2_1
    | 2, _ => dead2_2
    | 3, _ => dead2_3
    | 4, _ => dead2_4
    | 5, _ => dead2_5
    | 6, _ => dead2_6
    | 7, _ => dead2_7
    | 8, _ => dead2_8
    | 9, _ => dead2_9
    | 10, _ => dead2_10
    | 11, _ => dead2_11
    | 12, _ => dead2_12
    | 13, _ => dead2_13
    | 14, _ => dead2_14
    | 15, _ => dead2_15
    | 16, _ => dead2_16
    | 17, _ => dead2_17
    | 18, _ => dead2_18
    | 19, _ => dead2_19
    | 20, _ => dead2_20
    | 21, _ => dead2_21
    | 22, _ => dead2_22
    | 23, _ => dead2_23
    | 24, _ => dead2_24
    | 25, _ => dead2_25
    | 26, _ => dead2_26
    | 27, _ => dead2_27
    | 28, _ => dead2_28
    | 29, _ => dead2_29
    | 30, _ => dead2_30
    | 31, _ => dead2_31
    | 32, _ => dead2_32
    | 33, _ => dead2_33
    | 34, _ => dead2_34
    | 35, _ => dead2_35
    | 36, _ => dead2_36
    | 37, _ => dead2_37
    | 38, _ => dead2_38
    | 39, _ => dead2_39
    | 40, _ => dead2_40
    | 41, _ => dead2_41
    | 42, _ => dead2_42
    | 43, _ => dead2_43
    | 44, _ => dead2_44
    | 45, _ => dead2_45
    | 46, _ => dead2_46
    | 47, _ => dead2_47
    | 48, _ => dead2_48
    | 49, _ => dead2_49
    | 50, _ => dead2_50
    | 51, _ => dead2_51
    | 52, _ => dead2_52
    | 53, _ => dead2_53
    | 54, _ => dead2_54
    | 55, _ => dead2_55
    | 56, _ => dead2_56
    | 57, _ => dead2_57
    | 58, _ => dead2_58
    | 59, _ => dead2_59
    | 60, _ => dead2_60
    | 61, _ => dead2_61
    | 62, _ => dead2_62
    | 63, _ => dead2_63
    | 64, _ => dead2_64
    | 65, _ => dead2_65
    | 66, _ => dead2_66
    | 67, _ => dead2_67
    | 68, _ => dead2_68
    | 69, _ => dead2_69
    | 70, _ => dead2_70
    | 71, _ => dead2_71
    | 72, _ => dead2_72
    | 73, _ => dead2_73
    | 74, _ => dead2_74
    | n + 75, h => absurd h (by omega)

end

end LeanVM.Guest.Memory
