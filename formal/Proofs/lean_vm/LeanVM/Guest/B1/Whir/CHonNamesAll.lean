/-
  LeanVM.Guest.B1.Whir.CHonNamesAll

  Every arm's callees' kinds at every rate.
-/

module

public import LeanVM.Guest.B1.Whir.CHonNames
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

theorem honNames_0_0 : HonNames (osCfgR 0 0) := by decide +kernel

theorem honNames_1_0 : HonNames (osCfgR 1 0) := by decide +kernel

theorem honNames_2_0 : HonNames (osCfgR 2 0) := by decide +kernel

theorem honNames_3_0 : HonNames (osCfgR 3 0) := by decide +kernel

theorem honNames_4_0 : HonNames (osCfgR 4 0) := by decide +kernel

theorem honNames_5_0 : HonNames (osCfgR 5 0) := by decide +kernel

theorem honNames_6_0 : HonNames (osCfgR 6 0) := by decide +kernel

theorem honNames_7_0 : HonNames (osCfgR 7 0) := by decide +kernel

theorem honNames_8_0 : HonNames (osCfgR 8 0) := by decide +kernel

theorem honNames_9_0 : HonNames (osCfgR 9 0) := by decide +kernel

theorem honNames_10_0 : HonNames (osCfgR 10 0) := by decide +kernel

theorem honNames_0_1 : HonNames (osCfgR 0 1) := by decide +kernel

theorem honNames_1_1 : HonNames (osCfgR 1 1) := by decide +kernel

theorem honNames_2_1 : HonNames (osCfgR 2 1) := by decide +kernel

theorem honNames_3_1 : HonNames (osCfgR 3 1) := by decide +kernel

theorem honNames_4_1 : HonNames (osCfgR 4 1) := by decide +kernel

theorem honNames_5_1 : HonNames (osCfgR 5 1) := by decide +kernel

theorem honNames_6_1 : HonNames (osCfgR 6 1) := by decide +kernel

theorem honNames_7_1 : HonNames (osCfgR 7 1) := by decide +kernel

theorem honNames_8_1 : HonNames (osCfgR 8 1) := by decide +kernel

theorem honNames_9_1 : HonNames (osCfgR 9 1) := by decide +kernel

theorem honNames_10_1 : HonNames (osCfgR 10 1) := by decide +kernel

theorem honNames_0_2 : HonNames (osCfgR 0 2) := by decide +kernel

theorem honNames_1_2 : HonNames (osCfgR 1 2) := by decide +kernel

theorem honNames_2_2 : HonNames (osCfgR 2 2) := by decide +kernel

theorem honNames_3_2 : HonNames (osCfgR 3 2) := by decide +kernel

theorem honNames_4_2 : HonNames (osCfgR 4 2) := by decide +kernel

theorem honNames_5_2 : HonNames (osCfgR 5 2) := by decide +kernel

theorem honNames_6_2 : HonNames (osCfgR 6 2) := by decide +kernel

theorem honNames_7_2 : HonNames (osCfgR 7 2) := by decide +kernel

theorem honNames_8_2 : HonNames (osCfgR 8 2) := by decide +kernel

theorem honNames_9_2 : HonNames (osCfgR 9 2) := by decide +kernel

theorem honNames_10_2 : HonNames (osCfgR 10 2) := by decide +kernel

theorem honNames_0_3 : HonNames (osCfgR 0 3) := by decide +kernel

theorem honNames_1_3 : HonNames (osCfgR 1 3) := by decide +kernel

theorem honNames_2_3 : HonNames (osCfgR 2 3) := by decide +kernel

theorem honNames_3_3 : HonNames (osCfgR 3 3) := by decide +kernel

theorem honNames_4_3 : HonNames (osCfgR 4 3) := by decide +kernel

theorem honNames_5_3 : HonNames (osCfgR 5 3) := by decide +kernel

theorem honNames_6_3 : HonNames (osCfgR 6 3) := by decide +kernel

theorem honNames_7_3 : HonNames (osCfgR 7 3) := by decide +kernel

theorem honNames_8_3 : HonNames (osCfgR 8 3) := by decide +kernel

theorem honNames_9_3 : HonNames (osCfgR 9 3) := by decide +kernel

theorem honNames_10_3 : HonNames (osCfgR 10 3) := by decide +kernel

/-- **Every arm at every rate.** -/
theorem honNames_all (m ri : ℕ) (hm : m < 11) (hr : ri < 4) : HonNames (osCfgR m ri) := by
  interval_cases m <;> interval_cases ri
  · exact honNames_0_0
  · exact honNames_0_1
  · exact honNames_0_2
  · exact honNames_0_3
  · exact honNames_1_0
  · exact honNames_1_1
  · exact honNames_1_2
  · exact honNames_1_3
  · exact honNames_2_0
  · exact honNames_2_1
  · exact honNames_2_2
  · exact honNames_2_3
  · exact honNames_3_0
  · exact honNames_3_1
  · exact honNames_3_2
  · exact honNames_3_3
  · exact honNames_4_0
  · exact honNames_4_1
  · exact honNames_4_2
  · exact honNames_4_3
  · exact honNames_5_0
  · exact honNames_5_1
  · exact honNames_5_2
  · exact honNames_5_3
  · exact honNames_6_0
  · exact honNames_6_1
  · exact honNames_6_2
  · exact honNames_6_3
  · exact honNames_7_0
  · exact honNames_7_1
  · exact honNames_7_2
  · exact honNames_7_3
  · exact honNames_8_0
  · exact honNames_8_1
  · exact honNames_8_2
  · exact honNames_8_3
  · exact honNames_9_0
  · exact honNames_9_1
  · exact honNames_9_2
  · exact honNames_9_3
  · exact honNames_10_0
  · exact honNames_10_1
  · exact honNames_10_2
  · exact honNames_10_3

end
end LeanVM.Guest.B1.Whir
