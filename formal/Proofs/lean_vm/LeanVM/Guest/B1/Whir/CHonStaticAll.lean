/-
  LeanVM.Guest.B1.Whir.CHonStaticAll

  Every arm's buffer facts at every rate.
-/

module

public import LeanVM.Guest.B1.Whir.CHonStatic
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

theorem honStatic_0_0 : HonStatic (osCfgR 0 0) := by decide +kernel

theorem honStatic_1_0 : HonStatic (osCfgR 1 0) := by decide +kernel

theorem honStatic_2_0 : HonStatic (osCfgR 2 0) := by decide +kernel

theorem honStatic_3_0 : HonStatic (osCfgR 3 0) := by decide +kernel

theorem honStatic_4_0 : HonStatic (osCfgR 4 0) := by decide +kernel

theorem honStatic_5_0 : HonStatic (osCfgR 5 0) := by decide +kernel

theorem honStatic_6_0 : HonStatic (osCfgR 6 0) := by decide +kernel

theorem honStatic_7_0 : HonStatic (osCfgR 7 0) := by decide +kernel

theorem honStatic_8_0 : HonStatic (osCfgR 8 0) := by decide +kernel

theorem honStatic_9_0 : HonStatic (osCfgR 9 0) := by decide +kernel

theorem honStatic_10_0 : HonStatic (osCfgR 10 0) := by decide +kernel

theorem honStatic_0_1 : HonStatic (osCfgR 0 1) := by decide +kernel

theorem honStatic_1_1 : HonStatic (osCfgR 1 1) := by decide +kernel

theorem honStatic_2_1 : HonStatic (osCfgR 2 1) := by decide +kernel

theorem honStatic_3_1 : HonStatic (osCfgR 3 1) := by decide +kernel

theorem honStatic_4_1 : HonStatic (osCfgR 4 1) := by decide +kernel

theorem honStatic_5_1 : HonStatic (osCfgR 5 1) := by decide +kernel

theorem honStatic_6_1 : HonStatic (osCfgR 6 1) := by decide +kernel

theorem honStatic_7_1 : HonStatic (osCfgR 7 1) := by decide +kernel

theorem honStatic_8_1 : HonStatic (osCfgR 8 1) := by decide +kernel

theorem honStatic_9_1 : HonStatic (osCfgR 9 1) := by decide +kernel

theorem honStatic_10_1 : HonStatic (osCfgR 10 1) := by decide +kernel

theorem honStatic_0_2 : HonStatic (osCfgR 0 2) := by decide +kernel

theorem honStatic_1_2 : HonStatic (osCfgR 1 2) := by decide +kernel

theorem honStatic_2_2 : HonStatic (osCfgR 2 2) := by decide +kernel

theorem honStatic_3_2 : HonStatic (osCfgR 3 2) := by decide +kernel

theorem honStatic_4_2 : HonStatic (osCfgR 4 2) := by decide +kernel

theorem honStatic_5_2 : HonStatic (osCfgR 5 2) := by decide +kernel

theorem honStatic_6_2 : HonStatic (osCfgR 6 2) := by decide +kernel

theorem honStatic_7_2 : HonStatic (osCfgR 7 2) := by decide +kernel

theorem honStatic_8_2 : HonStatic (osCfgR 8 2) := by decide +kernel

theorem honStatic_9_2 : HonStatic (osCfgR 9 2) := by decide +kernel

theorem honStatic_10_2 : HonStatic (osCfgR 10 2) := by decide +kernel

theorem honStatic_0_3 : HonStatic (osCfgR 0 3) := by decide +kernel

theorem honStatic_1_3 : HonStatic (osCfgR 1 3) := by decide +kernel

theorem honStatic_2_3 : HonStatic (osCfgR 2 3) := by decide +kernel

theorem honStatic_3_3 : HonStatic (osCfgR 3 3) := by decide +kernel

theorem honStatic_4_3 : HonStatic (osCfgR 4 3) := by decide +kernel

theorem honStatic_5_3 : HonStatic (osCfgR 5 3) := by decide +kernel

theorem honStatic_6_3 : HonStatic (osCfgR 6 3) := by decide +kernel

theorem honStatic_7_3 : HonStatic (osCfgR 7 3) := by decide +kernel

theorem honStatic_8_3 : HonStatic (osCfgR 8 3) := by decide +kernel

theorem honStatic_9_3 : HonStatic (osCfgR 9 3) := by decide +kernel

theorem honStatic_10_3 : HonStatic (osCfgR 10 3) := by decide +kernel

/-- **Every arm at every rate.** -/
theorem honStatic_all (m ri : ℕ) (hm : m < 11) (hr : ri < 4) : HonStatic (osCfgR m ri) := by
  interval_cases m <;> interval_cases ri
  · exact honStatic_0_0
  · exact honStatic_0_1
  · exact honStatic_0_2
  · exact honStatic_0_3
  · exact honStatic_1_0
  · exact honStatic_1_1
  · exact honStatic_1_2
  · exact honStatic_1_3
  · exact honStatic_2_0
  · exact honStatic_2_1
  · exact honStatic_2_2
  · exact honStatic_2_3
  · exact honStatic_3_0
  · exact honStatic_3_1
  · exact honStatic_3_2
  · exact honStatic_3_3
  · exact honStatic_4_0
  · exact honStatic_4_1
  · exact honStatic_4_2
  · exact honStatic_4_3
  · exact honStatic_5_0
  · exact honStatic_5_1
  · exact honStatic_5_2
  · exact honStatic_5_3
  · exact honStatic_6_0
  · exact honStatic_6_1
  · exact honStatic_6_2
  · exact honStatic_6_3
  · exact honStatic_7_0
  · exact honStatic_7_1
  · exact honStatic_7_2
  · exact honStatic_7_3
  · exact honStatic_8_0
  · exact honStatic_8_1
  · exact honStatic_8_2
  · exact honStatic_8_3
  · exact honStatic_9_0
  · exact honStatic_9_1
  · exact honStatic_9_2
  · exact honStatic_9_3
  · exact honStatic_10_0
  · exact honStatic_10_1
  · exact honStatic_10_2
  · exact honStatic_10_3

end
end LeanVM.Guest.B1.Whir
