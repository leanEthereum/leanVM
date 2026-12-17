/-
  LeanVM.Guest.B1.Whir.FactsAll

  Every size's facts at every rate.
-/

module

public import LeanVM.Guest.B1.Whir.Facts
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

theorem candB_0_0 : candB 0 0 = true := by decide +kernel

theorem candB_0_1 : candB 0 1 = true := by decide +kernel

theorem candB_0_2 : candB 0 2 = true := by decide +kernel

theorem candB_0_3 : candB 0 3 = true := by decide +kernel

theorem candB_1_0 : candB 1 0 = true := by decide +kernel

theorem candB_1_1 : candB 1 1 = true := by decide +kernel

theorem candB_1_2 : candB 1 2 = true := by decide +kernel

theorem candB_1_3 : candB 1 3 = true := by decide +kernel

theorem candB_2_0 : candB 2 0 = true := by decide +kernel

theorem candB_2_1 : candB 2 1 = true := by decide +kernel

theorem candB_2_2 : candB 2 2 = true := by decide +kernel

theorem candB_2_3 : candB 2 3 = true := by decide +kernel

theorem candB_3_0 : candB 3 0 = true := by decide +kernel

theorem candB_3_1 : candB 3 1 = true := by decide +kernel

theorem candB_3_2 : candB 3 2 = true := by decide +kernel

theorem candB_3_3 : candB 3 3 = true := by decide +kernel

theorem candB_4_0 : candB 4 0 = true := by decide +kernel

theorem candB_4_1 : candB 4 1 = true := by decide +kernel

theorem candB_4_2 : candB 4 2 = true := by decide +kernel

theorem candB_4_3 : candB 4 3 = true := by decide +kernel

theorem candB_5_0 : candB 5 0 = true := by decide +kernel

theorem candB_5_1 : candB 5 1 = true := by decide +kernel

theorem candB_5_2 : candB 5 2 = true := by decide +kernel

theorem candB_5_3 : candB 5 3 = true := by decide +kernel

theorem candB_6_0 : candB 6 0 = true := by decide +kernel

theorem candB_6_1 : candB 6 1 = true := by decide +kernel

theorem candB_6_2 : candB 6 2 = true := by decide +kernel

theorem candB_6_3 : candB 6 3 = true := by decide +kernel

theorem candB_7_0 : candB 7 0 = true := by decide +kernel

theorem candB_7_1 : candB 7 1 = true := by decide +kernel

theorem candB_7_2 : candB 7 2 = true := by decide +kernel

theorem candB_7_3 : candB 7 3 = true := by decide +kernel

theorem candB_8_0 : candB 8 0 = true := by decide +kernel

theorem candB_8_1 : candB 8 1 = true := by decide +kernel

theorem candB_8_2 : candB 8 2 = true := by decide +kernel

theorem candB_8_3 : candB 8 3 = true := by decide +kernel

theorem candB_9_0 : candB 9 0 = true := by decide +kernel

theorem candB_9_1 : candB 9 1 = true := by decide +kernel

theorem candB_9_2 : candB 9 2 = true := by decide +kernel

theorem candB_9_3 : candB 9 3 = true := by decide +kernel

theorem candB_10_0 : candB 10 0 = true := by decide +kernel

theorem candB_10_1 : candB 10 1 = true := by decide +kernel

theorem candB_10_2 : candB 10 2 = true := by decide +kernel

theorem candB_10_3 : candB 10 3 = true := by decide +kernel

/-- **Every size's facts at every rate.** -/
theorem candB_all (m ri : ℕ) (hm : m < ligNSizes) (hr : ri < 4) : candB m ri = true := by
  interval_cases m <;> interval_cases ri
  · exact candB_0_0
  · exact candB_0_1
  · exact candB_0_2
  · exact candB_0_3
  · exact candB_1_0
  · exact candB_1_1
  · exact candB_1_2
  · exact candB_1_3
  · exact candB_2_0
  · exact candB_2_1
  · exact candB_2_2
  · exact candB_2_3
  · exact candB_3_0
  · exact candB_3_1
  · exact candB_3_2
  · exact candB_3_3
  · exact candB_4_0
  · exact candB_4_1
  · exact candB_4_2
  · exact candB_4_3
  · exact candB_5_0
  · exact candB_5_1
  · exact candB_5_2
  · exact candB_5_3
  · exact candB_6_0
  · exact candB_6_1
  · exact candB_6_2
  · exact candB_6_3
  · exact candB_7_0
  · exact candB_7_1
  · exact candB_7_2
  · exact candB_7_3
  · exact candB_8_0
  · exact candB_8_1
  · exact candB_8_2
  · exact candB_8_3
  · exact candB_9_0
  · exact candB_9_1
  · exact candB_9_2
  · exact candB_9_3
  · exact candB_10_0
  · exact candB_10_1
  · exact candB_10_2
  · exact candB_10_3

end
end LeanVM.Guest.B1.Whir
