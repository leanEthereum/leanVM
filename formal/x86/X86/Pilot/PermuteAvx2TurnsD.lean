module

public import X86.Pilot.PermuteAvx2Walks

/-! Turns 9 to 11 of `lanes::permute::<Avx2>`, decided (`X86.Pilot.PermuteAvx2Walks`). -/

namespace X86.Pilot.PermuteAvx2

public section

theorem half1_9 : half1 9 = true := by decide +kernel
theorem half2_9 : half2 9 = true := by decide +kernel
theorem half1_10 : half1 10 = true := by decide +kernel
theorem half2_10 : half2 10 = true := by decide +kernel
theorem half1_11 : half1 11 = true := by decide +kernel
theorem half2_11 : half2 11 = true := by decide +kernel

end

end X86.Pilot.PermuteAvx2
