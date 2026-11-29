module

public import X86.Pilot.PermuteAvx2Walks

/-! Turns 0 to 2 of `lanes::permute::<Avx2>`, decided (`X86.Pilot.PermuteAvx2Walks`). -/

namespace X86.Pilot.PermuteAvx2

public section

theorem half1_0 : half1 0 = true := by decide +kernel
theorem half2_0 : half2 0 = true := by decide +kernel
theorem half1_1 : half1 1 = true := by decide +kernel
theorem half2_1 : half2 1 = true := by decide +kernel
theorem half1_2 : half1 2 = true := by decide +kernel
theorem half2_2 : half2 2 = true := by decide +kernel

end

end X86.Pilot.PermuteAvx2
