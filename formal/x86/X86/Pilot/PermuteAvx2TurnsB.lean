module

public import X86.Pilot.PermuteAvx2Walks

/-! Turns 3 to 5 of `lanes::permute::<Avx2>`, decided (`X86.Pilot.PermuteAvx2Walks`). -/

namespace X86.Pilot.PermuteAvx2

public section

theorem half1_3 : half1 3 = true := by decide +kernel
theorem half2_3 : half2 3 = true := by decide +kernel
theorem half1_4 : half1 4 = true := by decide +kernel
theorem half2_4 : half2 4 = true := by decide +kernel
theorem half1_5 : half1 5 = true := by decide +kernel
theorem half2_5 : half2 5 = true := by decide +kernel

end

end X86.Pilot.PermuteAvx2
