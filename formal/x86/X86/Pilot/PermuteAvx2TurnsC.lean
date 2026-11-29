module

public import X86.Pilot.PermuteAvx2Walks

/-! Turns 6 to 8 of `lanes::permute::<Avx2>`, decided (`X86.Pilot.PermuteAvx2Walks`). -/

namespace X86.Pilot.PermuteAvx2

public section

theorem half1_6 : half1 6 = true := by decide +kernel
theorem half2_6 : half2 6 = true := by decide +kernel
theorem half1_7 : half1 7 = true := by decide +kernel
theorem half2_7 : half2 7 = true := by decide +kernel
theorem half1_8 : half1 8 = true := by decide +kernel
theorem half2_8 : half2 8 = true := by decide +kernel

end

end X86.Pilot.PermuteAvx2
