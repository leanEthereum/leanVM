module

public import X86.Pilot.EmbedRunWalks

/-!
# `kernels::embed_run`'s turns 6 and 7: their output bytes against the model, 64 at a time
-/

namespace X86.Pilot.EmbedRunWalks

@[expose] public section

theorem out_6_0 : outOk 6 0 = true := by decide +kernel
theorem out_6_64 : outOk 6 64 = true := by decide +kernel
theorem out_6_128 : outOk 6 128 = true := by decide +kernel
theorem out_6_192 : outOk 6 192 = true := by decide +kernel
theorem out_7_0 : outOk 7 0 = true := by decide +kernel
theorem out_7_64 : outOk 7 64 = true := by decide +kernel
theorem out_7_128 : outOk 7 128 = true := by decide +kernel
theorem out_7_192 : outOk 7 192 = true := by decide +kernel

end

end X86.Pilot.EmbedRunWalks
