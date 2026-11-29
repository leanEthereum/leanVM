module

public import X86.Pilot.EmbedRunWalks

/-!
# `kernels::embed_run`'s turns 0 and 1: their output bytes against the model, 64 at a time
-/

namespace X86.Pilot.EmbedRunWalks

@[expose] public section

theorem out_0_0 : outOk 0 0 = true := by decide +kernel
theorem out_0_64 : outOk 0 64 = true := by decide +kernel
theorem out_0_128 : outOk 0 128 = true := by decide +kernel
theorem out_0_192 : outOk 0 192 = true := by decide +kernel
theorem out_1_0 : outOk 1 0 = true := by decide +kernel
theorem out_1_64 : outOk 1 64 = true := by decide +kernel
theorem out_1_128 : outOk 1 128 = true := by decide +kernel
theorem out_1_192 : outOk 1 192 = true := by decide +kernel

end

end X86.Pilot.EmbedRunWalks
