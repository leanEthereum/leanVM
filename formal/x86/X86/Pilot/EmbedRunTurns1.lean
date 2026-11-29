module

public import X86.Pilot.EmbedRunWalks

/-!
# `kernels::embed_run`'s turns 2 and 3: their output bytes against the model, 64 at a time
-/

namespace X86.Pilot.EmbedRunWalks

@[expose] public section

theorem out_2_0 : outOk 2 0 = true := by decide +kernel
theorem out_2_64 : outOk 2 64 = true := by decide +kernel
theorem out_2_128 : outOk 2 128 = true := by decide +kernel
theorem out_2_192 : outOk 2 192 = true := by decide +kernel
theorem out_3_0 : outOk 3 0 = true := by decide +kernel
theorem out_3_64 : outOk 3 64 = true := by decide +kernel
theorem out_3_128 : outOk 3 128 = true := by decide +kernel
theorem out_3_192 : outOk 3 192 = true := by decide +kernel

end

end X86.Pilot.EmbedRunWalks
