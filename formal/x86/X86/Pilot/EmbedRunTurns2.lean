module

public import X86.Pilot.EmbedRunWalks

/-!
# `kernels::embed_run`'s turns 4 and 5: their output bytes against the model, 64 at a time
-/

namespace X86.Pilot.EmbedRunWalks

@[expose] public section

theorem out_4_0 : outOk 4 0 = true := by decide +kernel
theorem out_4_64 : outOk 4 64 = true := by decide +kernel
theorem out_4_128 : outOk 4 128 = true := by decide +kernel
theorem out_4_192 : outOk 4 192 = true := by decide +kernel
theorem out_5_0 : outOk 5 0 = true := by decide +kernel
theorem out_5_64 : outOk 5 64 = true := by decide +kernel
theorem out_5_128 : outOk 5 128 = true := by decide +kernel
theorem out_5_192 : outOk 5 192 = true := by decide +kernel

end

end X86.Pilot.EmbedRunWalks
