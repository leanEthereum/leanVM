module

public import LeanVM.Cost.DecoderSpec
public import LeanVM.Machine.Simulate

/-!
# The translated guest decoder program: covered, and its size, by evaluation

A firewall, as `Cost/DecoderSize.lean`: the kernel evaluations over the compiled guest decoder, in
a module of their own. The translation covers it (`decoderProgram_supported`), and its
translation's size is the program's, what its bodies' translations add and the helpers' and
dispatchers' (`size_translate`); the frame cells' packed literal keeps its size.
-/

namespace LeanVM.Machine

open LeanVM.Cost

public section

theorem decoderProgram_supported : Supported compiledGuestWitnessDecoder := by
  unfold Supported; decide +kernel

theorem decoderProgram_extraSize :
    (compiledGuestWitnessDecoder.toList.map extraSize).sum = 1436 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem decoderProgram_dispatchSize :
    ((Layout.ofProgram compiledGuestWitnessDecoder).arities.map fun n ↦
      (applyBody (Layout.ofProgram compiledGuestWitnessDecoder).keys n).size).sum = 1957 := by
  decide +kernel

/-- **The translated guest decoder's size**: at most `240393`. -/
theorem translate_decoderProgram_size_le : (translate compiledGuestWitnessDecoder).size ≤ 240393 := by
  have h := size_translate compiledGuestWitnessDecoder
  have h1 := decoderProgram_extraSize
  have h2 := decoderProgram_dispatchSize
  have h3 := decoderProgram_size_le
  unfold decoderSizeBound at h3
  omega

/-- **The guest decoder's program**: the compiled guest decoder, translated. -/
@[expose] def guestWitnessDecoderProgram : Program := translate compiledGuestWitnessDecoder

/-- **The program's size is within `guestWitnessDecoderSizeBound`.** -/
theorem guestWitnessDecoderProgram_size_le :
    guestWitnessDecoderProgram.size ≤ LeanVM.Node.guestWitnessDecoderSizeBound :=
  translate_decoderProgram_size_le.trans (by decide)

end

end LeanVM.Machine
