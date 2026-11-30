module

public import Guest.Cost.Decoder.CompiledLog

/-!
# The fast decoder compiled: the flat input and output

The decoder's input read off the flat array (`Snark/Cost/Lang/Flat/Read.lean`'s `readDecoderInput`) and its
decoding flattened (`Snark/Cost/Lang/Flat/Encode.lean`'s `flatDecoding`), a leanSPHINCS layer read by
`layerAt` (`Snark/Cost/Rules/Flat.lean`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

open LeanVM.Ram.Lang.Flat

ram_compile readDecoderInputC := readDecoderInput

ram_given layerAtC := layerAt_ramRuns

ram_compile flatDecodingC := flatDecoding

end

end LeanVM.Ram.Decoder
