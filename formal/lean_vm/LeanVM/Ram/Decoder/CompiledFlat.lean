module

public import LeanVM.Ram.Decoder.CompiledLog

/-!
# The fast decoder compiled: the flat input and output

The decoder's input read off the flat array (`Cost/Flat/Read.lean`'s `readDecoderInput`) and its
decoding flattened (`Cost/Flat/Encode.lean`'s `flatDecoding`), a leanSPHINCS layer read by
`layerAt` (`Ram/Rules/Flat.lean`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

open LeanVM.Cost.Flat

ram_compile readDecoderInputC := readDecoderInput

ram_given layerAtC := layerAt_ramRuns

ram_compile flatDecodingC := flatDecoding

end

end LeanVM.Ram.Decoder
