module

public import LeanVM.Ram.Decoder.CompiledLog

/-!
# The fast decoder compiled: the flat input and output

The decoder's input read off the flat array (`Ram/Lang/Flat/Read.lean`'s `readDecoderInput`) and its
decoding flattened (`Ram/Lang/Flat/Encode.lean`'s `flatDecoding`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

open LeanVM.Ram.Lang.Flat

ram_compile readDecoderInputC := readDecoderInput

ram_compile flatDecodingC := flatDecoding

end

end LeanVM.Ram.Decoder
