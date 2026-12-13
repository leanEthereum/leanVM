module

public import Zkvm.Cost.Rules.Flat
public import Zkvm.Cost.Extractor.CompiledEntry
public import Guest.Cost.Decoder.Bytes
import Cost.Compiler
import Guest.Cost.Decoder.CompiledLog

/-!
# The fast decoder compiled: the flat input and output

The decoder's input read off the flat array (`Cost/Lang/Flat/Read.lean`'s `readDecoderInput`) and its
decoding flattened (`Cost/Lang/Flat/Encode.lean`'s `flatDecoding`), and the bytes of claims and
leanXMSS signatures (`Cost/Decoder/Bytes.lean`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

open LeanVM.Ram.Lang.Flat

ram_compile readDecoderInputC := readDecoderInput

ram_compile flatDecodingC := flatDecoding

ram_compile bytesOntoC measure fun k _ _ ↦ k := bytesOnto

ram_compile xmssSigBytesC := xmssSigBytes

end

end LeanVM.Ram.Decoder
