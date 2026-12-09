module

public import LeanVM.Ram.Rules.Flat
public import LeanVM.Ram.Extractor.CompiledEntry
public import LeanVM.Ram.Decoder.Bytes
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog

/-!
# The fast decoder compiled: the flat input and output

The decoder's input read off the flat array (`Ram/Lang/Flat/Read.lean`'s `readDecoderInput`) and its
decoding flattened (`Ram/Lang/Flat/Encode.lean`'s `flatDecoding`), a leanSPHINCS layer read by
`layerAt` (`Ram/Rules/Flat.lean`), and the bytes of claims and signatures
(`Ram/Decoder/Bytes.lean`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

open LeanVM.Ram.Lang.Flat

-- The `KECCAK` rows' loop, by its count: the compiler would otherwise try the earlier parameters'
-- measures first.
ram_measure readRows := fun _ n _ ↦ n

ram_compile readDecoderInputC := readDecoderInput

ram_given layerAtC := layerAt_ramRuns

ram_compile flatDecodingC := flatDecoding

ram_compile bytesOntoC measure fun k _ _ ↦ k := bytesOnto

ram_compile xmssSigBytesC := xmssSigBytes

ram_compile sphincsSigBytesC := sphincsSigBytes

end

end LeanVM.Ram.Decoder
