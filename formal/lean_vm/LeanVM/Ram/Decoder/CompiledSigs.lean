module

public import LeanVM.Ram.Decoder.CompiledWhir

/-!
# The fast decoder compiled: the signatures, the DA matrix, the hints

`Guest/DecodeR/Xmss.lean`, `Sphincs.lean`, `Da.lean`, `Main.lean`: a leanXMSS and a leanSPHINCS
signature off their frames (`xmssSigR`, `sphincsSigR`), the direct DA check's matrix (`dvWitR`),
the batching's hints (`aggHintsR`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

ram_compile xmssSigOfLayersC := @LeanVM.Guest.Fast.xmssSigOfLayers

ram_compile xmssSigRC := @xmssSigR

ram_compile sphincsSigRC := @sphincsSigR

ram_compile dvWitRC := @dvWitR

ram_compile aggHintsRC := @aggHintsR

end

end LeanVM.Ram.Decoder
