module

public import LeanVM.Ram.Decoder.CompiledWhir
public import LeanVM.Ram.Decoder.CompiledFlat
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledReplay

/-!
# The fast decoder compiled: the signatures, the DA matrix, the hints

`Guest/DecodeR/Xmss.lean`, `Sphincs.lean`, `Da.lean`, `Main.lean`: a leanXMSS and a leanSPHINCS
signature off their frames (`xmssSigR`, `sphincsSigR`), the direct DA check's matrix (`dvWitR`),
the batching's hints (`aggHintsR`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Guest.DecodeR.wotsStartsFrom := fun _ _ _ _ _ _ _ n ↦ n
ram_measure LeanVM.Guest.DecodeR.wotsLogs := fun _ _ xs ↦ xs.length
ram_measure LeanVM.Guest.DecodeR.sibsFrom := fun _ _ _ _ _ _ _ _ n ↦ n
ram_measure LeanVM.Guest.DecodeR.fwSitesFrom := fun _ _ _ _ _ _ n ↦ n
ram_measure dvRowR := fun _ _ _ _ _ _ _ _ n ↦ n
ram_measure dvRowsR := fun _ _ _ _ _ _ _ n ↦ n

ram_compile xmssSigRC := @xmssSigR

ram_compile sphincsSigRC := @sphincsSigR

ram_compile dvWitRC := @dvWitR

ram_compile aggHintsRC := @aggHintsR

end

end LeanVM.Ram.Decoder
