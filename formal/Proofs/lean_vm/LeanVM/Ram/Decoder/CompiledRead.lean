module

public import LeanVM.Ram.Decoder.CompiledTables
public import LeanVM.Guest.DecodeR.Main
public import LeanVM.Ram.Extractor.Rewrites
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledReplay
import LeanVM.Ram.Decoder.CompiledFlat

/-!
# The fast decoder compiled: the reads, the IV and the statement

`Guest/DecodeR/Read.lean`, `Main.lean`: the memory's words (`wordsFromR`), a frame's (`frR`,
`fwR`, `fwList`), the logarithms (`gLogR`, `cursorLenR`), `main`'s words (`mw`), the IV and
the statement (`decIvR`, `decStmtR`), the marks' regions (`regionsR`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Guest.DecodeR.claimRunR := fun _ _ _ _ n ↦ n
ram_measure LeanVM.Guest.DecodeR.markRunR := fun _ _ _ _ n ↦ n
ram_measure LeanVM.Guest.DecodeR.claimsR := fun _ _ _ _ ss ↦ ss.length
ram_measure LeanVM.Guest.DecodeR.leanPcsRunR := fun _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.leanPcsListR := fun _ _ _ _ ss ↦ ss.length
ram_measure LeanVM.Guest.DecodeR.wordsFromR := fun _ _ _ _ n ↦ n
ram_measure LeanVM.Guest.DecodeR.packF := fun _ _ xs ↦ xs.length
ram_measure LeanVM.Extraction.Fast.carry := fun _ _ _ _ _ _ ls ↦ ls.length

ram_compile wordsFromRC := @wordsFromR

ram_compile frRC := frR

ram_compile fwRC := @fwR

ram_compile fwListC := @fwList

ram_compile gLogRC := gLogR

ram_compile cursorLenRC := cursorLenR

ram_compile mwC := @mw

ram_compile decIvRC := @decIvR

ram_compile decStmtRC := @decStmtR

ram_compile regionsRC := @regionsR

end

end LeanVM.Ram.Decoder
