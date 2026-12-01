module

public import LeanVM.Ram.LangGuest
public import LeanVM.Ram.Decoder.CompiledReplay

/-!
# The fast decoder compiled: the reads, the IV and the statement

`Guest/DecodeR/Read.lean`, `Main.lean`: the memory's words (`wordsFromR`), a frame's (`frR`,
`fwR`, `fwList`), the logarithms (`gLogR`, `cursorLenR`), `main`'s words (`mw`), the IV and
the statement (`decIvR`, `decStmtR`), the coverage table's regions (`regionsR`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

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
