module

public import LeanVM.Ram.Decoder.Lib

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

ram_compile indexRC := indexR

ram_compile wordRC := @wordR

ram_compile dlRC := dlR

ram_compile tablesRC := tablesR

ram_compile stepRC := stepR

end

end LeanVM.Ram.Decoder
