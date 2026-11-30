module

public import LeanVM.Ram.Library
public import LeanVM.Guest.DecodeR.Decode2

/-!
# The fast decoder's library, for `ram_compile`
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Cost LeanVM.Parameters LeanVM.Semantics

@[expose] public section

ram_enc LeanVM.Guest.Exec.Sym
ram_enc LeanVM.Guest.Fast.FnPre

ram_literal LeanVM.Guest.Fast.preTable

end

end LeanVM.Ram.Decoder
