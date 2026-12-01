module

public import X86.Auto.ThV
public import X86.Pilot.Program
public import X86.Code.Placed

/-!
# leanXMSS's `th` at the Rust level in the program (X86/Auto)

`Hash_th_f3ef5305` by `Auto.Th.specV` of `xmssTh`: the tweak by its fields, the output `thH` of the parameter, the
tweak and the 32-byte payload, the contract as views. `xmssTh` (over the hash input's bytes) is kept for its users.
-/

namespace X86.Pilot

@[expose] public section

/-- **`lean_xmss::hash::th`** with a 32-byte payload, its contract as views over the tweak's fields. -/
theorem xmssThV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th_f3ef5305.offset) X86.Auto.Th.PreV X86.Auto.Th.PostV :=
  X86.Auto.Th.specV (xmssTh h)

end

end X86.Pilot
