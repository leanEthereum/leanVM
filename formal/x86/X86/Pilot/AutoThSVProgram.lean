module

public import X86.Auto.ThSV
public import X86.Pilot.Program
public import X86.Code.Placed

/-!
# leanSPHINCS's `th` as views in the program (X86/Auto)

`Hash_th_f887c0e6` by `Auto.ThS.specV` of `hashTh`: the output `thS` of the seed, the address and the message, the
contract as views. `hashTh` is kept for its users.
-/

namespace X86.Pilot

@[expose] public section

/-- **`lean_sphincs::hash::th`**, its contract as views. -/
theorem sphincsThV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Hash_th_f887c0e6.offset) X86.Auto.ThS.PreV X86.Auto.ThS.PostV :=
  X86.Auto.ThS.specV (hashTh h)

end

end X86.Pilot
