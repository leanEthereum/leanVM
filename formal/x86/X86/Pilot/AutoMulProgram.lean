module

public import X86.Auto.MulV
public import X86.Code.Placed

/-!
# `lanes::x86::mul` in the program, its contract as views (X86/Auto)
-/

namespace X86.Pilot

@[expose] public section

/-- **`stable_primitives::field::lanes::x86::mul`**: the product in RDX:RAX, no cell written, `Saved`, from the return
slot and the table as separated cells. -/
theorem mulV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.X86_mul_b93ad682.offset) Auto.MulV.PreV Auto.MulV.PostV :=
  Auto.MulV.specV (FieldMul.specX (X86.Code.F.X86_mul_b93ad682.placed h))

end

end X86.Pilot
