module

public import X86.Auto.FInv
public import X86.Code.Placed

/-!
# `gf2_64x2::F128::inv` in the program (X86/Auto)

`X86.Auto.FInv.spec` at `F128::inv`'s address, `lanes::x86::mul`'s (`FieldMul.specX`) and `F64::inv`'s
(`F64Inv.spec`) contracts discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- **`<stable_primitives::field::gf2_64x2::F128>::inv`**: `F128Inv.Post` (the inverse in RDX:RAX, only the 184
bytes below the return address written, the callee-saved registers kept) from `F128Inv.Pre` and `mul`'s table. -/
theorem f128InvAuto [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Inv_26c87f07.offset) Auto.FInv.Pre F128Inv.Post :=
  Auto.FInv.spec (X86.Code.F.Inv_26c87f07.placed h)
    (Spec.at_entry (X86.Code.F.X86_mul_b93ad682.placed h) X86.Code.F.X86_mul_b93ad682.entry_at
      (FieldMul.specX (X86.Code.F.X86_mul_b93ad682.placed h)))
    (Spec.at_entry (X86.Code.F.Inv_3a9d846e.placed h) X86.Code.F.Inv_3a9d846e.entry_at
      (F64Inv.spec (X86.Code.F.Inv_3a9d846e.placed h)))

end

end X86.Pilot
