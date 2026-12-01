module

public import X86.Auto.PE
public import X86.Code.Placed

/-!
# `multilinear::poly_eval` in the program (X86/Auto)

`X86.Auto.PE.spec` at `poly_eval`'s address, `lanes::x86::mul`'s contract (`FieldMul.specX`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- **`stable_primitives::multilinear::poly_eval`**: `poly_eval(coeffs, point)` in RDX:RAX, only the 64 bytes below
the return address written, the callee-saved registers kept. -/
theorem polyEvalAuto [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Multilinear_poly_eval_b6010970.offset) Auto.PE.Pre Auto.PE.Post :=
  Auto.PE.spec (X86.Code.F.Multilinear_poly_eval_b6010970.placed h)
    (Spec.at_entry (X86.Code.F.X86_mul_b93ad682.placed h) X86.Code.F.X86_mul_b93ad682.entry_at
      (FieldMul.specX (X86.Code.F.X86_mul_b93ad682.placed h)))

end

end X86.Pilot
