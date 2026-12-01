module

public import X86.Auto.LMA
public import X86.Code.Placed

/-!
# `keccak_gkr::layer::mul_add` in the program (X86/Auto)

`X86.Auto.LMA.spec` at `mul_add`'s address, `lanes::x86::mul`'s contract (`FieldMul.specX`) discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- **`stable_keccak_gkr::layer::mul_add`**: `acc[i + t] += a[i] * b[t]` for every product that lands in `acc`; only
`acc` and the 96 bytes below the return address written, the callee-saved registers kept. -/
theorem layerMulAddAuto [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Layer_mul_add_db2c0601.offset) Auto.LMA.Pre Auto.LMA.Post :=
  Auto.LMA.spec (X86.Code.F.Layer_mul_add_db2c0601.placed h)
    (Spec.at_entry (X86.Code.F.X86_mul_b93ad682.placed h) X86.Code.F.X86_mul_b93ad682.entry_at
      (FieldMul.specX (X86.Code.F.X86_mul_b93ad682.placed h)))

end

end X86.Pilot
