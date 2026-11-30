module

public import X86.Pilot.BSNzRest4
public import X86.Pilot.BSNz88
public import X86.Pilot.BSNz123

/-!
# `deferred::bytecode_sums`: the nonzero point's branch

Every step proved: `NzRest4`'s two by `nz88` (`dispatch`) and `nz123` (the XOR loop's turn). `nonzeroOk'`: the branch,
no live block ending at the top of the address space.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHost] {k D : Nat}

/-- **The nonzero point's branch**, no live block ending at the top of the address space. -/
theorem nonzeroOk' (htop : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64) : NonzeroOk k D :=
  NzRest4.nonzeroOk htop ⟨nz88, nz123⟩

end

end X86.Pilot.BS
