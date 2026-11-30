module

public import X86.Pilot.BSNzRest3
public import X86.Pilot.BSNzTop
public import X86.Pilot.BSNz104
public import X86.Pilot.BSNz113
public import X86.Pilot.BSNz137
public import X86.Pilot.BSNz143
public import X86.Pilot.BSNz150
public import X86.Pilot.BSNz200
public import X86.Pilot.BSNz221
public import X86.Pilot.BSNz235
public import X86.Pilot.BSNz244

/-!
# `deferred::bytecode_sums`: the nonzero branch's steps left, past the result's steps

`NzRest3` without the steps proved since (`nz104`, `nz113`, `nz137`, `nz143`, `nz150`, `nz200`, `nz217`, `nz221`,
`nz235`, `nz244`) and with `EndBelow` from the allocator's top bound (`endBelow`). `NzRest4.nonzeroOk`: the branch.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Deferred_bytecode_sums

@[expose] public section

variable [AllocModel] [XHost] (k D : Nat)

/-- **The nonzero branch's steps not yet proved**: `dispatch` of the blocks, the XOR loop's turn. -/
structure NzRest4 : Prop where
  s88 : Nz88 k D
  s123 : Nz123 k D

variable {k D}

/-- **The nonzero branch from the steps left**, no live block ending at the top of the address space. -/
theorem NzRest4.nonzeroOk (htop : ∀ d p n, live d p = some n → p.toNat + n < 2 ^ 64) (h : NzRest4 k D) :
    NonzeroOk k D :=
  NzRest3.nonzeroOk ⟨endBelow htop, h.s88, nz104, nz113, h.s123, nz137, nz143, nz150, nz200, nz217, nz221, nz235,
    nz244⟩

end

end X86.Pilot.BS
