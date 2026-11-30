module

public import X86.Pilot.BSNz22

/-!
# `deferred::bytecode_sums`: the nonzero branch's steps left

`NzSteps` without the steps proved (`nz22`); `NzRest.nonzeroOk`: the branch from the rest.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Deferred_bytecode_sums

@[expose] public section

variable [AllocModel] [XHost] (k D : Nat)

/-- **The nonzero branch's steps not yet proved.** -/
structure NzRest : Prop where
  s38 : Nz38 k D
  s50 : Nz50 k D
  s54 : Nz54 k D
  s68 : Nz68 k D
  s88 : Nz88 k D
  s104 : Nz104 k D
  s110 : Nz110 k D
  s113 : Nz113 k D
  s123 : Nz123 k D
  s137 : Nz137 k D
  s143 : Nz143 k D
  s150 : Nz150 k D
  s200 : Nz200 k D
  s217 : Nz217 k D
  s221 : Nz221 k D
  s235 : Nz235 k D
  s244 : Nz244 k D

variable {k D}

/-- **The nonzero branch from the steps left.** -/
theorem NzRest.nonzeroOk (h : NzRest k D) : NonzeroOk k D :=
  nonzeroOk_of ⟨nz22, h.s38, h.s50, h.s54, h.s68, h.s88, h.s104, h.s110, h.s113, h.s123, h.s137, h.s143, h.s150,
    h.s200, h.s217, h.s221, h.s235, h.s244⟩

end

end X86.Pilot.BS
