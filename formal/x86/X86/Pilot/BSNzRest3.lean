module

public import X86.Pilot.BSNz110

/-!
# `deferred::bytecode_sums`: the nonzero branch's steps left, past the blocks loop's entry

`NzSteps` without the steps proved (`nz22`, `nz38`, `nz50`, `nz54`, `nz68`, `nz110`); `nz38` takes `EndBelow` (the
weights' slice ends below `2^64`, which `from_iter`'s contract reads as a number). `NzRest3.nonzeroOk`: the branch.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Deferred_bytecode_sums

@[expose] public section

variable [AllocModel] [XHost] (k D : Nat)

/-- **The nonzero branch's steps not yet proved**, and `nz38`'s hypothesis. -/
structure NzRest3 : Prop where
  top : EndBelow k D
  s88 : Nz88 k D
  s104 : Nz104 k D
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
theorem NzRest3.nonzeroOk (h : NzRest3 k D) : NonzeroOk k D :=
  nonzeroOk_of ⟨nz22, nz38 h.top, nz50, nz54, nz68, h.s88, h.s104, nz110, h.s113, h.s123, h.s137, h.s143, h.s150,
    h.s200, h.s217, h.s221, h.s235, h.s244⟩

end

end X86.Pilot.BS
