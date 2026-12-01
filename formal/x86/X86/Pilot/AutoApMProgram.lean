module

public import X86.Auto.ApMSpec
public import X86.Pilot.Program

/-!
# `ring_switch::apply_map` in the program (X86/Auto)

`Ring_switch_apply_map_4f483979`, its contract as views (`Auto.ApM.PreV`/`PostV`): `Phi(Psi(value))` for the sixteen
challenges; `field::mul` and `[u128; 2]::try_map` by their program theorems.
-/

namespace X86.Pilot

@[expose] public section

/-- **`ring_switch::apply_map`**, its contract as views. -/
theorem applyMapV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Ring_switch_apply_map_4f483979.offset) Auto.ApM.PreV Auto.ApM.PostV :=
  Auto.ApM.spec (X86.Code.F.Ring_switch_apply_map_4f483979.placed h)
    (Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h))
    (Spec.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMap h))

end

end X86.Pilot
