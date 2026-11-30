module

public import X86.Pilot.DRdSpec
public import X86.Pilot.DRdS139
public import X86.Pilot.DRdS154
public import X86.Pilot.DRdS167
public import X86.Pilot.DRdS173
public import X86.Pilot.DRdS191
public import X86.Pilot.DRdS196
public import X86.Pilot.DRdS209
public import X86.Pilot.DRdS213

/-!
# `round`: every step after the sample's permutation

`rest`: the steps from `keccak_f`'s return (139) to the return, so `spec'` is the contract from the callees alone.
-/

namespace X86.Pilot.DRd

open X86
open X86.Pilot.ADCallees.RoundAD (hdrs)
open X86.Code.F.Deferred_round (code)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The steps after `keccak_f`.** -/
theorem rest {k K : Nat} (hp : Placed code k) (hcl : Calls) : Rest k K :=
  ⟨s139 hp hcl, s154 hp hcl, s167 hp hcl fun _ h => h.hG _ (by simp [hdrs]), s173 hp hcl, s191 hp hcl,
    s196 hp hcl, s209 hp hcl, s213_of hp fun _ _ _ hA => hA.out.2.2.2.2⟩

/-- **`round`'s contract** from its callees'. -/
theorem spec' {k K : Nat} (hp : Placed code k) (hcl : Calls) : Spec (Host.addrOf k) (Pre K) (Post K) :=
  spec hp hcl (rest hp hcl)

end

end

end X86.Pilot.DRd
