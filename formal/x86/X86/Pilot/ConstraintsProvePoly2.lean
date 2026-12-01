module

public import X86.Pilot.ConstraintsProvePoly1
import all X86.Pilot.ConstraintsProveWalksP
import all X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial, `zeta_m = 0` (570 to 591)

Walk `w570`: `p(0) = claim + u` (`p(1)` is the endpoint), `field::mul` by `1 + zeta_m` (`h`'s constant); `w580`:
stored at 88 and 120, `1 + zeta_m`'s low limb at 64, `field::mul` of the quadratic coefficient by `1 + zeta_m`.
-/

namespace X86.Pilot.ConstraintsProvePoly2

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Pilot.ConstraintsProveWalksP
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi pair_x)
open X86.Pilot.ConstraintsProveAccum3 (xof_sub env0)

open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- `1 + zeta_m` from `zeta_m`'s limbs. -/
theorem eq0_pair (m : MachineData) (j : Nat) :
    pair (FieldPowers.hi (zmOf m j)) (FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1) = eq0 m j := by
  rw [← pair_lohi (eq0 m j)]
  unfold eq0
  rw [hi_xor, lo_xor, show FieldPowers.hi oneE = 0 by decide, show FieldPowers.lo oneE = BitVec.ofNat 64 1 by decide,
    BitVec.xor_comm (BitVec.ofNat 64 1)]
  congr 1
  exact BitVec.zero_xor.symm

theorem eq0_lo (m : MachineData) (j : Nat) :
    FieldPowers.lo (eq0 m j) = FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1 := by
  rw [← eq0_pair]; exact BitVec.extractLsb'_append64_lo _ _

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim3 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 96, 104), (0, 120, 128), (0, 152, 160)]

end

end

end X86.Pilot.ConstraintsProvePoly2
