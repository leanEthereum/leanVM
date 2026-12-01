module

public import X86.Pilot.ConstraintsProvePoly3
public import X86.Pilot.ConstraintsProveArpAt
import all X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial sent (591 to 618)

Walk `w591`: `h = [h_0, h_1, h_2, h_3]` written at frame 520 (`h_1 = claim + h_2 + h_3`), `add_round_poly(ps, h, 4,
false)`: the coefficients but `h_1` sent (`arp_ps`, a run of `Mv.sendAll` from the round's rest).
-/

namespace X86.Pilot.ConstraintsProvePoly4

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveAccum2 (xorB pair_lohi)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)

open X86.Pilot.StackOpenDefs (at' psOf)

@[expose] public section

/-- `h_1 = claim + h_2 + h_3` with `h_2 = x + h_3`: `x + claim`. -/
theorem h1_alg (c x q : V) : c ^^^ (x ^^^ q) ^^^ q = x ^^^ c := by
  rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm]

/-- `h`'s coefficients. -/
theorem h_vals (m : MachineData) (j : Nat) (s : RS) :
    (hOf (zetaOf m) (mOf m j) s).getD 0 0 = mulE (eq0 m j) (p01 m j s).1 ∧
    (hOf (zetaOf m) (mOf m j) s).getD 1 0 = mulE (eq0 m j) (pO m j s).1.2 ^^^ (p01 m j s).1 ^^^ (p01 m j s).2 ^^^
      s.claim ∧
    (hOf (zetaOf m) (mOf m j) s).getD 2 0 = h2Of m j s ∧ (hOf (zetaOf m) (mOf m j) s).getD 3 0 = (pO m j s).1.2 := by
  rw [hOf_eq]
  refine ⟨rfl, ?_, rfl, rfl⟩
  show s.claim ^^^ h2Of m j s ^^^ (pO m j s).1.2 = _
  unfold h2Of
  exact h1_alg _ _ _

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

def lim4 : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 552, 616)]

end

end

end X86.Pilot.ConstraintsProvePoly4
