module

public import X86.Pilot.ConstraintsProvePoly6
import all X86.Pilot.ConstraintsProveWalksV
public meta import X86.Code.F.Constraints_prove_cc680035
public meta import X86.Sym

/-!
# `constraints::prove`: the binds' head (642 to 656) and the round polynomial step (`PolyOk`)

Walk `w642`: the no-airs leaf (742) refuted by `nA > 0`; at 656 `r`'s low limb at 16, `1 + zeta_m + r` at 64 and 24
(`1`'s high limb zero), `r`'s splat at 736, the tables' cursor in R13 and `72 nA` in RBX: `C656` at table 0.
`polyOk`: 520 to 656 (`toQ`, `from537` or `from570`, `from591`, `from618`, `from634`).
-/

namespace X86.Pilot.ConstraintsProvePoly7

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Code.F.Constraints_prove_cc680035
open X86.Pilot.ConstraintsProveWalksV
open X86.Pilot.ConstraintsProvePoly6
open X86.Pilot.ConstraintsProveAccum2 (xorB)
open X86.Pilot.ConstraintsProveAccum3 (env0)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProvePoly5 (A634)




open X86.Pilot.ConstraintsProveMax (eqN)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

end

end

end X86.Pilot.ConstraintsProvePoly7
