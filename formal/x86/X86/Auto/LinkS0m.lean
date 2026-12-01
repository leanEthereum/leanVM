module

public import X86.Auto.LinkS0l
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the chain's tail, the slots given back
The chain's slot (a heap range already) is carved again, its tail written (`Ef.vec`), and the two slots given back
to the outer ranges.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- After the chain's tail: the turn's `link1`. -/
def mF (m : MachineData) (t : Nat) : MemW := lkF (mE m t) (iOf m t) (eOf m t)

/-- The turn done. -/
def IDb (t : Nat) (m : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d (mF m t)

/-- The chain's slot carved (35). -/
def IK (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IM t m g d ∧ g (gv t 35) = ptrAt d.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * iOf m t)

omit [AllocModel] in
theorem mF_eq (m : MachineData) : mF m 0 = (mwOf m).link1 (aOf m) (bOf m) := by
  unfold mF mE mD mC mB mA iOf eOf xOf yOf mOf
  simp only [↓reduceIte]
  rw [link1_eq]
  rfl

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 in
omit [AllocModel] in
theorem daEqₜ : cDaₜ = { cBₜ with heap := [(edS tₜ, .lit 8)], hregs := [] } := rfl

per_turn [0, 1] shift 20 in
omit [AllocModel] in
theorem dbEqₜ : cDbₜ = { cDaₜ with heap := [], hregs := [] } := rfl

end

end X86.Auto.Link
