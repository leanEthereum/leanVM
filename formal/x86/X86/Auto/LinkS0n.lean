module

public import X86.Auto.LinkS0m
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the chain's tail written
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem mE_nch (m : MachineData) (t : Nat) : (mE m t).nch = (mC m t).nch := by
  unfold mE lkE
  split <;> rfl

omit [AllocModel] in
theorem mE_ned (m : MachineData) (t : Nat) : (mE m t).ned = (mC m t).ned + 1 := by
  unfold mE lkE
  split <;> rfl

variable [XHostV] {k : Nat} {m : MachineData}

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 in
/-- A leaf at the join after the chain's tail: both slots given back to the outer ranges. -/
theorem leafKₜ {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hC : At2H k (E0 m) 96 (OA m ++ J) cKₜ (IK tₜ m) g st) {X1 X2 : BitVec 64}
    (hE1 : ∀ i < 8, (E0 m).dmem.get? (X1 + BitVec.ofNat 64 i) = none)
    (hE2 : ∀ i < 8, (E0 m).dmem.get? (X2 + BitVec.ofNat 64 i) = none) {cs : List (SBool × Bool)} {S S0 : SState}
    (hok : nextOkH [] cKₜ cBₜ S0 = true) (hS : S = S0)
    (hx1 : ∀ st' : MachineState, (ciS tₜ).eval (cBₜ.envAt k (edgeG [] cKₜ cBₜ S (cKₜ.envAt k g st.data)) st'.data) =
      X1)
    (hx2 : ∀ st' : MachineState, (edS tₜ).eval (cBₜ.envAt k (edgeG [] cKₜ cBₜ S (cKₜ.envAt k g st.data)) st'.data) =
      X2)
    (hP : ∀ st' : MachineState, Match (cKₜ.envAt k g st.data) S st'.data → CondsOk (cKₜ.envAt k g st.data) cs →
      IDb tₜ m (edgeG [] cKₜ cBₜ S (cKₜ.envAt k g st.data)) st'.data) :
    ∀ st', Leaf.Holds (cKₜ.envAt k g st.data) k ⟨cs, S, .at cBₜ.i⟩ st' →
      Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cDbₜ (IDb tₜ m) g st)
        st' := by
  subst hS
  refine leafToH hC hok fun st' hm hc => ⟨fun q hq => ?_, hP st' hm hc, fun hB => ?_⟩
  · rw [show cBₜ.hregs = [] from rfl] at hq
    cases hq
  have hD1 := At2H.heapToOut hB rfl (T := [(edS tₜ, .lit 8)]) (e := (ciS tₜ, .lit 8))
    (x := X1) (l := 8) rfl (by rw [hx1 st']; rfl) (by decide +kernel)
  rw [← daEqₜ] at hD1
  have hD2 := At2H.heapToOut hD1 rfl (T := []) (e := (edS tₜ, .lit 8))
    (x := X2) (l := 8) rfl (by
      show ((edS tₜ).eval (cBₜ.envAt k (edgeG [] cKₜ cBₜ S (cKₜ.envAt k g st.data)) st'.data), _) = _
      rw [hx2 st']
      rfl) (by decide +kernel)
  rw [← dbEqₜ] at hD2
  simp only [List.append_assoc] at hD2
  refine ⟨_, hJ.append ((J1.bytes fun i hi => ?_).append (J1.bytes fun i hi => ?_)), _, hD2⟩
  · exact hE1 i hi
  · exact hE2 i hi

end

end X86.Auto.Link
