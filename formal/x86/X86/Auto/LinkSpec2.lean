module

public import X86.Auto.LinkSpec

/-!
# `Mem::link` by autoproof: the contract
Each turn from its head to its end (`turn0`, `turn1`), then both from the entry to the return (`spec`): `Mem::link`'s
contract `Link.Pre`/`Link.Post`, whose callees' contracts (`Mem::at`, `get_or_insert`, `grow_one`) are hypotheses.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

/-- A cut reached: its views over some outer ranges. -/
def Reach (k : Nat) (m : MachineData) (c : Cut2H) (I : (Nat → BitVec 64) → MachineData → Prop) :
    MachineState → Prop :=
  fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) c I g st

/-- **Turn 0 from `get_or_insert` to the chain's `Mem`**: the cut `cT0`. -/
theorem reachT0 (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {st : MachineState}
    (h : Reach k m cG0 (IG 0 m) st) : Eventually (stepX) (Reach k m cT0 (IF 0 m)) st := by
  obtain ⟨J, hJ, g, hA⟩ := h
  refine (stepG0 hp hpre hgr hJ hA).bind fun _ h => ?_
  rcases h with hT | hS | hR
  · exact .done _ hT
  · obtain ⟨J, hJ, g, hA⟩ := hS
    exact stepS0 hp hpre hJ hA
  · obtain ⟨J, hJ, g, hA⟩ := hR
    refine (stepR0 hp hpre hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
    exact stepS0 hp hpre hJ hA

/-- **Turn 0 from the edges' room to the chain's `Mem`**: the cut `cM0`. -/
theorem reachM0 (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {st : MachineState}
    (h : Reach k m cT0 (IF 0 m) st) : Eventually (stepX) (Reach k m cM0 (IM 0 m)) st := by
  obtain ⟨J, hJ, g, hA⟩ := h
  refine (stepT0 hp hpre hgr hJ hA).bind fun s h => ?_
  have hE : Eventually (stepX) (Reach k m cE0 (IE 0 m)) s := by
    rcases h with hE | hRe
    · exact .done _ hE
    · obtain ⟨J, hJ, g, hA⟩ := hRe
      exact stepRe0 hp hpre hJ hA
  refine hE.bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepE0 hp hpre hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepI0 hp hpre hJ hA).bind fun _ h => ?_
  rcases h with hM | hL
  · exact .done _ hM
  · obtain ⟨J, hJ, g, hA⟩ := hL
    obtain ⟨J, hJ, g, hC⟩ := carveL0 hpre hJ hA
    refine (stepL0 hp hpre hJ hC).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
    exact .done _ ⟨J, hJ, g, hA⟩

/-- **Turn 0**: from its head to its end, `Mem::at`, `get_or_insert` and `grow_one` by their contracts. -/
theorem turn0 (hp : Placed code k) (hpre : Pre m) (hat : AtSpec) (hgoi : GoiSpec) (hgr : GrowPSpec)
    {st : MachineState} (h : Reach k m cH0 (IH 0 m) st) : Eventually (stepX) (Reach k m cDb0 (IDb 0 m)) st := by
  obtain ⟨J, hJ, g, hA⟩ := h
  refine (stepH0 hp hpre hat hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepA0 hp hpre hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepD0 hp hpre hgoi hJ hA).bind fun _ h => ?_
  refine (reachT0 hp hpre hgr h).bind fun _ h => ?_
  refine (reachM0 hp hpre hgr h).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  exact stepM0 hp hpre hJ hA

/-- **Turn 0 from `get_or_insert` to the chain's `Mem`**: the cut `cT1`. -/
theorem reachT1 (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {st : MachineState}
    (h : Reach k m cG1 (IG 1 m) st) : Eventually (stepX) (Reach k m cT1 (IF 1 m)) st := by
  obtain ⟨J, hJ, g, hA⟩ := h
  refine (stepG1 hp hpre hgr hJ hA).bind fun _ h => ?_
  rcases h with hT | hS | hR
  · exact .done _ hT
  · obtain ⟨J, hJ, g, hA⟩ := hS
    exact stepS1 hp hpre hJ hA
  · obtain ⟨J, hJ, g, hA⟩ := hR
    refine (stepR1 hp hpre hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
    exact stepS1 hp hpre hJ hA

/-- **Turn 0 from the edges' room to the chain's `Mem`**: the cut `cM1`. -/
theorem reachM1 (hp : Placed code k) (hpre : Pre m) (hgr : GrowPSpec) {st : MachineState}
    (h : Reach k m cT1 (IF 1 m) st) : Eventually (stepX) (Reach k m cM1 (IM 1 m)) st := by
  obtain ⟨J, hJ, g, hA⟩ := h
  refine (stepT1 hp hpre hgr hJ hA).bind fun s h => ?_
  have hE : Eventually (stepX) (Reach k m cE1 (IE 1 m)) s := by
    rcases h with hE | hRe
    · exact .done _ hE
    · obtain ⟨J, hJ, g, hA⟩ := hRe
      exact stepRe1 hp hpre hJ hA
  refine hE.bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepE1 hp hpre hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepI1 hp hpre hJ hA).bind fun _ h => ?_
  rcases h with hM | hL
  · exact .done _ hM
  · obtain ⟨J, hJ, g, hA⟩ := hL
    obtain ⟨J, hJ, g, hC⟩ := carveL1 hpre hJ hA
    refine (stepL1 hp hpre hJ hC).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
    exact .done _ ⟨J, hJ, g, hA⟩

/-- **Turn 0**: from its head to its end, `Mem::at`, `get_or_insert` and `grow_one` by their contracts. -/
theorem turn1 (hp : Placed code k) (hpre : Pre m) (hat : AtSpec) (hgoi : GoiSpec) (hgr : GrowPSpec)
    {st : MachineState} (h : Reach k m cH1 (IH 1 m) st) : Eventually (stepX) (Reach k m cDb1 (IDb 1 m)) st := by
  obtain ⟨J, hJ, g, hA⟩ := h
  refine (stepH1 hp hpre hat hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepA1 hp hpre hJ hA).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  refine (stepD1 hp hpre hgoi hJ hA).bind fun _ h => ?_
  refine (reachT1 hp hpre hgr h).bind fun _ h => ?_
  refine (reachM1 hp hpre hgr h).bind fun _ ⟨J, hJ, g, hA⟩ => ?_
  exact stepM1 hp hpre hJ hA

/-- **`Mem::link`'s contract**: both turns, then the return. -/
theorem spec (hp : Placed code k) (hat : AtSpec) (hgoi : GoiSpec) (hgr : GrowPSpec) :
    Spec (Host.addrOf k) Pre Post := fun _ hpre =>
  (entry hp hpre).bind fun _ h =>
  (turn0 hp hpre hat hgoi hgr h).bind fun _ ⟨_, hJ, _, hA⟩ =>
  (stepDb0 hp hJ hA).bind fun _ h =>
  (turn1 hp hpre hat hgoi hgr h).bind fun _ ⟨_, _, _, hA⟩ =>
  stepDb1 hp hpre hA

end

end X86.Auto.Link
