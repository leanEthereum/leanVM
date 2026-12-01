module

public import X86.Auto.LinkS0o
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0 done: into turn 1
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

/-- **Turn 0 done**: the second turn's head. -/
theorem stepDb0 (hp : Placed code k) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hJ : J1 (E0 m) J) (hA : At2H k (E0 m) 96 (OA m ++ J) cDb0 (IDb 0 m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cH1 (IH 1 m) g st) st := by
  have he := id hA.p
  have hmo : mOf m 1 = mF m 0 := by
    rw [mF_eq]
    rfl
  refine hA.walk hp wDb0 (by walk_ret) ?_
  auto_leaves ret (fail "no return")
    cut (refine leafToH hA (σ0 := []) (B := cH1) (P' := IH 1 m) headOk1 fun st' hm hc =>
           ⟨fun q hq => ?_, ?_, fun hB => ⟨_, hJ, _, hB⟩⟩
         · rw [show cH1.hregs = [] from rfl] at hq; cases hq
         · have hd := dmem_of hm hA.wf (by decide +kernel)
           show MemEff m.dmem st'.data.dmem _ _ _
           rw [hd, hmo]
           exact he)
    call (fail "no call")

end

end X86.Auto.Link
