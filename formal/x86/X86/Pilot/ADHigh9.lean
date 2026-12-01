module

public import X86.Pilot.ADHigh7
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s high rounds: the loop's foot (522 to 514 or 527) and `highRoundOk`
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `RdA` through a walk that writes no memory. -/
theorem RdA.keep (hpre : Pre K Kc m) {n j : Nat} {st : MachineState} (h : RdA K m n j st) {d' : MachineData}
    {pc : Int64} (hd : d'.dmem = st.data.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    RdA K m n j ⟨d', pc⟩ := by
  refine ⟨body_lo hpre h.bd (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (by rw [hd]; exact Kept.refl _) hdf hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hd]
  · exact h.ws
  · exact h.fs
  · exact h.hp
  · exact h.ms
  · exact h.cs
  · exact h.lo
  · exact h.rw
  · exact h.wt

end

end

end X86.Pilot.ADHigh
