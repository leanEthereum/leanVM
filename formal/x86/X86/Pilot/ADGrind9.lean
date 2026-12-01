module

public import X86.Pilot.ADGrind7
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the sample and `reserve` (`step210`)
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- A byte of a fresh block is not data memory. -/
theorem fresh_in {d : DataMem} {p q : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (h : InRange p n q) : d.get? q = none := by
  have e : q = p + BitVec.ofNat 64 (q - p).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p, BitVec.sub_add_cancel]
  rw [e]
  exact hf _ h

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A byte of the window, data memory at a cut, is in neither the registry nor a fresh block. -/
theorem win_ok (hpre : Pre K Kc m) {d : DataMem} (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    {q : BitVec 64} (h1 : (W K m).toNat ≤ q.toNat) (h2 : q.toNat < (rspOf m).toNat + 8) :
    ¬InRange base size q ∧ (d.get? q).isSome := by
  obtain ⟨-, -, h3, hw, -⟩ := geo hpre
  have := hpre.stk.sp
  exact ⟨win_not_base hpre h1 h2, mapped_at (win_map hpre hk) hpre.stk.wNw h1 (by omega)⟩

omit [XHostV] [AllocModel] in
end

end

end X86.Pilot.ADGrind
