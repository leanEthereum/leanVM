module

public import X86.Auto.ARPInv
public import X86.Auto.GrindZ

/-!
# `add_round_poly`: the tail call of `grind(0)`

`outRetV`: the tail call's return is the function's, `grind`'s contract as views (`GrindZ.PreV`/`PostV`): its stack
cell from the state's views at the jump, its writes below the return slot (`psLeaf`).
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf eqOf t0 doneL fixOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {m : MachineData}

/-- The function's return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- **The tail call of `grind(0)`**: its return is the function's. -/
theorem outRetV (hgr : Spec (Labels.label RoundPoly.grL) GrindZ.PreV GrindZ.PostV) (hv : PreV m)
    {st : MachineState} (hpc : st.pc = Labels.label RoundPoly.grL) (hsp : rspOf st.data = rspOf m)
    (hsi : reg st.data .rsi = 0) (hcs : ∀ r, calleeSaved r = true → reg st.data r = reg m r)
    (hdf : st.data.df = m.df) (h : Ps m (doneL m (nOf m)) st.data.dmem) : Eventually stepX (Ret m) st := by
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc hsp hsi hcs hdf h
  subst hpc
  obtain ⟨hW, h0, -⟩ := geoV hv
  have hS : (GrindZ.S d).toNat = (rspOf m).toNat - 648 := by
    unfold GrindZ.S
    rw [hsp]
    exact toNat_below (by omega_only [h0])
  have hgp : GrindZ.PreV d := by
    refine ⟨h.1.sepO.sub (I := [0]) (J := []) (by decide) (.cons ⟨_, rfl, ?_⟩ .nil) .nil (by decide),
      by rw [hsp]; omega_only [h0], by rw [hsi]; rfl⟩
    show Within (GrindZ.S d) 656 (W 648 m) (stack + 656)
    unfold Within
    omega_only [hS, hW, h0]
  refine (hgr d hgp).mono fun st ⟨hpc, hsp2, hq⟩ => ?_
  have hc : Wi (GrindZ.S d, 648) (W 648 m, stack + 648) := by
    show Within (GrindZ.S d) 648 (W 648 m) (stack + 648)
    unfold Within
    omega_only [hS, hW, h0]
  have h2 := psLeaf hv h hc hq.same hq.saved.2.1
  refine ⟨hpc.trans ?_, by rw [hsp2, hsp], ⟨h2.1.ps, h2.2, fun r hr => (hq.saved.1 r hr).trans (hcs r hr),
    hq.saved.2.2.trans hdf⟩⟩
  show Int64.ofBitVec (word d.dmem (rspOf d)) = Int64.ofBitVec (word m.dmem (rspOf m))
  rw [hsp, retKeep hv h]

end

end

end X86.Auto.ARP
