module

public import X86.Auto.ARPDefs
public import X86.Auto.GrindZ
public import X86.Pilot.RoundPolySteps

/-!
# `add_round_poly`: the tail call of `grind(0)`

`outRetV`: the tail call's return is the function's, `grind`'s contract as views (`GrindZ.PreV`/`PostV`) from the
classic transcript `Tr` at the jump: the stack's 656 bytes (the return slot included) data memory, apart from the
registry.
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf lenM capM ptrM blkM eqOf t0 Tr doneL fixOf geo)

@[expose] public section

section
variable [XHost] [AllocModel] {m : MachineData}

/-- The return address word is kept through `Tr`. -/
theorem retWord (hcl : RoundPoly.Pre m) {d : DataMem} {ds : List (List (BitVec 64))} (htr : Tr m d ds) :
    word d (rspOf m) = word m.dmem (rspOf m) := by
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := geo hcl
  refine htr.fr.word fun i hi h => ?_
  have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i :=
    RoundPoly.add_nat (by omega_only [w0, hW, h0, hi])
  rcases h with h | h | h | h | h
  · have hsn := hcl.sN
    unfold NoWrap at hsn
    have e24 : (selfOf m + BitVec.ofNat 64 24).toNat = (selfOf m).toNat + 24 := RoundPoly.add_nat (by omega_only [hsn])
    rw [inRange_iff (by rw [e24]; omega_only [hsn]), e24, e] at h
    omega_only [h, sW, hW, h0, hi]
  · by_cases hc : capM m = 0
    · unfold blkM blkAt at h
      have : capAt m.dmem (vOf m) = 0 := hc
      simp only [this, ↓reduceIte] at h
      unfold InRange at h
      omega
    · have := hcl.bW hc
      unfold Apart ptrM capM at this
      obtain ⟨-, -, -, o4, -, -⟩ := hcl.vec.own hc
      unfold blkM blkAt ptrM at h
      simp only [show capAt m.dmem (vOf m) ≠ 0 from hc, ↓reduceIte] at h
      rw [inRange_iff o4, e] at h
      omega_only [h, this, hW, h0, hi]
  · rw [inRange_iff b0, e] at h
    omega_only [h, wG, hW, h0, hi, w0]
  · rw [inRange_iff (by omega_only [w0, hW, h0]), e] at h
    omega_only [h, hW, h0, hi]
  · have := hcl.stk.wMap (i + (stack + 648)) (by omega_only [hi])
    have e2 : W 648 m + BitVec.ofNat 64 (i + (stack + 648)) = rspOf m + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [RoundPoly.add_nat (by omega_only [w0, hW, h0, hi]), e]
      omega_only [hW, h0]
    rw [e2] at this
    rw [h] at this
    cases this

/-- The function's return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- **The tail call of `grind(0)`**: its return is the function's. -/
theorem outRetV (hgr : Spec (Labels.label RoundPoly.grL) GrindZ.PreV GrindZ.PostV) (hcl : RoundPoly.Pre m)
    {d : MachineData} (hsp : rspOf d = rspOf m) (hsi : reg d .rsi = 0)
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r)
    (hret : word d.dmem (rspOf m) = word m.dmem (rspOf m)) (hdf : d.df = m.df)
    (htr : Tr m d.dmem (doneL m (nOf m))) :
    Eventually stepX (Ret m) ⟨d, Labels.label RoundPoly.grL⟩ := by
  obtain ⟨hW, h0, w0, wG, -⟩ := geo hcl
  have hS : (GrindZ.S d).toNat = (rspOf m).toNat - 648 := by
    unfold GrindZ.S
    rw [hsp]
    exact toNat_below (by omega_only [h0])
  have hn : NoWrap (GrindZ.S d) 656 := by unfold NoWrap; omega_only [hS, h0, hW, w0]
  have hgp : GrindZ.PreV d := by
    refine ⟨⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, List.pairwise_singleton _ _,
      fun _ _ _ hy => nomatch hy⟩,
      by rw [hsp]; omega_only [h0], by rw [hsi]; rfl⟩
    all_goals simp only [GrindZ.own, List.append_nil, List.mem_singleton] at hc
    all_goals subst hc
    · intro j hj
      have e : (GrindZ.S d + BitVec.ofNat 64 j).toNat = (GrindZ.S d).toNat + j :=
        RoundPoly.add_nat (by omega_only [hS, h0, hW, w0, hj])
      obtain ⟨hs, hp⟩ := RoundPoly.inW hcl (q := GrindZ.S d + BitVec.ofNat 64 j) (by omega_only [e, hS, h0, hW])
        (by omega_only [e, hS, h0, hW, hj])
      exact htr.ko _ hp hs
    · exact hn
    · unfold Apart
      omega_only [wG, hS, hW, h0]
  refine (hgr d hgp).mono fun st h => ?_
  obtain ⟨hpc, hsp2, hq⟩ := h
  refine ⟨hpc.trans ?_, by rw [hsp2, hsp], ?_⟩
  · show Int64.ofBitVec (word d.dmem (rspOf d)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hsp, hret]
  · have hfr : SameOutside d.dmem st.data.dmem (InRange (GrindZ.S d) 648) :=
      hq.same.mono fun a ⟨c, hc, h⟩ => by rw [List.mem_singleton.mp hc] at h; exact h
    have htr2 := RoundPoly.trKeep hcl htr (a := GrindZ.S d) (len := 648) (by omega_only [hS, hW, h0])
      (by omega_only [hS, h0]) hfr hq.saved.2.1
    exact RoundPoly.post_of htr2 (fun r hr => (hq.saved.1 r hr).trans (hcs r hr)) (hq.saved.2.2.trans hdf)

end

end

end X86.Auto.ARP
