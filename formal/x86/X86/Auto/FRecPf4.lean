module

public import X86.Auto.FRecPf3

/-!
# `fors_recover`: the call to `path_fold`, its precondition
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF nmA spNodes hintsF foldF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **`path_fold`'s precondition at the call**, the hints holding the first `c` trees' pushes. -/
theorem pfPre (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hr : rspOf st1.data = rspOf (E0 hs m) - BitVec.ofNat 64 560) (hdf : st1.data.df = false) :
    PfF.PreV (hintsC hs m (g 18).toNat) st1.data := by
  have hI := pfIL1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hr8, hr9, hcx⟩ := pfRegs hpre hA hm
  obtain ⟨hw0, hw1, hw2⟩ := pfWords hpre hA hm
  have hz : (g 18).toNat < 24 := hI.1.1
  have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
  have hr' : rspOf st1.data = rspOf m - BitVec.ofNat 64 560 := hr
  have hrN : (rspOf st1.data).toNat = (rspOf m).toNat - 560 := by
    rw [hr']
    exact toNat_below (by omega_only [h'])
  have hpk : PfF.pkP st1.data = pkF m := by
    unfold PfF.pkP
    rw [show PfF.envOf st1.data = rspOf m - BitVec.ofNat 64 528 from hr9]
    exact hw0
  have hK := hI.1.2.2.2.2.2
  refine ⟨pfSep hpre hz hI.1.2.1 hr' hdi hsi hr8 hr9 hcx hw0 hw1 hw2, by unfold PfF.FR; omega_only [hrN, h'],
    by omega_only [hrN, h', hpre.al], hdf, ?_, ?_, ?_, hpre.nmLt, ?_⟩
  · have hn := hpre.hv.sep.nw (nmA, 13) (by simp [ro, PfF.ro])
    have hnm := hK.2 (nmA, 13) (by simp [ro, PfF.ro])
    rw [← hpre.nm]
    unfold bytesOf
    refine List.map_congr_left fun i hi => ?_
    exact congrArg (fun x => x.getD 0) (hnm _ (DispatchKit.inRange_self hn (List.mem_range.mp hi)))
  · have hrc : BytesAt m.dmem (tbl rcL) rcBytes := hpre.rcAt
    have hro' := hK.2 (tbl rcL, 192) (by simp [ro, PfF.ro])
    have hn := hpre.hv.sep.nw (tbl rcL, 192) (by simp [ro, PfF.ro])
    exact fun i hi => (hro' _ (DispatchKit.inRange_self hn (by have := KeccakF.rcBytes_length; omega))).trans (hrc i hi)
  · rw [hpk]
    exact hpre.pkLt
  · have := fit_hintsC hpre.fit m (g 18).toNat (by omega)
    rw [show 240 - 10 * (g 18).toNat = 10 + (240 - 10 * ((g 18).toNat + 1)) by omega] at this
    exact ⟨by have := this.1; omega, fun s hs' => by have := this.2 s hs'; omega⟩

end

end

end X86.Auto.FRec
