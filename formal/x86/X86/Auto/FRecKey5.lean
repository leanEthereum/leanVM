module

public import X86.Auto.FRecKey4

/-!
# `fors_recover`: back from the key's `th`

The output the key, the views and the move holding the 240 pushes, the output among the written cells.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **After the key**: the output, the hints' views and the move since the entry. -/
def IK (hs : List Strm) (m : MachineData) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  dgAt d.dmem (outF m) = keyF m ∧ HintsV d.dmem (own m) (ro m) (hF m) (hintsC hs m 24) ∧
    HintsMov m.dmem d.dmem (hF m) hs (base, 0) (Fw m ++ [(outF m, 16)]) (hintsC hs m 24)

/-- **Back from the key's `th`**: the views and the move. -/
theorem keyViews (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    (hm : Match (cP.envAt k g st.data) vP.S1 st1.data) (hc23 : (g 18).toNat = 23)
    (hq : HashTh.Post st1.data st2.data) :
    HintsV st2.data.dmem (own m) (ro m) (hF m) (hintsC hs m 24) ∧
      HintsMov m.dmem st2.data.dmem (hF m) hs (base, 0) (Fw m ++ [(outF m, 16)]) (hintsC hs m 24) := by
  obtain ⟨hV, hM, hK, -⟩ := keyInv hpre hA hm hc23
  obtain ⟨hdi, hsi, hdx, hcx, hr8⟩ := keyRegs hpre hA hm
  have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall cP.toCut vP.S1 560 = true)
  have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 560 := hrsp0
  have hout : HashTh.outOf st1.data = outF m := hdi
  have hWF := thF_wi hpre hrsp
  have hFc : All2 (WIn (own m)) [0, 2] [(HashTh.F st1.data, 1088), (HashTh.outOf st1.data, 16)] :=
    .cons ⟨_, rfl, hWF⟩ (.cons ⟨_, rfl, by rw [hout]; exact wi_refl _⟩ .nil)
  have hso' : SameOutside st1.data.dmem st2.data.dmem fun a =>
      ∃ c ∈ [(HashTh.F st1.data, 1088), (HashTh.outOf st1.data, 16)], In c a :=
    hq.2.2.1.mono fun a h => by
      rcases h with h | h
      · exact ⟨(HashTh.outOf st1.data, 16), List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
      · exact ⟨(HashTh.F st1.data, 1088), List.mem_cons_self .., h⟩
  have hM1 : HintsMov m.dmem st1.data.dmem (hF m) hs (base, 0) (Fw m ++ [(outF m, 16)]) (hintsC hs m 24) :=
    hM.mono fun a ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩
  obtain ⟨hV2, hM2, -, -, -⟩ := PfF.HintsV.leafM hV hM1 hFc hso' hq.2.2.2.2.1 (iH := 1) rfl (by decide)
    (fun a ⟨c, hc, h⟩ => .inl (by
      rcases List.mem_cons.mp hc with rfl | hc
      · refine (fw_in hpre ?_ a h).elim fun c' ⟨hc', h'⟩ => ⟨c', List.mem_append_left _ hc', h'⟩
        rw [thF_eq hpre hrsp]
        exact stk_wi hpre (o := stack + 224) (l := 1088) (by omega) (by decide)
      · rw [List.mem_singleton.mp hc, hout] at h
        exact ⟨(outF m, 16), List.mem_append_right _ (List.mem_singleton_self _), h⟩))
  exact ⟨hV2, hM2⟩

/-- **Back from the key's `th`**: the output is the key. -/
theorem keyDg (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cP (IP hs m) g st)
    (hm : Match (cP.envAt k g st.data) vP.S1 st1.data) (hc23 : (g 18).toNat = 23)
    (hq : HashTh.Post st1.data st2.data) : dgAt st2.data.dmem (outF m) = keyF m := by
  obtain ⟨hV, hM, hK, hroots⟩ := keyInv hpre hA hm hc23
  obtain ⟨hdi, hsi, hdx, hcx, hr8⟩ := keyRegs hpre hA hm
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hpost := (ThS.postV hq).1
  have hpk : bytesOf st1.data.dmem (HashTh.pkOf st1.data) 16 = pkB m := by
    rw [show HashTh.pkOf st1.data = pkF m from hsi]
    unfold bytesOf pkB
    refine List.map_congr_left fun i hi => ?_
    exact congrArg (fun x => x.getD 0) (hK.1 3 (pkF m, 16) rfl (by decide) _ (in_off _ (List.mem_range.mp hi)))
  have hadr : bytesOf st1.data.dmem (HashTh.adOf st1.data) 32 =
      X86.Pilot.NewCall0SModel.adrs 0 (idxF m / 256) 4 (idxF m % 256) 0 0 := by
    rw [show HashTh.adOf st1.data = g 17 + BitVec.ofNat 64 32 by
      rw [hf17, fr_add hpre (o := 32) (x := 528) (by omega)]; exact hdx]
    exact keyAdr hA hm
  have hmsg : bytesOf st1.data.dmem (HashTh.msOf st1.data) (HashTh.mlOf st1.data) =
      (List.range 24).flatMap fun c => dgB (rootF m c) := by
    have hml : HashTh.mlOf st1.data = 16 * 24 := congrArg BitVec.toNat hr8
    have hn := hpre.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
    have hmap : Mapped st1.data.dmem (rootA m) (16 * 24) := by
      have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
      refine mapped_sub (hV.sep.map (W FRF m, stack + FRF + 8) (by simp [own])) hn ?_ ?_
      · have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
        have e2 : (rootA m).toNat = (rspOf m).toNat - 432 := toNat_below (by omega_only [h'])
        show (W FRF m).toNat ≤ (rootA m).toNat
        omega_only [e1, e2, h']
      · have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
        have e2 : (rootA m).toNat = (rspOf m).toNat - 432 := toNat_below (by omega_only [h'])
        show (rootA m).toNat + 16 * 24 ≤ (W FRF m).toNat + (stack + 1872 + 8)
        omega_only [e1, e2, h']
    rw [hml, show HashTh.msOf st1.data = rootA m from hcx]
    exact bytes_flat st1.data.dmem (rootA m) (rootF m) 24 hmap hroots
  rw [show HashTh.outOf st1.data = outF m from hdi, hpk, hadr, hmsg] at hpost
  exact hpost

end

end

end X86.Auto.FRec
