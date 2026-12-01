module

public import X86.Auto.FRecPf9

/-!
# `fors_recover`: the call to `path_fold`, the step
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF nmA spNodes hintsF foldF)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

theorem rsp_sub_add (hp : PreV hs m) {x o y : Nat} (h : o + y = x) (hx : x ≤ stack + 1872) :
    rspOf m - BitVec.ofNat 64 x + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 y := by
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := (rspOf m).isLt; rw [toNat_below (by omega_only [h', hx])]; omega_only [h', h, hx,
    this]),
    toNat_below (by omega_only [h', hx]), toNat_below (by omega_only [h', h, hx])]
  omega_only [h', h, hx]

/-- **The call to `path_fold`**. -/
theorem stepPf (hp : Placed code k) (hpre : PreV hs m)
    (hpf : ∀ hs' : List Strm, Spec (Labels.label X86.Code.F.Keccak256_path_fold_ec9af614.sym) (PfF.PreV hs')
      (PfF.PostV hs'))
    {J : List (BitVec 64 × Nat)} (hJ : J1 (E0 hs m) J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st) :
    Eventually (stepX) (fun st2 => ∃ J', J1 (E0 hs m) J' ∧ ∃ g',
      At2H k (E0 hs m) 560 (allocO m 560 cW ++ J') cP (IP hs m) g' st2 ∧ g' 18 = g 18) st := by
  have hb : ((Sym.var 18).eval (cL.envAt k g st.data)).toNat < 24 := hA.p.1.1
  refine At2H.walkB hp hA hb vL (by walk_ret) ?_
  auto_leaves (fail "no ret") (fail "no cut")
    (intro st1 hl
     refine (At2H.callOJ hA hJ (allocWinE hpre) (hpf _) (σ0 := []) (res := [])
       (resM := [(0, 96, 30), (0, 104, 31)]) (clim := [(0, 0, 8), (0, 96, 128)]) (K := stack + 1312) FRecC.okPath rfl
       (by show stack + 1312 ≤ stack + 1312; omega)
       (fun st1' hm hk hso hdf hr hK0 hWm hWn hWg => pfPre hpre hA hm hr (hdf.trans hpre.df))
       (fun st1' st2 hm hfoot hq => ?_) st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h, by auto_ghosts⟩
     have hI := pfIL1 hpre hA hm
     obtain ⟨hV2, hM2, hK2⟩ := pfViews hpre hA hm hq
     have hr8 := (pfRegs hpre hA hm).2.2.2.1
     have he := hq.2.1
     rw [show PfF.hOf st1'.data = hF m from hr8] at he
     have hb0 : (cL.envAt k g st.data).regions[0]? = some (g 17, 568) := by
       show (cL.regions g)[0]? = _
       rw [Cut.regions_get]
       rfl
     have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
     have hroot := pfRootV hpre hA hm hq
     refine ⟨pfFoot hpre hA hm hq, hq.2.2.1, fun q hnq h => he.mov.kept q (fun h' => hnq
       (pfHdrJ hpre hA hm hI.1.2.1 hI.1.2.2.1 (.inr h'))) h, hq.2.2.2, ?_⟩
     have e18 : gCH [] [] [(0, 96, 30), (0, 104, 31)] cL cP (relinE [] cL.toCut cP.toCut vL.S0)
         (cL.envAt k g st.data) st2.data 18 = g 18 := by auto_ghosts
     have e30 : gCH [] [] [(0, 96, 30), (0, 104, 31)] cL cP (relinE [] cL.toCut cP.toCut vL.S0)
         (cL.envAt k g st.data) st2.data 30 = word st2.data.dmem (g 17 + BitVec.ofNat 64 96) := by
       show word st2.data.dmem ((cL.envAt k g st.data).base 0 + BitVec.ofNat 64 96) = _
       rw [Env.base_eq hb0]
     have e31 : gCH [] [] [(0, 96, 30), (0, 104, 31)] cL cP (relinE [] cL.toCut cP.toCut vL.S0)
         (cL.envAt k g st.data) st2.data 31 = word st2.data.dmem (g 17 + BitVec.ofNat 64 104) := by
       show word st2.data.dmem ((cL.envAt k g st.data).base 0 + BitVec.ofNat 64 104) = _
       rw [Env.base_eq hb0]
     unfold IP
     rw [e18, e30, e31]
     refine ⟨hI.1.1, hV2, hM2,
       roots_keep (by have := hI.1.1; omega) hI.1.2.2.2.1 (pfRoots hpre hA hm hq) (roots_nw hpre), ?_, hK2, ?_⟩
     · show st2.data.regs.get64 .r14 = _
       rw [show st2.data.regs.get64 .r14 = st1'.data.regs.get64 .r14 from hq.2.2.1 .r14 rfl]
       exact hI.1.2.2.2.2.1
     · rw [← hroot]
       unfold dgAt
       rw [hf17, fr_add hpre (o := 96) (x := 464) (by omega), fr_add hpre (o := 104) (x := 456) (by omega),
         rsp_sub_add hpre (x := 464) (o := 8) (y := 456) (by omega) (by omega)])
    (fail "no trap")

end

end

end X86.Auto.FRec
