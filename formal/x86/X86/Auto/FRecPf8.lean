module

public import X86.Auto.FRecPf7

/-!
# `fors_recover`: back from `path_fold`, the roots array and the root
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF nmA spNodes hintsF foldF)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **The roots array kept by `path_fold`**: its writes (the window, the leaf's block, the output,
  the hints) miss it. -/
theorem pfRoots (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hq : PfF.PostV (hintsC hs m (g 18).toNat) st1.data st2.data) :
    SameOn st1.data.dmem st2.data.dmem (rootA m, 384) := by
  have hI := pfIL1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hr8, hr9, hcx⟩ := pfRegs hpre hA hm
  have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall cL.toCut vL.S0 560 = true)
  have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 560 := hrsp0
  have hV1 := hI.1.2.1
  obtain ⟨hq0, he, hq2, hq3⟩ := hq
  rw [show PfF.hOf st1.data = hF m from hr8] at he
  have hn := hpre.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
  intro a ha
  have hin : In (W FRF m, stack + FRF + 8) a := by
    have hr := roots_nw hpre
    have h2 : InRange (rootA m) 384 a := ha
    rw [inRange_iff hr] at h2
    have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
    have e2 : (rootA m).toNat = (rspOf m).toNat - 432 := toNat_below (by omega_only [h'])
    show InRange (W FRF m) (stack + FRF + 8) a
    rw [inRange_iff hn]
    show (W FRF m).toNat ≤ a.toNat ∧ a.toNat < (W FRF m).toNat + (stack + 1872 + 8)
    omega_only [e1, e2, h2, h']
  refine he.mov.same a fun h => ?_
  rcases h with h | h | h | ⟨c, hc, h⟩ | h | h
  · exact hV1.outX (iH := 1) rfl (.inl ⟨0, rfl, by decide⟩) hin (.inl h)
  · exact hV1.outX (iH := 1) rfl (.inl ⟨0, rfl, by decide⟩) hin (.inr h)
  · exact not_in_empty h
  · have eF : W PfF.FR st1.data = W FRF m := by
      unfold W
      simp only [PfF.FR, FRF]
      rw [hrsp]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_below (by rw [toNat_below (by omega_only [h'])]; omega_only [h']), toNat_below (by omega_only [h']),
        toNat_below (by omega_only [h'])]
      omega_only [h']
    have e2 : (rootA m).toNat = (rspOf m).toNat - 432 := toNat_below (by omega_only [h'])
    rcases List.mem_cons.mp hc with rfl | hc
    · have hnw : NoWrap (W PfF.FR st1.data) (stack + PfF.FR) := by
        rw [eF]
        unfold NoWrap at hn ⊢
        dsimp only at hn
        simp only [PfF.FR, FRF] at hn ⊢
        omega_only [hn]
      refine before_roots hpre hnw ?_ h ha
      have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
      rw [eF, e2, e1]
      simp only [PfF.FR]
      omega_only [h']
    · rcases List.mem_cons.mp hc with rfl | hc
      · have hw : Wi (PfF.curOf st1.data, 16) (W FRF m, stack + FRF + 8) := by
          rw [show PfF.curOf st1.data = rspOf m - BitVec.ofNat 64 448 from hsi,
            ← w_add hpre (o := stack + 1424) (x := 448) (by omega)]
          exact wi_ext (stk_wi hpre (o := stack + 1424) (l := 16) (by omega) (by decide)) (by omega)
        refine before_roots hpre (nowrap_within hw hn) ?_ h ha
        rw [show PfF.curOf st1.data = rspOf m - BitVec.ofNat 64 448 from hsi, e2, toNat_below (by omega_only [h'])]
        omega_only [h']
      · rw [List.mem_singleton.mp hc] at h
        have hw : Wi (PfF.outOf st1.data, 16) (W FRF m, stack + FRF + 8) := by
          rw [show PfF.outOf st1.data = rspOf m - BitVec.ofNat 64 464 from hdi,
            ← w_add hpre (o := stack + 1408) (x := 464) (by omega)]
          exact wi_ext (stk_wi hpre (o := stack + 1408) (l := 16) (by omega) (by decide)) (by omega)
        refine before_roots hpre (nowrap_within hw hn) ?_ h ha
        rw [show PfF.outOf st1.data = rspOf m - BitVec.ofNat 64 464 from hdi, e2, toNat_below (by omega_only [h'])]
        omega_only [h']
  · exact not_in_apart hn base_nw (hV1.sep.reg (W FRF m, stack + FRF + 8) (by simp [own])) hin h
  · have := mapped_at (hV1.sep.map (W FRF m, stack + FRF + 8) (by simp [own])) hn hin
    rw [h] at this
    cases this

/-- **The root `path_fold` computed**: the frame's slot holds tree `c`'s root. -/
theorem pfRootV (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hq : PfF.PostV (hintsC hs m (g 18).toNat) st1.data st2.data) :
    dgAt st2.data.dmem (rspOf m - BitVec.ofNat 64 464) = rootF m (g 18).toNat := by
  obtain ⟨hdi, hsi, hdx, hr8, hr9, hcx⟩ := pfRegs hpre hA hm
  obtain ⟨hpk, hidx, hc, hs', hsib, hleaf⟩ := pfEqs hpre hA hm
  have h0 := hq.1
  rw [show PfF.outOf st1.data = rspOf m - BitVec.ofNat 64 464 from hdi] at h0
  rw [h0]
  unfold PfF.rootOf rootF
  rw [hpk, hidx, hc, hs', hleaf]
  exact foldF_congr (fun z hz => hsib z hz) 10 (Nat.le_refl _)

end

end

end X86.Auto.FRec
