module

public import X86.Auto.FRecPf6

/-!
# `fors_recover`: back from `path_fold`

The hints' views and the move since the entry holding the tree's ten pushes, the kept cells, the roots array kept, the
root in the frame's slot.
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

/-- **After `path_fold`**: the hints hold the tree's pushes, the root in the frame's slot (ghosts 30, 31). -/
def IP (hs : List Strm) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 24 ∧ HintsV d.dmem (own m) (ro m) (hF m) (hintsC hs m ((g 18).toNat + 1)) ∧
    HintsMov m.dmem d.dmem (hF m) hs (base, 0) (Fw m) (hintsC hs m ((g 18).toNat + 1)) ∧
    (∀ j < (g 18).toNat, dgAt d.dmem (rootA m + BitVec.ofNat 64 (16 * j)) = rootF m j) ∧
    d.regs.get64 .r14 = BitVec.ofNat 64 (1024 * (g 18).toNat) ∧ Kp m d.dmem ∧
    (g 30, g 31) = rootF m (g 18).toNat

/-- **The hints and the move after `path_fold`**. -/
theorem pfViews (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data)
    (hq : PfF.PostV (hintsC hs m (g 18).toNat) st1.data st2.data) :
    HintsV st2.data.dmem (own m) (ro m) (hF m) (hintsC hs m ((g 18).toNat + 1)) ∧
      HintsMov m.dmem st2.data.dmem (hF m) hs (base, 0) (Fw m) (hintsC hs m ((g 18).toNat + 1)) ∧
      Kp m st2.data.dmem := by
  have hI := pfIL1 hpre hA hm
  obtain ⟨hdi, hsi, hdx, hr8, hr9, hcx⟩ := pfRegs hpre hA hm
  obtain ⟨hpk, hidx, hc, hs', hsib, hleaf⟩ := pfEqs hpre hA hm
  have hrsp0 := At2H.rsp_call hA hm (by decide +kernel : frameCall cL.toCut vL.S0 560 = true)
  have hrsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 560 := hrsp0
  have hV1 := hI.1.2.1
  have hM1 := hI.1.2.2.1
  have hK1 := hI.1.2.2.2.2.2
  obtain ⟨hq0, he, hq2, hq3⟩ := hq
  rw [show PfF.hOf st1.data = hF m from hr8] at he
  have eF : W PfF.FR st1.data = W FRF m := by
    unfold W
    simp only [PfF.FR, FRF]
    rw [hrsp]
    have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [toNat_below (by omega_only [h'])]; omega_only [h']), toNat_below (by omega_only [h']),
      toNat_below (by omega_only [h'])]
    omega_only [h']
  have ecur : PfF.curOf st1.data = rspOf m - BitVec.ofNat 64 448 := hsi
  have eout : PfF.outOf st1.data = rspOf m - BitVec.ofNat 64 464 := hdi
  have hw1 : Wi (rspOf m - BitVec.ofNat 64 448, 16) (W FRF m, stack + FRF + 8) := by
    rw [← w_add hpre (o := stack + 1424) (x := 448) (by omega)]
    exact wi_ext (stk_wi hpre (o := stack + 1424) (l := 16) (by omega) (by decide)) (by omega)
  have hw2 : Wi (rspOf m - BitVec.ofNat 64 464, 16) (W FRF m, stack + FRF + 8) := by
    rw [← w_add hpre (o := stack + 1408) (x := 464) (by omega)]
    exact wi_ext (stk_wi hpre (o := stack + 1408) (l := 16) (by omega) (by decide)) (by omega)
  have hw0 : Wi (W PfF.FR st1.data, stack + PfF.FR) (W FRF m, stack + FRF + 8) := by
    rw [eF]
    exact ⟨Nat.le_refl _, by simp only [PfF.FR, FRF]; omega⟩
  have hF : All2 (WIn (own m)) [1, 0, 0, 0] ((hF m, 24) :: [(W PfF.FR st1.data, stack + PfF.FR),
      (PfF.curOf st1.data, 16), (PfF.outOf st1.data, 16)]) :=
    .cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, hw0⟩ (.cons ⟨_, rfl, by rw [ecur]; exact hw1⟩
      (.cons ⟨_, rfl, by rw [eout]; exact hw2⟩ .nil)))
  obtain ⟨hV2, hown2, hro2⟩ := HintsV.callE hV1 he hF
  have hint : PfF.hintsOf (hintsC hs m (g 18).toNat) st1.data = hintsC hs m ((g 18).toNat + 1) := by
    unfold PfF.hintsOf
    rw [hpk, hidx, hc, hs', hleaf]
    exact hintsF_congr (fun z hz => hsib z hz) 10 (Nat.le_refl _)
  rw [hint] at hV2 he
  refine ⟨hV2, ?_, Kp.step hK1 (fun i c hc hi => ?_) hro2⟩
  · refine (HintsMov.trans hM1 he.mov (fun _ => not_in_empty) (fun a ha => ?_)).mono (F' := Fw m)
      fun a ⟨c, hc, h⟩ => ?_
    · exact absurd ha not_in_empty
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨c, hc, h⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact fw_in hpre (by rw [eF]; exact ⟨Nat.le_refl _, by simp only [PfF.FR, FRF]; omega⟩) a h
        · rcases List.mem_cons.mp hc with rfl | hc
          · rw [ecur, ← w_add hpre (o := stack + 1424) (x := 448) (by omega)] at h
            exact fw_in hpre (stk_wi hpre (o := stack + 1424) (l := 16) (by omega) (by decide)) a h
          · rw [List.mem_singleton.mp hc, eout, ← w_add hpre (o := stack + 1408) (x := 464) (by omega)] at h
            exact fw_in hpre (stk_wi hpre (o := stack + 1408) (l := 16) (by omega) (by decide)) a h
  · exact hown2 i c hc (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end

end

end X86.Auto.FRec
