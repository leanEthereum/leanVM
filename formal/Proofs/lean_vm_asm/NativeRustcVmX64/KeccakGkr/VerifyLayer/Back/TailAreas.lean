module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Challenge

/-! Geometry for the transpose and the writes that install the next running claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (off TStateAt)
open NativeRustcVm.KeccakGkr (claimBytes scratchBytes WeightsAt)

public section

variable [Labels] {a : Region} {s : TState} {c : KeccakClaimW} {m : MachineData}
  {W : BitVec 64 → Prop} {d d' : MachineData}

/-- The selected scratch ranges (including the old weights at either position) fit inside the
same scratch allocation. -/
theorem scratchOk (h : VerifyLayerPre a s c m) (hk : Kept m.dmem d.dmem) {o n : Nat}
    (ho : o < 167400) (hn : o + n ≤ 167400) : Region.Ok d.dmem ⟨off (sA m) o, n⟩ := by
  have g := geo_of h
  have hs := g.hs
  have hx := areas_ok (pre_areas h) (r := ⟨sA m, scratchBytes⟩) (.inl (by simp))
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [NativeRustcVm.Transcript.off_add]
    change i < n at hi
    exact hk _ (hx.1 _ (by change o + i < 167400; omega))
  · change (off (sA m) o).toNat + n ≤ _
    rw [g.sa ho]; omega

/-- `linear_transpose` uses three disjoint scratch outputs and reads the layer weights and RHO. -/
theorem transpose_areas (h : VerifyLayerPre a s c m) {d : MachineData} (hb : Body m W 0 d) :
    Areas d linearTransposeStack
      [⟨off (sA m) 115200, 38400⟩, ⟨off (sA m) 153600, 7680⟩, ⟨lA m, 38400⟩]
      [⟨off (sA m) 76800, 38400⟩, rhoRegion] := by
  have g := geo_of h
  have hrok := pre_rok h (r := rhoRegion) (by simp)
  have h0 := pre_apart h (w := stackRegion m verifyLayerStack) (r := rhoRegion) (by simp) (by simp)
  have h3 := pre_apart h (w := ⟨sA m, scratchBytes⟩) (r := rhoRegion) (by simp) (by simp)
  have hN := g.hN
  have hss := g.hss
  have hs := g.hs
  have htop := g.top
  have hsp : (rspOf d).toNat = (rspOf m).toNat - 3920 := by
    rw [hb.fr.sp]
    rw [NativeRustcVm.Transcript.off_zero, g.fbN]
  have hlt : linearTransposeStack = 64 := by native_decide
  have hst : (stackBelow d linearTransposeStack).toNat = (rspOf m).toNat - 3984 := by
    rw [hlt, stackBelow_toNat (by omega), hsp]; omega
  have hst' : (stackBelow d 64).toNat = (rspOf m).toNat - 3984 := by simpa only [hlt] using hst
  simp only [stackRegion, scratchBytes, rhoRegion] at h0 h3
  rw [g.sbN, stack_eq] at h0
  have e1 : (off (sA m) 115200).toNat = _ := g.sa (o := 115200) (by native_decide)
  have e2 : (off (sA m) 153600).toNat = _ := g.sa (o := 153600) (by native_decide)
  have e3 := g.lN
  have e4 : (off (sA m) 76800).toNat = _ := g.sa (o := 76800) (by native_decide)
  refine ⟨fun r hr ↦ ?_, ?_, fun w hw r hr ↦ ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact scratchOk h hb.fr.kept (by native_decide) (by native_decide)
    · exact scratchOk h hb.fr.kept (by native_decide) (by native_decide)
    · exact scratchOk h hb.fr.kept (o := 38400) (by native_decide) (by native_decide)
    · exact scratchOk h hb.fr.kept (by native_decide) (by native_decide)
    · exact ⟨fun i hi ↦ hb.fr.kept _ (hrok.1 i hi), hrok.2⟩
  · simp only [stackRegion, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, NativeRustcVm.Disjoint, List.Pairwise.nil,
      List.pairwise_cons, and_true, false_implies, implies_true]
    unfold NativeRustcVm.Apart
    rw [hst, e1, e2, e3, hlt]
    omega
  · simp only [stackRegion, List.mem_cons, List.not_mem_nil, or_false] at hw hr
    unfold NativeRustcVm.Apart
    rcases hr with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      simp only [rhoRegion, e1, e2, e3, e4, hlt, hst'] <;> omega

omit [Labels] in
/-- A subrange of the claim is a permitted output of the layer. -/
theorem claim_range (g : Geo m) {o n : Nat} (h : o + n ≤ 1144) {q : BitVec 64}
    (hq : InRange (off (cA m) o) n q) : InRange (cA m) claimBytes q :=
  inRange_of_off g.hc h hq

omit [Labels] in
/-- All three transpose outputs belong to the running scratch region. -/
theorem transpose_in_layer (g : Geo m) {q : BitVec 64}
    (hq : InRange (off (sA m) 115200) 38400 q ∨ InRange (off (sA m) 153600) 7680 q ∨
      InRange (lA m) 38400 q) : (layerRegion (sA m)).Holds q := by
  change InRange (lA m) 124416 q
  have h1 : off (sA m) 115200 = off (lA m) 76800 := by
    change _ = off (off (sA m) 38400) 76800; rw [NativeRustcVm.Transcript.off_off]
  have h2 : off (sA m) 153600 = off (lA m) 115200 := by
    change _ = off (off (sA m) 38400) 115200; rw [NativeRustcVm.Transcript.off_off]
  have hL : NativeRustcVm.NoWrap (lA m) 124416 := by
    unfold NativeRustcVm.NoWrap
    have := g.hs
    rw [g.lN]; omega
  rcases hq with hq | hq | hq
  · rw [h1] at hq; exact inRange_of_off hL (by native_decide) hq
  · rw [h2] at hq; exact inRange_of_off hL (by native_decide) hq
  · exact inRange_mono hq (by native_decide)

/-- External stores in the tail never touch the transcript or its proof bytes. -/
theorem tailTape (h : VerifyLayerPre a s c m) {tr : TState} (ht : TStateAt d.dmem (tA m) a tr)
    (hk : Kept d.dmem d'.dmem) {P : BitVec 64 → Prop} (hw : SameOutside d.dmem d'.dmem P)
    (hP : ∀ q, P q → InRange (stackBelow m verifyLayerStack) verifyLayerStack q ∨
      InRange (cA m) claimBytes q ∨ (layerRegion (sA m)).Holds q) : TStateAt d'.dmem (tA m) a tr := by
  have g := geo_of h
  have hT := g.ht; have hC := g.hc; have hS := g.hs
  have hTC := g.htc; have hTS := g.htsc; have hL := g.lN
  have ha := pre_rok h (r := a) (by simp)
  have hcA := pre_apart h (w := ⟨cA m, claimBytes⟩) (r := a) (by simp) (by simp)
  have hsA := pre_apart h (w := ⟨sA m, scratchBytes⟩) (r := a) (by simp) (by simp)
  simp only [claimBytes, scratchBytes] at hcA hsA
  refine ht.frame hk (fun q hp ↦ ?_) hw
  rcases hP q hp with hp | hp | hp
  · exact (ctx h (F := 3920) (by native_decide)).stack_not_t hp
  · change InRange (cA m) 1144 q at hp
    rw [Sym.inRange_iff hC] at hp
    change ¬InRange (tA m) 728 q ∧ ¬InRange a.addr a.size q
    rw [Sym.inRange_iff hT, Sym.inRange_iff ha.2]
    omega
  · change InRange (lA m) 124416 q at hp
    rw [Sym.inRange_iff (by omega), hL] at hp
    change ¬InRange (tA m) 728 q ∧ ¬InRange a.addr a.size q
    rw [Sym.inRange_iff hT, Sym.inRange_iff ha.2]
    omega

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
