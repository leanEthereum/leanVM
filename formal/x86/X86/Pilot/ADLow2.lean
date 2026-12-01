module

public import X86.Pilot.ADLow1
public import X86.Pilot.PSumImg

/-!
# `aggregate_deferred_claims`'s low weights: the image at a cut, `eq_table_serial`'s precondition
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The image is loaded at every cut.** -/
theorem img_body (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) : X86.Code.ImageLoaded st.data :=
  Loaded.of_sameOutside hpre.img hB.fr ((DataTree.All.and hpre.img (PSumImg.imgAll hpre.imgSep)).imp
    fun _ _ _ ⟨hd, hs⟩ i hi hw => by
      rcases hw with h | h
      · exact hs i hi h
      · have := SOCImg.DirsAt.mapped hd i hi
        rw [h] at this
        exact absurd this (by decide))

/-- **The image through writes below the saves.** -/
theorem img_lo (hpre : Pre K Kc m) {d d' : MachineData} (h : X86.Code.ImageLoaded d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → Lo K m q) : X86.Code.ImageLoaded d' :=
  Loaded.of_sameOutside h hf ((PSumImg.imgAll hpre.imgSep).imp fun _ _ _ hs i hi hx =>
    hs i hi ⟨(W K m, stack + K + 8), by simp [wrL], lo_win hpre (hX _ hx)⟩)

omit [XHostV] [AllocModel] in
/-- **A read-only part through writes in region 0.** -/
theorem RoPart.keep {d d' : DataMem} {b : BitVec 64} {n : Nat} (h : RoPart m d b n) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 1032)
    (hk : Kept d d') : RoPart m d' b n := by
  have hn := h.nw
  have hr := h.r0
  unfold NoWrap at hn
  refine ⟨h.map.of_kept hk, h.nw, h.r0, fun i hi => (hf _ fun hx => ?_).trans (h.same i hi)⟩
  have := hX _ hx
  rw [toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- A part of the window as a range of it. -/
theorem win_in (hpre : Pre K Kc m) {q : BitVec 64} (h1 : (W K m).toNat ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat + 8) : InAny (wrL K m) q := by
  obtain ⟨h1, -, h3, hw, -⟩ := geo hpre
  refine ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩
  show InRange (W K m) (stack + K + 8) q
  rw [inRange_iff (by omega)]
  omega

/-- **`eq_table_serial` of a claim's point**, 10 coordinates, into the frame at 256. -/
theorem eq_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (himg : X86.Code.ImageLoaded d)
    (hsp : rspOf d = R0 m) (hdi : reg d .rdi = fa m 256) {i : Nat} (hi : i < nc m) {o : Nat}
    (ho : o + 160 ≤ 16 * vars m) (hsi : reg d .rsi = ptP m i + BitVec.ofNat 64 o)
    (hpt : RoPart m d.dmem (ptP m i + BitVec.ofNat 64 o) 160) (hdx : reg d .rdx = BitVec.ofNat 64 10) :
    EqT.Pre 48 d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 256) (n := 24) (by decide)
  have hW : (MallocKit.W 48 d).toNat = (R0 m).toNat - (stack + 48) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have hO : EqTS.outOf d = fa m 256 := hdi
  have hR : EqTS.rOf d = ptP m i + BitVec.ofNat 64 o := hsi
  have hK : EqTS.kOf d = 10 := by unfold EqTS.kOf; rw [hdx]; rfl
  have g := hpre.stk.wG
  unfold Apart at g
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have e1 : (W K m).toNat ≤ (MallocKit.W 48 d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (MallocKit.W 48 d).toNat + (stack + 48 + 8) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre h.win e1 e2
  -- The point's coordinates apart from the window and the registry.
  have hpN := (hpre.ptMap i hi).2
  have hpl := hpre.ptLen i hi
  have aPW := hpre.ptSep i hi (W K m, stack + K + 8) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega)
  have aPB := hpre.ptSep i hi (base, size) (by simp [wrL]) (by have := hpre.szPos; dsimp only; omega)
  have hpn := hpt.nw
  dsimp only at aPW aPB
  rw [hpl] at aPW aPB hpN
  unfold Apart at aPW aPB
  unfold NoWrap at hpN hpn
  have eo : (ptP m i + BitVec.ofNat 64 o).toNat = (ptP m i).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hI : ImgApart [(MallocKit.W 48 d, stack + 48 + 8), (base, size), (EqTS.outOf d, 24)] :=
    fun q hb ⟨r, hr', hq⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;> dsimp only at hq
      · rw [inRange_iff (by omega_only [hW, hr0, h4, h1, h2])] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
      · exact hpre.imgSep q hb ⟨(base, size), by simp [wrL], hq⟩
      · rw [hO, inRange_iff (by omega)] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
  obtain ⟨tn, ta, tg⟩ := hpre.tbls ".LCPI.Leaves_4f5325c5.5" (by simp)
  refine ⟨⟨⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], h.df⟩, by rw [hsp]; exact hal,
    by rw [hK]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.map hpre mT, ro_nw hpre mT, by simpa using hpre.tAl,
    ro_apart hpre mT (by simp) e1 e2⟩, himg, hI, tn, ta, tg, ?_⟩ <;>
    simp -failIfUnchanged only [hO, hR, hK]
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]
  · exact hpt.map
  · exact hpt.nw
  · unfold Apart; rw [eo]; omega_only [aPW, hW, hw4, hw, h1, h2, h3, h4, hr0, ho]
  · unfold Apart; rw [eo]; omega_only [aPW, f0, f1, f2, hw, ho]
  · unfold Apart; rw [eo]; omega_only [aPB, ho]

end

end

end X86.Pilot.ADLow
