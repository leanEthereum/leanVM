module

public import X86.Pilot.LayoutOfFinGrow
public import X86.Pilot.LayoutOfFinMsoDefs
public import X86.Pilot.MsoDefs
import all X86.Pilot.LayoutOfFinWalks

/-!
# `cpu::layout::layout_of`: `stack_offsets` on the committed kappas

Past the scan (400): `placed` saved at 16, `stack_offsets(&committed)` into frame 504 (`stepSX`, to `M407`). The
committed kappas are 94 (`cmt_len`), their sizes as memory holds them the model's (`sizes_eq`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks X86.Pilot.ZeroedKit
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- `stack_offsets`' label. -/
def msoL : Label := "_RNvNtCskJOmfFTGJj7_8verifier11multilinear13stack_offsets"

theorem cks_some : (ColKappa.colKappaSources.filterMap id).length = 94 := by decide +kernel

theorem fm_len {α β : Type} (g : α → β) : ∀ l : List (Option α),
    ((l.map fun e => e.map g).filterMap id).length = (l.filterMap id).length
  | [] => rfl
  | none :: l => by simp only [List.map_cons, Option.map_none, List.filterMap_cons, id]; exact fm_len g l
  | some a :: l => by
    simp only [List.map_cons, Option.map_some, List.filterMap_cons, id, List.length_cons]
    exact congrArg (· + 1) (fm_len g l)

theorem cmt_len (m : MachineData) : (committed (ksOf m)).length = 94 := by
  unfold committed ksOf kappas
  rw [fm_len, cks_some]

theorem offsets_eq {cs : List (BitVec 64)} {s : Nat → BitVec 64} (h : ∀ j (hj : j < cs.length), s j = cs[j]) :
    Mso.stackOffsets s cs.length = offsets cs := by
  unfold offsets
  exact stackOffsets_congr fun j hj => by rw [h j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

variable [XHost] [AllocModel]

/-- **`stack_offsets` on the committed kappas.** -/
theorem stepSX {k : Nat} (hp : Placed code k) (hmso : Spec (Labels.label msoL) Mso.Pre Mso.Post) {m : MachineData}
    (hpre : Pre m) {d0 : DataMem} {q : BitVec 64} (st : MachineState) (h : SX k m d0 q st) :
    Eventually (stepX) (fun st' => ∃ ob, M407 k m d0 q ob st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hsf := h.sf
  have hk := hsf.fx.cf.kept
  have hk0 := hsf.fx.k0
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 407)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hsf.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  walk_open hp f400 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split f400_ok with a1kp a1dx a1si a1di a1r12 a1sp a1ra a1w32 a1ww a1rg
  have hfx1 : KFix m d0 st1 := KFix.walk hpre hsf.fx hm1 hwf a1ww (by decide) (avoid_of (ws_off' m) (by omega) rfl)
    (avoid_of (fws_off' m) (by omega) rfl)
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hk1 := hfx1.cf.kept
  have keepw : ∀ o, o + 8 ≤ 944 → 24 ≤ o → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho h1 => f1.word fun i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
    rcases hx' with rfl | rfl <;> dsimp only at a b <;> omega
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hcl := cmt_len m
  have hno : Mso.nOf st1.data = 94 := by
    unfold Mso.nOf
    rw [show reg st1.data .rdx = _ from (reg_of hm1 a1dx).trans h.r13, hcl]; rfl
  have hw152 := keepw 152 (by omega) (by omega)
  have hsz : Mso.szP st1.data = PushKit.ptrAt st.data.dmem (F m + 144#64) := by
    unfold Mso.szP PushKit.ptrAt
    refine (reg_of hm1 a1si).trans ?_
    rw [off2]; exact ld0 hpre hk (o := 152) (by omega)
  have hou : Mso.outOf st1.data = F m + 504#64 := ((reg_of hm1 a1di).trans (eval_ptr rfl 520)).trans (Fb_add m 504)
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hWZ : (WZ 96 st1.data).toNat = (W m).toNat + 3024 := by unfold WZ; rw [toNat_below (by omega), hs1]; omega
  have hZZ : (ZZ 96 st1.data).toNat = (W m).toNat + (stack + 2984) := by
    unfold ZZ; rw [toNat_below (by omega), hs1]; omega
  have hWZe : WZ 96 st1.data = W m + BitVec.ofNat 64 3024 :=
    BitVec.eq_of_toNat_eq (by rw [hWZ, toNat_add_ofNat _ _ (by omega)])
  have hZZe : ZZ 96 st1.data = W m + BitVec.ofNat 64 (stack + 2984) :=
    BitVec.eq_of_toNat_eq (by rw [hZZ, toNat_add_ofNat _ _ (by omega)])
  have hF504 : (F m + 504#64).toNat = (F m).toNat + 504 := toNat_add_ofNat _ _ (by omega)
  have hOm : ∀ {d : DataMem}, Kept m.dmem d → Mapped d (F m + 504#64) 32 := fun hkd => by
    rw [show F m + 504#64 = Fb m + BitVec.ofNat 64 (504 + 16) from (Fb_add m 504).symm]
    exact (frameM hpre hkd).1.shift (by omega)
  have hcv := hsf.cv
  have hc0 : capAt st.data.dmem (F m + 144#64) ≠ 0 := by have := hcv.le; rw [hcl] at this; omega
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hcv.own hc0
  have hc8 : 8 * 94 ≤ capAt st.data.dmem (F m + 144#64) * 8 := by have := hcv.le; rw [hcl] at this; omega
  unfold NoWrap at o4
  unfold Apart at o5
  have hpn : NoWrap (PushKit.ptrAt st.data.dmem (F m + 144#64)) (8 * 94) := by unfold NoWrap; omega
  have hpW : Apart (PushKit.ptrAt st.data.dmem (F m + 144#64)) (8 * 94) (W m) (wN + 8) :=
    fresh_ap (fun i hi => o6 i (by omega)) hpn (by omega) (hpre.wMap.of_kept hk0) (by omega)
  unfold Apart at hpW
  have hP : Mso.Pre st1.data := by
    have hWm : Mapped st1.data.dmem (WZ 96 st1.data) (stack + 40 + 96) := by
      rw [hWZe]; exact (hpre.wMap.shift (by omega)).of_kept hk1
    have hZm : Mapped st1.data.dmem (ZZ 96 st1.data) 48 := by
      rw [hZZe]; exact (hpre.wMap.shift (by omega)).of_kept hk1
    refine ⟨⟨by omega, by omega, by rw [hs1]; have := fb_al hpre; omega, hWm, by unfold NoWrap; omega,
      by unfold Apart; omega, hZm, by unfold NoWrap; omega, by unfold Apart; omega, hfx1.cf.df.trans hpre.df⟩,
      by rw [hno]; decide, by rw [hou]; exact hOm hk1, by rw [hou]; unfold NoWrap; omega,
      by rw [hou]; unfold Apart; omega, by rw [hou]; unfold Apart; omega, by rw [hou]; unfold Apart; omega, ?_,
      by rw [hsz, hno]; unfold NoWrap; omega, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [hsz, hno]; exact (o3.of_kept (hm1.kept hwf)).mono hc8
    · rw [hsz, hno]; unfold Apart; omega
    · rw [hsz, hno]; unfold Apart; omega
    · rw [hsz, hno]; unfold Apart; omega
    · rw [hsz, hno, hou]; unfold Apart; omega
  have hWl : (WZ 96 st1.data).toNat + (stack + 128) ≤ (F m).toNat - 8 := by omega
  have hZl : (ZZ 96 st1.data).toNat + 40 ≤ (F m).toNat - 8 := by omega
  let X : BitVec 64 → Prop := fun a => InRange (F m + 504#64) 32 a ∨ st1.data.dmem.get? a = none ∨
    InRange base size a ∨ InRange (WZ 96 st1.data) (stack + 128) a ∨ InRange (ZZ 96 st1.data) 40 a
  have hXw : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 504 ∨ 536 ≤ o) → ∀ i < 8,
      ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho hoo i hi hx => by
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), hF504, off2, toNat_add_ofNat _ _ (by omega)] at hx; omega
    · have := frame_some hpre hk1 (o := o) (j := i) (by omega); rw [hx] at this; exact absurd this (by decide)
    · exact word_reg hpre ho i hi hx
    · exact word_low hpre ho hWl i hi hx
    · exact word_low hpre ho hZl i hi hx
  -- A block fresh at `d0` and data memory at `st1` misses `X`.
  have hfX : ∀ (b : BitVec 64) (nb : Nat), (∀ i < nb, d0.get? (b + BitVec.ofNat 64 i) = none) →
      Mapped st1.data.dmem b nb → NoWrap b nb → Apart b nb base size → ∀ i < nb, ¬X (b + BitVec.ofNat 64 i) :=
    fun b nb hb0 hbm hbn hbg i hi hx => by
      rcases hx with hx | hx | hx | hx | hx
      · obtain ⟨i', hi', he⟩ := in_off' hx
        have := hOm hk0 i' hi'; rw [← he, hb0 i hi] at this; exact absurd this (by decide)
      · have := hbm i hi; rw [hx] at this; exact absurd this (by decide)
      · exact not_inRange_of_apart hbg hbn AllocModel.base_nw hi hx
      · obtain ⟨i', hi', he⟩ := in_off' hx
        have := ((hpre.wMap.shift (o := 3024) (n' := stack + 128) (by omega)).of_kept hk0) i' hi'
        rw [← hWZe, ← he, hb0 i hi] at this; exact absurd this (by decide)
      · obtain ⟨i', hi', he⟩ := in_off' hx
        have := ((hpre.wMap.shift (o := stack + 2984) (n' := 40) (by omega)).of_kept hk0) i' hi'
        rw [← hZZe, ← he, hb0 i hi] at this; exact absurd this (by decide)
  have hsO : Mso.stackOffsets (Mso.sOf st1.data) (Mso.nOf st1.data) = offsets (committed (ksOf m)) := by
    rw [hno, ← hcl]
    refine offsets_eq fun j hj => ?_
    unfold Mso.sOf
    rw [hsz, f1.word fun x hx => lim_miss hpre hk0 (by decide) (by rw [off2]; exact o6 _ (by omega))]
    exact hcv.val j hj
  refine CallFrame.step hfx1.cf hpc1 hmso hP (X := X) (fun d' hq => ⟨hq.2.2.2.2.2.1.mono fun a ha => ?_,
    hq.2.2.2.2.2.2⟩) (fun x hx i hi => hXw x.1 (ws_off m x hx).2 (.inr (by have := ws_off m x hx; omega)) i hi)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases ha with ha | ha | ha | ha | ha
    · exact .inl (by rwa [hou] at ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inr (.inl ((hq.2.2.2.1.2 (by rw [hno]; decide)).2.2.1.2.1 i hi))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ha)))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hq
  have hn0 : Mso.nOf st1.data ≠ 0 := by rw [hno]; decide
  obtain ⟨b1, b2, b3, b4⟩ := c4.2 hn0
  rw [hno] at b3 b4
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := c6.mono fun a ha => by
    rcases ha with ha | ha | ha | ha | ha
    · exact .inl (by rwa [hou] at ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      rw [hno] at hi
      exact .inr (.inl (b3.2.1 i hi))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ha)))
  have hnb : ∀ x, (st1.data.dmem.get? x).isSome → x ≠ Mso.blk st1.data st2.data := fun x hx e => by
    have := b3.2.1 0 (by omega); rw [BitVec.add_zero, ← e] at this; rw [this] at hx; exact absurd hx (by decide)
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun x hx =>
    hXw x.1 (by have := fws_off m x hx; omega) (.inl (by have := fws_off m x hx; omega))
  have hfx2 : KFix m d0 st2 := KFix.step hpre hfx1 hcf2 hfw2 hf2 (fun a ha => by
      rcases ha with ha | ha | ha | ha | ha
      · refine .inl (.inr (.inl ?_))
        have hF344 : (F m + 344#64).toNat = (F m).toNat + 344 := toNat_add_ofNat _ _ (by omega)
        rw [inRange_iff (by omega), hF504] at ha
        rw [inRange_iff (by omega), hF344]; omega
      · exact .inr ha
      · exact .inl (.inr (.inr (.inl ha)))
      · exact .inl (xk_win hpre d0 (by omega) (by omega) ha)
      · exact .inl (xk_win hpre d0 (by omega) (by omega) ha))
    (fun x hx => b4.2 x (hnb x hx)) (hfx1.kd.trans c7.2.1)
  have w2 : ∀ o, o + 8 ≤ 944 → 24 ≤ o → (o + 8 ≤ 504 ∨ 536 ≤ o) →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 => (hf2.word (hXw o ho h2)).trans (keepw o ho h1)
  have hqlim : ∀ i < 16 * nCols, ¬∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 32, 40)],
      (Fb m).toNat + x.2.1 ≤ (q + BitVec.ofNat 64 i).toNat ∧ (q + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 :=
    fun i hi => lim_miss hpre hk0 (by decide) (hsf.q0 i hi)
  have hqm1 : Mapped st1.data.dmem q (16 * nCols) := hsf.kb.map.of_kept (hm1.kept hwf)
  have hqX := hfX q _ hsf.q0 hqm1 hsf.kb.nw hsf.kb.rg
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hx' with rfl | rfl <;> dsimp only at a b <;> omega
  have hq1 : (st1.data.dmem.get? q).isSome := by have := hqm1 0 (by decide); rwa [BitVec.add_zero] at this
  have hp1 : (st1.data.dmem.get? (PushKit.ptrAt st.data.dmem (F m + 144#64))).isSome := by
    have := (o3.of_kept (hm1.kept hwf)) 0 (by omega); rwa [BitVec.add_zero] at this
  have hpX := hfX _ _ o6 (o3.of_kept (hm1.kept hwf)) (by unfold NoWrap; omega) (by unfold Apart; omega)
  have hplim : ∀ i < capAt st.data.dmem (F m + 144#64) * 8, ¬∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat)),
      (0, 32, 40)], (Fb m).toNat + x.2.1 ≤ (PushKit.ptrAt st.data.dmem (F m + 144#64) + BitVec.ofNat 64 i).toNat ∧
      (PushKit.ptrAt st.data.dmem (F m + 144#64) + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 :=
    fun i hi => lim_miss hpre hk0 (by decide) (o6 i hi)
  have hcap2 : capAt st2.data.dmem (F m + 144#64) = capAt st.data.dmem (F m + 144#64) := by
    unfold capAt; rw [show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, w2 144 (by omega) (by omega)
      (.inl (by omega))]
  have hptr2 : PushKit.ptrAt st2.data.dmem (F m + 144#64) = PushKit.ptrAt st.data.dmem (F m + 144#64) := by
    unfold PushKit.ptrAt; rw [off2]; exact w2 152 (by omega) (by omega) (.inl (by omega))
  have hkq : ∀ r ∈ [Reg64.rbp, .r14, .r15], reg st2.data r = reg st.data r := fun r hr =>
    (hcs2 r (by simp at hr; rcases hr with rfl | rfl | rfl <;> rfl)).trans
      (reg_all hm1 a1kp (by simp at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp))
  refine .done _ ⟨Mso.blk st1.data st2.data, hpc2, by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _, hfx2, hsf.q0,
    (w2 64 (by omega) (by omega) (.inl (by omega))).trans hsf.w64, ?_,
    (hsf.kb.keep f1 hqlim (hlv1 q)).keep hf2 hqX (b4.2 q (hnb q hq1)),
    (hsf.ks.keep f1 (by rw [ks_len]; exact hqlim)).keep hf2 (by rw [ks_len]; exact hqX), ?_, ?_,
    (hkq .rbp (by simp)).trans hsf.rbp, (hkq .r14 (by simp)).trans h.r14, (hkq .r15 (by simp)).trans hsf.r15, ?_⟩
  · rw [show F m + 16#64 = F m + BitVec.ofNat 64 16 from rfl, hf2.word (hXw 16 (by omega) (.inl (by omega))),
      ← Fb_add, hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega), a1w32]
    exact h.rdx
  · rw [hcap2, hptr2]
    exact (hcv.keep f1 (fun _ => hplim) (fun _ => hlv1 _)).keep hf2 (fun _ => hpX) (fun _ => b4.2 _ (hnb _ hp1))
  · rw [hcap2, hptr2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hou, c1]; exact (reg_of hm1 a1dx).trans h.r13
    · unfold Mso.blk; rw [hou, off2]
    · rw [show F m + 520#64 = Mso.outOf st1.data + BitVec.ofNat 64 16 by rw [hou, off2], c2]
      exact (reg_of hm1 a1dx).trans h.r13
    · rw [show F m + 528#64 = Mso.outOf st1.data + BitVec.ofNat 64 24 by rw [hou, off2], ← hsO]; exact c3
    · intro h0; rw [hcl] at h0; exact absurd h0 (by decide)
    · intro _
      rw [hcl]
      exact ⟨b1, b4.1, b3.2.2.1, b3.1, b3.2.2.2, fun i hi => fresh0 hpre hfx1.fr hk1
        (not_inRange_of_apart b3.2.2.2 b3.1 hbw hi) (b3.2.1 i hi), fresh_ap b3.2.1 b3.1 (by omega) hqm1 (by decide),
        fun _ => fresh_ap b3.2.1 b3.1 (by omega) (o3.of_kept (hm1.kept hwf)) (by omega)⟩
    · intro j hj
      rw [← hsO]
      exact c5 j (by rw [hno]; rw [hcl] at hj; exact hj)
  · refine (hcs2 .r12 rfl).trans ((reg_of hm1 a1r12).trans ?_)
    rw [hptr2]; unfold PushKit.ptrAt; rw [off2]; exact ld0 hpre hk (o := 152) (by omega)

end

end X86.Pilot.LayoutOf
