module

public import X86.Pilot.LayoutOfFinPush
public import X86.Pilot.GrowNNOne
import all X86.Pilot.LayoutOfFinWalks

/-!
# `cpu::layout::layout_of`: the scan's push through `grow_one`

At the push of column `j`'s kappa with the vector full: `grow_one` (capacity at most `max(4, 2 cap)`, the committed
kappas moved to the new buffer), back to the push (`growOk`, the scan's `GrowOk`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.GrowKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem cmt_le (ks : List (Option (BitVec 64))) (j : Nat) : (cmt ks j).length ≤ j := by
  unfold cmt committed
  exact Nat.le_trans (List.length_filterMap_le _ _) (List.length_take_le _ _)

/-- A word read through equal bytes at another address. -/
theorem word_move {d d' : DataMem} {a b : BitVec 64} (hm : Mapped d b 8)
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) : word d' a = word d b := by
  have hget : ∀ i < 8, d.get? (b + BitVec.ofNat 64 i) = some ((d.get? (b + BitVec.ofNat 64 i)).getD 0) :=
    fun i hi => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
      rw [hy]; rfl
  have hget' : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = some ((d.get? (b + BitVec.ofNat 64 i)).getD 0) :=
    fun i hi => (h i hi).trans (hget i hi)
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget', loadInt_of_get? _ _ 8 _ hget]

variable [XHost] [AllocModel]

/-- **The push through `grow_one`.** -/
theorem growOk {k : Nat} (hp : Placed code k)
    (hgo : Spec (Labels.label goL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) : GrowOk k := by
  intro m hpre d0 q j kk st st1 h hj hev hwf hm1 hpc1 hfull l18
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hsf := h.sf
  have hk := hsf.fx.cf.kept
  have hk0 := hsf.fx.k0
  have hnc : nCols = 158 := rfl
  ok_split f375_ok with a0kp a0sp a0mem a0rg a1kp a1bx a1cx a1sp a1mem a1rg a2kp a2bx a2r14 a2sp a2w40 a2ww a2rg
    a3kp a3di a3bx a3r14 a3sp a3ra a3w32 a3w40 a3ww a3rg
  have hfx1 : KFix m d0 st1 := KFix.walkR hpre hsf.fx rfl hm1 hwf a3ww (by decide)
    (avoid_of (ws_off' m) (by omega) rfl) (avoid_of (fws_off' m) (by omega) rfl)
  have f1 := frR hm1 hwf a3ww (r := 0) rfl (by decide)
  have hk1 := hfx1.cf.kept
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a3sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hdi : GrowOne.selfOf st1.data = F m + 144#64 :=
    ((reg_of hm1 a3di).trans (show st.data.regs.get64 .r12 = _ from hsf.r12))
  -- The frame words the walk keeps: off region offsets [8, 16) and [32, 48).
  have keepw : ∀ o, o + 8 ≤ 944 → 32 ≤ o → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho h1 => f1.word fun i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
    rcases hx' with rfl | rfl <;> dsimp only at a b <;> omega
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hcapE : GrowOne.capOf st1.data = capAt st.data.dmem (F m + 144#64) := by
    unfold GrowOne.capOf capAt; rw [hdi, show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, keepw 144 (by omega)
      (by omega)]
  have hptrE : GrowOne.ptrOf st1.data = PushKit.ptrAt st.data.dmem (F m + 144#64) := by
    unfold GrowOne.ptrOf PushKit.ptrAt; rw [hdi, off2]; exact keepw 152 (by omega) (by omega)
  have hnj := cmt_le (ksOf m) j
  have hcap158 : GrowOne.capOf st1.data < 158 := by rw [hcapE, ← hfull]; omega
  have hWg : (GrowOne.W st1.data).toNat = (W m).toNat + 2936 := by
    unfold GrowOne.W; rw [toNat_below (by omega), hs1]; omega
  have hWe : GrowOne.W st1.data = W m + BitVec.ofNat 64 2936 :=
    BitVec.eq_of_toNat_eq (by rw [hWg, toNat_add_ofNat _ _ (by omega)])
  have hWm0 : Mapped d0 (GrowOne.W st1.data) (stack + 224) := by
    rw [hWe]; exact (hpre.wMap.shift (by omega)).of_kept hk0
  have hF144 : (F m + 144#64).toNat = (F m).toNat + 144 := toNat_add_ofNat _ _ (by omega)
  have hSm : ∀ {d : DataMem}, Kept m.dmem d → Mapped d (F m + 144#64) 16 := fun hkd => by
    rw [show F m + 144#64 = Fb m + BitVec.ofNat 64 (144 + 16) from (Fb_add m 144).symm]
    exact (frameM hpre hkd).1.shift (by omega)
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hx' with rfl | rfl <;> dsimp only at a b <;> omega
  have hP : GrowOne.PreNN 8 8 st1.data := by
    refine ⟨⟨by rw [hcapE]; exact hsf.cv.c63, by omega, by rw [hs1]; have := fb_al hpre; omega, ?_,
      by unfold NoWrap; omega, by unfold Apart; omega, by rw [hdi]; exact hSm hk1, by rw [hdi]; unfold NoWrap; omega,
      by rw [hdi]; unfold Apart; omega, by rw [hdi]; unfold Apart; omega, fun hc0 => ?_,
      hfx1.cf.df.trans hpre.df⟩, ?_⟩
    · rw [hWe]; exact (hpre.wMap.shift (by omega)).of_kept hk1
    · rw [hcapE] at hc0 ⊢
      rw [hptrE, hdi]
      obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hsf.cv.own hc0
      exact ⟨o1, (hlv1 _).trans o2, o3.of_kept (hm1.kept hwf), o4, o5,
        fresh_ap o6 o4 (by omega) hWm0 (by omega), fresh_ap o6 o4 (by omega) (hSm hk0) (by omega)⟩
    · show max (GrowAmortized.minNZ 8) (max (2 * GrowOne.capOf st1.data) (GrowOne.capOf st1.data + 1)) * 8 ≤
        2 ^ 63 - 8
      rw [show GrowAmortized.minNZ 8 = 4 from rfl]
      omega
  have hW1 : (GrowOne.W st1.data).toNat + (stack + 216) ≤ (F m).toNat - 8 := by omega
  have hcv := hsf.cv
  -- The old block's bytes: fresh at `d0`.
  have hold : ∀ a, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) a → d0.get? a = none := fun a ha => by
    unfold GrowOne.osz at ha
    split at ha
    · exact absurd ha (by simp [InRange])
    · rename_i hc0
      rw [hcapE] at hc0 ha
      rw [hptrE] at ha
      obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact (hcv.own hc0).2.2.2.2.2.1 i hi
  let X : BitVec 64 → Prop := fun a => InRange (F m + 144#64) 16 a ∨
    InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) a ∨ st1.data.dmem.get? a = none ∨
    InRange base size a ∨ InRange (GrowOne.W st1.data) (stack + 216) a
  have hXw : ∀ o, o + 8 ≤ 944 → (160 ≤ o ∨ o + 8 ≤ 144) → ∀ i < 8,
      ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho hoo i hi hx => by
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), hF144, off2, toNat_add_ofNat _ _ (by omega)] at hx; omega
    · have := frame_some hpre hk0 (o := o) (j := i) (by omega); rw [hold _ hx] at this
      exact absurd this (by decide)
    · have := frame_some hpre hk1 (o := o) (j := i) (by omega); rw [hx] at this; exact absurd this (by decide)
    · exact word_reg hpre ho i hi hx
    · exact word_low hpre ho hW1 i hi hx
  refine CallFrame.free hfx1.cf hpc1 hgo hP (X := X) (Rf := InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data))
    (fun d' hq => ⟨hq.2.2.1.mono fun a ha => ?_, hq.2.2.2⟩)
    (fun x hx i hi => hXw x.1 (ws_off m x hx).2 (.inl (by have := ws_off m x hx; omega)) i hi)
    fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
  · rcases ha with ha | ha | ha | ha | ha
    · exact .inl (by rwa [hdi] at ha)
    · exact .inr (.inl ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      by_cases hin : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) (word d'.dmem
          (GrowOne.selfOf st1.data + BitVec.ofNat 64 8) + BitVec.ofNat 64 i)
      · exact .inr (.inl hin)
      · exact .inr (.inr (.inl (hq.2.1.2.2.2.2.2.2.1 i hi hin)))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ha)))
  obtain ⟨hcapw, hmv, hso, hsvo⟩ := hq
  generalize hp' : word st2.data.dmem (GrowOne.selfOf st1.data + BitVec.ofNat 64 8) = p' at hmv hso
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hmv
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := hso.mono fun a ha => by
    rcases ha with ha | ha | ha | ha | ha
    · exact .inl (by rwa [hdi] at ha)
    · exact .inr (.inl ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      by_cases hin : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) (p' + BitVec.ofNat 64 i)
      · exact .inr (.inl hin)
      · exact .inr (.inr (.inl (m7 i hi hin)))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr ha)))
  -- Bytes of `d0`'s data memory miss the old block; those of `st1` miss the new one outside the old.
  have hd0old : ∀ x, (d0.get? x).isSome → ¬InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) x :=
    fun x hx hin => by rw [hold x hin] at hx; exact absurd hx (by decide)
  have hnewd0 : ∀ i < GrowOne.newCap 8 st1.data * 8, d0.get? (p' + BitVec.ofNat 64 i) = none := fun i hi => by
    by_cases hin : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) (p' + BitVec.ofNat 64 i)
    · exact hold _ hin
    · exact fresh0 hpre hfx1.fr hk1 (not_inRange_of_apart m4 m2 hbw hi) (m7 i hi hin)
  have hnc4 : 4 ≤ GrowOne.newCap 8 st1.data := by
    show 4 ≤ max (GrowAmortized.minNZ 8) (max (2 * GrowOne.capOf st1.data) (GrowOne.capOf st1.data + 1))
    rw [show GrowAmortized.minNZ 8 = 4 from rfl]; omega
  have hp'x : ∀ x, (d0.get? x).isSome → x ≠ p' := fun x hx e => by
    have := hnewd0 0 (by omega)
    rw [BitVec.add_zero, ← e] at this; rw [this] at hx; exact absurd hx (by decide)
  have hp0x : ∀ x, (d0.get? x).isSome → GrowOne.osz 8 st1.data ≠ 0 → x ≠ GrowOne.ptrOf st1.data := fun x hx hn e => by
    refine hd0old x hx ?_
    rw [e]; unfold InRange; rw [BitVec.sub_self]; simp; omega
  have hkm2 : Kept m.dmem st2.data.dmem := fun x hx =>
    hcfo.kept x (hd0old x (hk0 x hx)) hx
  have hcf2 : CallFrame m (F m) (ws m) st2.data := CallFrame.rebase hcfo rfl hkm2
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun x hx =>
    hXw x.1 (by have := fws_off m x hx; omega) (by have := fws_off m x hx; omega)
  have hlv2 : ∀ x, (d0.get? x).isSome → live st2.data.dmem x = live st1.data.dmem x := fun x hx =>
    m11 x (fun hn => hp0x x hx hn) (hp'x x hx)
  have hfx2 : KFix m d0 st2 := KFix.stepD hpre hfx1 hcf2 hfw2 hf2 (fun a ha => by
      rcases ha with ha | ha | ha | ha | ha
      · refine .inl (.inl ?_)
        rw [inRange_iff (by omega), hF144] at ha
        rw [inRange_iff (by omega)]; omega
      · exact .inl (.inr (.inr (.inr (hold a ha))))
      · exact .inr ha
      · exact .inl (.inr (.inr (.inl ha)))
      · exact .inl (xk_win hpre d0 (by omega) (by omega) ha))
    hlv2 (fun x hx => hsvo.2.1 x (hd0old x hx) (hfx1.kd x hx))
  have hrsp2 : rspOf st2.data = F m := by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _
  have wst2 : ∀ o, o + 8 ≤ 944 → 32 ≤ o → (160 ≤ o ∨ o + 8 ≤ 144) →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 => (hf2.word (hXw o ho h2)).trans (keepw o ho h1)
  have wst21 : ∀ o, o + 8 ≤ 944 → (160 ≤ o ∨ o + 8 ≤ 144) →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h2 => hf2.word (hXw o ho h2)
  have hqn := hsf.kb.nw
  unfold NoWrap at hqn
  have hqm1 : Mapped st1.data.dmem q (16 * nCols) := hsf.kb.map.of_kept (hm1.kept hwf)
  -- The old block apart from the kappas' block.
  have holdq : ∀ a, InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) a → ¬InRange q (16 * nCols) a :=
    fun a ha hq => by
      unfold GrowOne.osz at ha
      split at ha
      · exact absurd ha (by simp [InRange])
      · rename_i hc0
        rw [hcapE] at hc0 ha
        rw [hptrE] at ha
        obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hcv.own hc0
        obtain ⟨i, hi, rfl⟩ := in_off' ha
        exact not_inRange_of_apart o7 o4 hsf.kb.nw hi hq
  have qX : ∀ i < 16 * nCols, ¬X (q + BitVec.ofNat 64 i) := fun i hi hx => by
    rcases hx with hx | hx | hx | hx | hx
    · obtain ⟨i', hi', he⟩ := in_off' hx
      have := hSm hk0 i' hi'; rw [← he, hsf.q0 i hi] at this; exact absurd this (by decide)
    · exact holdq _ hx (inRange_add hsf.kb.nw hi)
    · have := hqm1 i hi; rw [hx] at this; exact absurd this (by decide)
    · exact not_inRange_of_apart hsf.kb.rg hsf.kb.nw hbw hi hx
    · obtain ⟨i', hi', he⟩ := in_off' hx
      have := hWm0 i' (by omega); rw [← he, hsf.q0 i hi] at this; exact absurd this (by decide)
  have qlim : ∀ i < 16 * nCols, ¬∃ x ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 32, 48)],
      (Fb m).toNat + x.2.1 ≤ (q + BitVec.ofNat 64 i).toNat ∧ (q + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 :=
    fun i hi => lim_miss hpre hk0 (by decide) (hsf.q0 i hi)
  have hqp' : q ≠ p' := fun e => by
    subst e
    by_cases hin : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) (q + BitVec.ofNat 64 0)
    · exact holdq _ hin (inRange_add hsf.kb.nw (by decide))
    · have := m7 0 (by omega) hin; have h2 := hqm1 0 (by decide); rw [this] at h2; exact absurd h2 (by decide)
  have hqp0 : GrowOne.osz 8 st1.data ≠ 0 → q ≠ GrowOne.ptrOf st1.data := fun hn e => by
    refine holdq q ?_ (by have := inRange_add hsf.kb.nw (i := 0) (by decide); rwa [BitVec.add_zero] at this)
    rw [e]; unfold InRange; rw [BitVec.sub_self]; simp; omega
  have hlvq : live st2.data.dmem q = live st.data.dmem q := (m11 q hqp0 hqp').trans (hlv1 q)
  have hkb2 : Kb m d0 q st2.data.dmem := (hsf.kb.keep f1 qlim (hlv1 q)).keep hf2 qX (m11 q hqp0 hqp')
  have hks2 : KsAt st2.data.dmem q (ksOf m) := (hsf.ks.keep f1 (by rw [ks_len]; exact qlim)).keep hf2
    (by rw [ks_len]; exact qX)
  have hnc64 : GrowOne.newCap 8 st1.data < 2 ^ 64 := by have := hP.fit; omega
  have hcap2 : capAt st2.data.dmem (F m + 144#64) = GrowOne.newCap 8 st1.data := by
    unfold capAt; rw [← hdi, hcapw, lt64 hnc64]
  have hptr2 : PushKit.ptrAt st2.data.dmem (F m + 144#64) = p' := by
    unfold PushKit.ptrAt; rw [← hdi]; exact hp'
  have hfit := hP.fit
  have hcv2 : CV d0 q (GrowOne.newCap 8 st1.data) p' (cmt (ksOf m) j) st2.data.dmem := by
    refine ⟨by rw [hfull]; rw [← hcapE]; show _ ≤ max _ _; omega, by omega, fun h0 => by omega, fun _ => ⟨m1, m9, m3,
      m2, m4, hnewd0, LeafCoord.apart_of_notIn (by omega) (by decide) m2 fun i hi hin => ?_⟩, fun i hi => ?_⟩
    · by_cases ho : InRange (GrowOne.ptrOf st1.data) (GrowOne.osz 8 st1.data) (p' + BitVec.ofNat 64 i)
      · exact holdq _ ho hin
      · obtain ⟨i', hi', he⟩ := in_off' hin
        have := hqm1 i' hi'; rw [← he, m7 i hi ho] at this; exact absurd this (by decide)
    · have hc0 : capAt st.data.dmem (F m + 144#64) ≠ 0 := by rw [← hfull]; omega
      obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hcv.own hc0
      unfold NoWrap at o4
      have hosz : GrowOne.osz 8 st1.data = capAt st.data.dmem (F m + 144#64) * 8 := by
        unfold GrowOne.osz; rw [hcapE]; simp [hc0]
      have hi8 : 8 * i + 8 ≤ capAt st.data.dmem (F m + 144#64) * 8 := by rw [← hfull]; omega
      have hnew : capAt st.data.dmem (F m + 144#64) * 8 ≤ GrowOne.newCap 8 st1.data * 8 := by
        rw [← hcapE]; show _ ≤ max _ _ * 8; omega
      rw [word_move ((o3.of_kept (hm1.kept hwf)).shift (o := 8 * i) (n' := 8) (by omega)) fun x hx => by
        rw [off2, off2, ← hptrE]
        exact m6 _ (by rw [hosz]; omega)]
      rw [f1.word fun x hx => lim_miss hpre hk0 (by decide) (by rw [off2]; exact o6 _ (by omega))]
      exact hcv.val i hi
  have hkq2 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], reg st2.data r = reg st.data r := fun r hr =>
    (hcs2 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans
      (reg_all hm1 a3kp (by simp at hr ⊢; omega))
  have hlen2 : lenAt st2.data.dmem (F m + 144#64) = lenAt st.data.dmem (F m + 144#64) := by
    unfold lenAt; rw [off2]; exact congrArg BitVec.toNat (wst2 160 (by omega) (by omega) (.inl (by omega)))
  have hfs2 : FSk m d0 q (cmt (ksOf m) j) st2 := ⟨hrsp2, hfx2, hsf.q0,
    (wst2 64 (by omega) (by omega) (.inr (by omega))).trans hsf.w64, hkb2, hks2, by rw [hcap2, hptr2]; exact hcv2,
    hlen2.trans hsf.len,
    (hkq2 .r12 (by simp)).trans hsf.r12, (hkq2 .rbp (by simp)).trans hsf.rbp, (hkq2 .r15 (by simp)).trans hsf.r15⟩
  -- Back from `grow_one` to the push.
  have hk2 := hfx2.cf.kept
  let E2 := Env.ofMachine st2.data [(Fb m, 960)] (fun _ => 0) 0
  have hwf2 : E2.WF := wf0 hpre hk2
  have hrsp2' : st2.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hrsp2, fb16]
  have hal := fb_al hpre
  have hm2 : Match E2 SF st2.data := by match_with using [SF] [hrsp2'] [hal]
  ok_split f389_ok with b1kp b1ax b1dx b1si b1sp b1mem b1rg
  walk_open hp f389 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hww3 : writesWithin f389.S0 [] = true := by rw [writesWithin, b1mem]; rfl
  have hfs3 := FSk.walk hpre hfs2 (R := [(Fb m, 960)]) rfl hm3 hwf2 hww3 (by decide) (by decide)
    (avoid_of (ws_off' m) (by omega) rfl) (avoid_of (fws_off' m) (by omega) rfl) (avoid_of (fsW_off _ m) (by omega) rfl)
    (((reg_of hm3 b1sp).trans (eval_ptr rfl 16)).trans (fb16 m)) (reg_all hm3 b1kp (by simp))
    (reg_all hm3 b1kp (by simp)) (reg_all hm3 b1kp (by simp))
  have f3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (frR hm3 hwf2 hww3 (r := 0) rfl (by decide)).mono fun _ ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  have w3 : ∀ a, word st3.data.dmem a = word st2.data.dmem a := fun a => f3.word fun _ _ h => h
  have hld2 : ∀ o, o + 8 ≤ 944 → E2.load 0 (o + 16) 8 = word st2.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => ld0 hpre hk2 ho
  have hw1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym f375.S3.mem 0 (o + 16) 8).eval (EC m q j st (Host.addrOf (k + 389)).toBitVec) := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a3rg]; rfl) rfl (by omega)
  have hkq3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st3.data r = reg st1.data r := fun r hr =>
    (reg_all hm3 b1kp hr).trans (hcs2 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl))
  refine .done _ ⟨hpc3, hj, hev, hfs3, ?_, ?_, ?_, ?_, reg_of hm3 b1si, ?_, ?_, ?_⟩
  · unfold capAt; rw [w3, show F m + 144#64 = F m + 144#64 from rfl]
    rw [show (word st2.data.dmem (F m + 144#64)).toNat = capAt st2.data.dmem (F m + 144#64) from rfl, hcap2, hfull]
    rw [← hcapE]; show _ < max _ _; omega
  · rw [w3, show F m + 24#64 = F m + BitVec.ofNat 64 24 from rfl, wst21 24 (by omega) (.inr (by omega)),
      hw1 24 (by omega), a3w40]
    exact h.r14
  · refine (hkq3 .rbx (by simp)).trans ((reg_of hm1 a3bx).trans ?_)
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 16) = _
    rw [show st.data.regs.get64 .rcx = _ from h.rcx]; simp only [BinOp.apply, low_W64, ext_W64]
    rw [off2]; congr 2
  · exact (hkq3 .r14 (by simp)).trans ((reg_of hm1 a3r14).trans l18)
  · refine (reg_of hm3 b1dx).trans ?_
    refine (hld2 16 (by omega)).trans ?_
    rw [wst21 16 (by omega) (.inr (by omega)), hw1 16 (by omega), a3w32]
    exact h.rdx
  · exact (hkq3 .r13 (by simp)).trans ((reg_all hm1 a3kp (by simp)).trans h.r13)
  · refine (reg_of hm3 b1ax).trans ?_
    refine (hld2 152 (by omega)).trans ?_
    unfold PushKit.ptrAt; rw [w3, off2]

end

end X86.Pilot.LayoutOf
