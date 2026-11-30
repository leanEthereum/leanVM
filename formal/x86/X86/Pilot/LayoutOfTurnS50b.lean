module

public import X86.Pilot.LayoutOfTurnS50

/-!
# `cpu::layout::layout_of`: a turn's `Table::padding`, the step

From the tables' loop head at `t` to back from `Table::padding(t)` (`stepT50`, to `P55`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem fws_off2 (m : MachineData) : ∀ p ∈ fws m, p.1 + 8 ≤ 344 ∨ 368 ≤ p.1 := by
  intro p hp
  simp only [fws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp
  rcases hp with (rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩ <;> simp <;> omega

variable [XHost] [AllocModel]

/-- **`Table::padding(t)`.** -/
theorem stepT50 {k : Nat} (hp : Placed code k) (hpad : Spec (Labels.label padL) Padding.Pre PadPostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (h : AtL3 k m t st) :
    Eventually stepX (P55 k m t st.data.dmem) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.t6
  have hfx := h.tfix
  have hk := hfx.cf.kept
  obtain ⟨⟨c, S, s⟩, hw, hok⟩ := fam t50_ok h.t6
  ok_split (show _ from by unfold ok50 at hok; exact hok) with a0c a0s a1kp a1bx a1si a1di a1bp a1sp a1r13 a1ra a1ww
    a1rg
  change c = [] at a0c
  change s = _ at a0s
  subst a0c a0s
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 55)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.r13
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 t := h.rbp
  have hal := fb_al hpre
  have hm : Match E (T50 t) st.data := by match_with using [T50] [hrsp, hr13, hrbp] [hal]
  walk_open hp hw hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfx1 : TFix m t st.data.dmem st1 := TFix.walkR hpre hfx rfl hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have hk1 := hfx1.cf.kept
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hdi1 : reg st1.data .rdi = F m + 344#64 := ((reg_of hm1 a1di).trans (eval_ptr rfl 360)).trans (Fb_add m 344)
  -- The order's byte `t`.
  have hord : (ordS t).eval E = BitVec.ofNat 64 t := by
    show UnOp.apply (.zext .W8) .W32 (E.load 0 (456 + t) 1) = _
    rw [load1b, show E.base 0 = Fb m from rfl, show E.mem0 = st.data.dmem from rfl,
      show 456 + t = (440 + t) + 16 by omega, Fb_add, h.order t h.t6]
    exact zext_t h.t6
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 t := (reg_of hm1 a1si).trans hord
  have hbx1 : reg st1.data .rbx = BitVec.ofNat 64 t := (reg_of hm1 a1bx).trans hord
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m) := (hfx1.bd.fr.trans hfx1.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre hfx1.bd hfx1.k0 a hx).2.2.2
  have hP : Padding.Pre st1.data := padPre hpre hfr1 hk1 (hfx1.cf.df.trans hpre.df) hsp1 hdi1 h.t6 hsi1
  have hWn : (Padding.W st1.data).toNat = (F m).toNat - 8 - (stack + 1192) := by
    unfold Padding.W; rw [toNat_below (by omega), hs1]
  have hW1 : (Padding.W st1.data).toNat + (stack + 1192) ≤ (F m).toNat - 8 := by omega
  have hO : Padding.outOf st1.data = F m + 344#64 := hdi1
  -- What the callee may write.
  let X : BitVec 64 → Prop := fun a => InRange (F m + 344#64) 24 a ∨ st1.data.dmem.get? a = none ∨
    InRange base size a ∨ InRange (Padding.W st1.data) (stack + 1192) a
  have hXm : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 344 ∨ 368 ≤ o) → ∀ j < 8,
      ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho hoo j hj hx => by
    rcases hx with hx | hx | hx | hx
    · exact word_miss hpre (lo := 344) (hi := 368) hoo ho (by decide) (by decide) j hj hx
    · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
    · exact word_reg hpre ho j hj hx
    · exact word_low hpre ho hW1 j hj hx
  refine CallFrame.step hfx1.cf hpc1 hpad hP (X := X) (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1.mono fun a ha => ?_,
    hq.1.2.2.2.2.2.2.2⟩)
    (fun p hp j hj => hXm p.1 (ws_off m p hp).2 (.inr (by have := ws_off m p hp; omega_only [this])) j hj)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases ha with ha | ha | ha | ha
    · exact .inl (by rwa [hO] at ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
    · exact .inr (.inl ha)
  obtain ⟨⟨c1, c2, c3, c4, c5, -, c7, c8⟩, c9⟩ := hq
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := c7.mono fun a ha => by
    rcases ha with ha | ha | ha | ha
    · exact .inl (by rwa [hO] at ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
    · exact .inr (.inl ha)
  have htO : Padding.tOf st1.data = t := by unfold Padding.tOf; rw [hsi1, BitVec.toNat_ofNat]; omega
  have hnO : Padding.nOf st1.data = widths.getD t 0 := by unfold Padding.nOf; rw [htO]; rfl
  have hcap : Padding.capO st1.data st2.data = rowC m st2.data.dmem := by
    unfold Padding.capO rowC ExtKit.capW; rw [hO]
  have hptr : Padding.ptrO st1.data st2.data = rowP m st2.data.dmem := by
    unfold Padding.ptrO rowP ExtKit.ptrW; rw [hO, off2]
  rw [hnO, hcap] at c2
  rw [hcap] at c3
  rw [hcap, hptr] at c4
  have hw7 : 7 ≤ widths.getD t 0 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by have := h.t6; omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨d1, ⟨d2, d3, d4, d5⟩, d6⟩ := c4 (by omega)
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun p hp j hj =>
    hXm p.1 (by have := fws_off m p hp; omega) (fws_off2 m p hp) j hj
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  refine .done _ ⟨hpc2, h.t6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp2, hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
  · refine TFix.step hpre hfx1 hcf2 hfw2 hf2 (fun a ha => ?_) (fun i hi => ?_) (fun q hq => c9 q (fun e => ?_) hq)
      (hfx1.kd.trans c8.2.1)
    · rcases ha with ha | ha | ha | ha
      · refine .inl (.inr (.inl ?_))
        have e1 : (F m + 344#64).toNat = (F m).toNat + 344 := toNat_add_ofNat _ _ (by omega_only [g1, g4])
        rw [inRange_iff (by omega_only [e1, g1, g4]), e1] at ha
        rw [inRange_iff (by omega_only [e1, g1, g4]), e1]
        omega_only [ha]
      · exact .inr ha
      · exact .inl (.inr (.inr (.inl ha)))
      · refine .inl (.inl ?_)
        rw [inRange_iff (by omega_only [hWn, hs1, g1, g3, g4, g5])] at ha
        rw [inRange_iff (by omega_only [hwn, g5])]
        omega_only [ha, hWn, g0, g1, g3, g5]
    · have := hXm 440 (by decide) (.inr (by decide)) i (by omega_only [hi])
      rwa [off2] at this
    · rw [hptr] at e
      have := d3 0 (by omega)
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hq; exact absurd hq (by decide)
  · exact (hcs2 .rbx rfl).trans hbx1
  · exact (hcs2 .rbp rfl).trans ((reg_of hm1 a1bp).trans rfl)
  · exact (hcs2 .r13 rfl).trans (((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  · refine ⟨?_, c2, c3, d1, d2, fun i hi => fresh0 hpre hfx1.fr hk1 (not_inRange_of_apart d5 d2 hbw hi) (d3 i hi),
      d4, d5, d6, fun i hi => ?_⟩
    · have e : (F m + 360#64 : BitVec 64) = Padding.outOf st1.data + BitVec.ofNat 64 16 := by rw [hO, off2]
      rw [e, c1, hnO]
    · rw [← hptr, c5 i (by rw [hnO]; exact hi)]
      unfold Padding.rowV rowT
      rw [htO]
      rfl

end

end X86.Pilot.LayoutOf
