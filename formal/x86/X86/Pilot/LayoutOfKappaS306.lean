module

public import X86.Pilot.LayoutOfKappaKit3
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: to `col_kappa_sources` and back

From block 42: the values `[0, log_mem, taus]` stored at 504, `col_kappa_sources(log_bytecode)` into the frame's
144 (`stepK306`, to `A318`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

theorem fb8 {m : MachineData} (hpre : Pre m) : Fb m + BitVec.ofNat 64 8 = F m - 8#64 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), g2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    toNat_below (by omega), g1]
  omega

/-- `KFix` at block 42, `d0` its memory. -/
theorem kfix42 {k : Nat} {m : MachineData} {st : MachineState} (h : At42 k m st) : KFix m st.data.dmem st :=
  ⟨h.cf, h.fw, SameOutside.of_eq rfl _, fun _ _ => rfl, h.bd, h.cf.kept, Kept.refl _⟩

/-- The frame's byte `o + j` is data memory. -/
theorem frame_some {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o j : Nat}
    (hoj : o + j < 944) : (d.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome := by
  rw [off2, ← Fb_add]
  exact (frameM hpre hk).1 _ (by omega)

/-- **To `col_kappa_sources` and back.** -/
theorem stepK306 {k : Nat} (hp : Placed code k) (hck : Spec (Labels.label ckL) ColKappa.Pre ColKappa.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (h : At42 k m st) :
    Eventually (stepX) (fun st' => ∃ blk, A318 k m st.data.dmem blk st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 318)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  walk_open hp k306 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split k306_ok with a1kp a1bx a1di a1si a1sp a1ra a1w0 a1w1 a1wt a1ww a1rg
  have hfx1 : KFix m st.data.dmem st1 := KFix.walk hpre (kfix42 h) hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega)
  have hk1 := hfx1.cf.kept
  have hld : ∀ o, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => ld0 hpre hk ho
  have hfw0 : ∀ o v, (o, v) ∈ fws m → E.load 0 (o + 16) 8 = v := fun o v hov =>
    (hld o (by have := fws_off m _ hov; omega)).trans (h.fw _ hov)
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hdi1 : reg st1.data .rdi = F m + 144#64 := ((reg_of hm1 a1di).trans (eval_ptr rfl 160)).trans (Fb_add m 144)
  have hsi1 : reg st1.data .rsi = lbOf m :=
    (reg_of hm1 a1si).trans (hfw0 72 _ (by simp [fws]))
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m) := (hfx1.bd.fr.trans hfx1.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre hfx1.bd hfx1.k0 a hx).2.2.2
  have hP : ColKappa.Pre st1.data :=
    ckPre hpre hfr1 hk1 (hfx1.cf.df.trans hpre.df) hsp1 hdi1
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hW1n : (MallocKit.W 32 st1.data).toNat = (F m).toNat - 8 - (stack + 32) := by
    unfold MallocKit.W; rw [toNat_below (by omega), hs1]
  have hW1 : (MallocKit.W 32 st1.data).toNat + (stack + 32) ≤ (F m).toNat - 8 := by omega
  -- What the callee may write.
  let X : BitVec 64 → Prop := fun a => InRange (F m + 144#64) 24 a ∨ st1.data.dmem.get? a = none ∨
    InRange base size a ∨ InRange (MallocKit.W 32 st1.data) (stack + 32) a
  have hXm : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 144 ∨ 168 ≤ o) → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho hoo j hj hx => by
      rcases hx with hx | hx | hx | hx
      · exact word_miss hpre (lo := 144) (hi := 168) hoo (by omega) (by omega) (by omega) j hj hx
      · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
      · exact word_reg hpre ho j hj hx
      · exact word_low hpre ho hW1 j hj hx
  refine CallFrame.step hfx1.cf hpc1 hck hP (X := X) (fun d' hq => ⟨hq.2.2.2.2.2.2.2.1.mono fun a ha => ?_,
    hq.2.2.2.2.2.2.2.2⟩) (fun p hp j hj => hXm p.1 (ws_off m p hp).2 (.inr (by have := ws_off m p hp; omega)) j hj)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · rcases ha with ha | ha | ha | ha
    · exact .inl (by unfold ColKappa.outOf at ha; rwa [hdi1] at ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inr (.inl (hq.2.2.2.2.1.2.1 i hi))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hq
  have hO : ColKappa.outOf st1.data = F m + 144#64 := hdi1
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := c8.mono fun a ha => by
    rcases ha with ha | ha | ha | ha
    · exact .inl (by rwa [hO] at ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inr (.inl (c5.2.1 i hi))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
  have hbw := AllocModel.base_nw
  have hblk0 : ∀ i < 3792, st.data.dmem.get? (ColKappa.blk st1.data st2.data + BitVec.ofNat 64 i) = none :=
    fun i hi => fresh0 hpre hfx1.fr hk1 (not_inRange_of_apart c5.2.2.2 c5.1 hbw hi) (c5.2.1 i hi)
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun p hp j hj =>
    hXm p.1 (by have := fws_off m p hp; omega) (fws_off m p hp).2.2 j hj
  refine .done _ ⟨ColKappa.blk st1.data st2.data, ⟨hpc2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsp2, hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← fb8 hpre, off2, fb16]
  · refine KFix.step hpre hfx1 hcf2 hfw2 hf2 (fun a ha => ?_) (fun q hq => c6.2 q fun e => ?_)
      (hfx1.kd.trans c9.2.1)
    · rcases ha with ha | ha | ha | ha
      · refine .inl (.inl ?_)
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
        have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
        unfold NoWrap at hwn
        rw [inRange_iff (by omega)]; omega
      · exact .inr ha
      · exact .inl (.inr (.inr (.inl ha)))
      · refine .inl (.inl ?_)
        have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
        unfold NoWrap at hwn
        rw [inRange_iff (by omega)] at ha
        rw [inRange_iff (by omega)]
        omega
    · have := c5.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hq; exact absurd hq (by decide)
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hs
    rw [hf2.word fun j hj => hXm (504 + 8 * s) (by omega) (.inr (by omega)) j hj, ← Fb_add,
      hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)]
    rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | rfl | h2
    · rw [show 504 + 8 * 0 + 16 = 520 from rfl, a1w0]; rfl
    · rw [show 504 + 8 * 1 + 16 = 528 from rfl, a1w1]
      exact hfw0 232 _ (by simp [fws, srcVal])
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
      have ht := List.all_eq_true.mp a1wt t (List.mem_range.mpr (by omega))
      rw [beq_iff_eq] at ht
      rw [show 504 + 8 * (t + 2) + 16 = 536 + 8 * t by omega, ht, show 472 + 8 * t = (456 + 8 * t) + 16 by omega]
      exact (hfw0 (456 + 8 * t) (BitVec.ofNat 64 (tauOf m t))
        (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩))).trans
        (by simp [srcVal])
  · exact (hcs2 .rbx rfl).trans (((reg_of hm1 a1bx).trans (eval_ptr rfl 160)).trans (Fb_add m 144))
  · have hlb : ColKappa.lbOf st1.data = lbOf m := hsi1
    refine ⟨by rw [← hO]; exact c1, by unfold ColKappa.blk; rw [hO, off2],
      by rw [← c2, hO, off2], c3, c5.1, hblk0, c5.2.2.1, c5.2.2.2, c6.1, fun j hj => ?_⟩
    rw [← hlb]; exact c7 j hj

end

end X86.Pilot.LayoutOf
