module

public import X86.Pilot.ProjS149
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: a part's buffer freed

`w144`: a part without a buffer goes to the next part (or the last free); else `free(ptr)` (its block live and owned:
not freed before, apart from the parts before), to `A149` (`step144`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Pilot.DispatchKit (apart_of_notIn)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A part at the frees' head.** -/
theorem step144 {D k : Nat} {X : PIx} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (h : Pre D X m) {p c q : BitVec 64} {d0 : DataMem} (hP : Parts X m d0 p)
    (hR : RowsB m p c q d0) {b : Nat} {st : MachineState} (hF : F144 D k X m p c q d0 b st) :
    Eventually stepX (fun st' => F144 D k X m p c q d0 (b + 1) st' ∨ C160 D k X m p c q d0 st' ∨
      A149 D k X m p c q d0 b st') st := by
  have hN := nums h
  have zR := hN.zR
  have z456 := hN.z456
  have bN := hN.bN
  have kN := hN.kN
  have r8 := hN.r8
  have hw := h.wNw
  unfold NoWrap at hw
  obtain ⟨b0m, b0n, b0g, b0r, -⟩ := reg0 h
  have b0m' := b0m.of_kept hF.fs.cf.kept
  have hb := hF.lt
  have tC := h.totC
  obtain ⟨-, hFa, -⟩ := hP.arr (by omega)
  have pnw := hFa.1
  unfold NoWrap at pnw
  have eA : (p + BitVec.ofNat 64 (24 * b)).toNat = p.toNat + 24 * b := toNat_add_ofNat _ _ (by omega)
  have aN : NoWrap (p + BitVec.ofNat 64 (24 * b)) 16 := by unfold NoWrap; omega
  have ain : ∀ j < 16, InRange p (24 * tot m) (p + BitVec.ofNat 64 (24 * b) + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (inRange_iff hFa.1).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have aM : Mapped st.data.dmem (p + BitVec.ofNat 64 (24 * b)) 16 := fun j hj =>
    hF.fs.kept _ (mapped_in hFa.2.2.1 (ain j hj)) (arr_nf hP (by omega) (ain j hj))
  have a0 : ∀ j < 16, m.dmem.get? (p + BitVec.ofNat 64 (24 * b) + BitVec.ofNat 64 j) = none := fun j hj =>
    fresh_none hFa (ain j hj)
  let E := Env.ofMachine st.data [(B m, 168), (p + BitVec.ofNat 64 (24 * b), 16)] (fun _ => 0)
    (Host.addrOf (k + 149)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m', b0n⟩, ⟨aM, aN⟩, trivial⟩
    (List.pairwise_pair.2 (apart_ns (n := 16) (k := 168) (by decide) (by decide) a0 b0m).symm)
  have hm : Match E S144 st.data := by
    have h0 : Match E (init [168, 16] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.fs.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
        trivial
    refine h0.withAlias (x := .reg .rbx) (r := 1) (o := 8) ?_
    rw [Env.base_eq (b := p + BitVec.ofNat 64 (24 * b)) (n := 16) rfl]
    show st.data.regs.get64 .rbx = _
    rw [hF.rbx, BitVec.add_assoc, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have hcap : E.load 1 0 8 = pcap d0 p b := by
    rw [load_eq (r := 1) rfl aM (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fs_word h hP hR hF.fs (by omega) hb (o := 0) (by decide)
  have hptr : E.load 1 8 8 = pptr d0 p b := by
    rw [load_eq (r := 1) rfl aM (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fs_word h hP hR hF.fs (by omega) hb (o := 8) (by decide)
  have hdec : BinOp.apply .sub .W64 (E.regs .r14) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (tot m - (b + 1)) := by
    rw [show E.regs .r14 = _ from hF.r14, subN (by omega) (by omega_only [tC]),
      show tot m - b - 1 = tot m - (b + 1) by omega]
  have hc64 := (pcap d0 p b).isLt
  ok_split w144_ok with a_k a_bx a_sp a_14 a_mem a_rg b_cs b_k b_di b_sp b_ret b_ww b_rg
  refine walk_then hp w144 hwf (by walk_ret) hF.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  rotate_left 2
  · -- A buffer: `free`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
    rw [hcap, eqN] at hc1
    simp only [decide_eq_false_iff_not] at hc1
    have hc0 : pcap d0 p b ≠ 0 := fun e => hc1 (by rw [e]; rfl)
    have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf b_ww (r := 0) (sz := 168) (lo := 0) (hi := 8) rfl (b0n.mono (by decide))
        (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hww
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 b_sp).trans (ptr0 rfl)
    have hdi : reg st1.data .rdi = pptr d0 p b := (reg_of hm1 b_di).trans ((evLoad _ _ _ _).trans hptr)
    have cf1 : CallFrame m (B m) (ws5 m c q) st1.data :=
      X86.Cfg.CallFrame.walk1 hF.fs.cf hm1 hwf b_ww (r := 0) (sz := 168) rfl rfl rfl
    have fK : ∀ a, InRange (B m) 8 a → InRange (K D X m) (Z D X) a := fun a ha =>
      inK h (InRange.mono ha (by decide))
    have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a := live_eq hww fun i hi hx => notK h hi (fK _ hx)
    obtain ⟨hp0, hFp, hlp⟩ := (hP.each b hb).blk hc0
    have hn0 := pos16 hc0
    have self : InRange (pptr d0 p b) (16 * (pcap d0 p b).toNat) (pptr d0 p b) :=
      (inRange_iff hFp.1).mpr ⟨Nat.le_refl _, by omega⟩
    have hne : ∀ b' < b, pcap d0 p b' ≠ 0 → pptr d0 p b ≠ pptr d0 p b' := fun b' hb' hc' e => by
      obtain ⟨-, hF', -⟩ := (hP.each b' (by omega)).blk hc'
      have self' : InRange (pptr d0 p b') (16 * (pcap d0 p b').toNat) (pptr d0 p b') :=
        (inRange_iff hF'.1).mpr ⟨Nat.le_refl _, by have := pos16 hc'; omega⟩
      exact part_nf hP (Nat.le_refl b) hb hc0 self ⟨b', hb', hc', by rw [e]; exact self'⟩
    have pM : Mapped st1.data.dmem (pptr d0 p b) (16 * (pcap d0 p b).toNat) := fun i hi => by
      have hin : InRange (pptr d0 p b) (16 * (pcap d0 p b).toNat) (pptr d0 p b + BitVec.ofNat 64 i) :=
        (inRange_iff hFp.1).mpr (by have := hFp.1; unfold NoWrap at this; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      exact hk1 _ (hF.fs.kept _ (hFp.2.2.1 i hi) (part_nf hP (Nat.le_refl b) hb hc0 hin))
    have eWin : (Alloc.win st1.data).toNat = (B m).toNat - stack := by
      unfold Alloc.win
      rw [toNat_below (by rw [hsp1, bN]; omega), hsp1]
    have wM : Mapped m.dmem (Alloc.win st1.data) (stack + 8) :=
      mapped_sub h.wMap h.wNw (by rw [eWin, kN, bN]; omega) (by rw [eWin, kN, bN]; omega)
    have wNw : NoWrap (Alloc.win st1.data) (stack + 8) := by unfold NoWrap; rw [eWin, bN]; omega
    have hlv : live st1.data.dmem (reg st1.data .rdi) = some (16 * (pcap d0 p b).toNat) := by
      rw [hdi, hlv1, hF.fs.lv _ hne, hlp]
    have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hp0
    have hP1 : FreePre st1.data := by
      refine ⟨⟨by rw [hsp1, bN]; omega, wM.of_kept cf1.kept, wNw, ?_, cf1.df.trans h.df⟩,
        .inr ⟨16 * (pcap d0 p b).toNat, ?_⟩⟩
      · have wg := h.wG
        unfold Apart at wg ⊢
        rw [eWin, bN]
        omega
      · rw [hdi]
        exact ⟨by rw [← hdi]; exact hlv, pM, hFp.1, hFp.2.2.2, apart_ns hn0 (by omega) hFp.2.1 wM⟩
    have hwK : ∀ a, InRange (Alloc.win st1.data) stack a → InRange (K D X m) (Z D X) a := fun a ha => by
      have := inN (wNw.mono (by omega)) ha
      rw [eWin, bN] at this
      exact (inRange_iff (by omega)).mpr (by omega)
    have pnone : ∀ a, InRange (reg st1.data .rdi) (16 * (pcap d0 p b).toNat) a → m.dmem.get? a = none :=
      fun a ha => by rw [hdi] at ha; exact fresh_none hFp ha
    refine CallFrame.free cf1 hpc1 hfree hP1 (X := fun a => InRange (reg st1.data .rdi) (16 * (pcap d0 p b).toNat) a ∨
      InRange base size a ∨ InRange (Alloc.win st1.data) stack a)
      (Rf := InRange (reg st1.data .rdi) (16 * (pcap d0 p b).toNat)) (fun d' hq => ?_) (fun w hw' i hi hx => ?_)
      fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ (.inr (.inr ?_))
    · have h' := hq.2 _ hlv hnz
      exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
    · have ho := ws5_le w hw'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have hbn : (B m + BitVec.ofNat 64 (w.1 + i)).toNat = (B m).toNat + (w.1 + i) := frame_nat b0n (by omega)
      rcases hx with hx | hx | hx
      · have := b0m _ (show w.1 + i < 168 by omega)
        rw [pnone _ hx] at this
        exact absurd this (by decide)
      · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
      · have := inN (by rw [eWin, bN]; omega) hx
        rw [hbn, eWin] at this
        omega
    obtain ⟨-, -, hlq, hfr2, hso⟩ := hq.2 _ hlv hnz
    have hkm2 : Kept m.dmem st2.data.dmem := fun a ha =>
      hcfo.kept a (fun hr => by rw [pnone a hr] at ha; exact absurd ha (by decide)) ha
    have hS : SameOutside st.data.dmem st2.data.dmem (fun a => InRange (B m) 8 a ∨
        InRange (reg st1.data .rdi) (16 * (pcap d0 p b).toNat) a ∨ InRange base size a ∨
        InRange (Alloc.win st1.data) stack a) := (hww.trans hfr2).mono fun a ha => ha
    have qK : ∀ a, (m.dmem.get? a = none) → ¬(InRange (B m) 8 a ∨ InRange (Alloc.win st1.data) stack a) :=
      fun a h0 hx => by
        have := mapped_in h.wMap (InRange.mono (hx.elim (fK a) (hwK a)) (by omega))
        rw [h0] at this
        exact absurd this (by decide)
    have rK : ∀ a, InRange (resP m) 24 a → ¬InRange (K D X m) (Z D X) a := fun a ha hk =>
      nboth h.rK h.rNw (h.wNw) ha (InRange.mono hk (by omega))
    have resK : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (resP m + BitVec.ofNat 64 o) =
        word st.data.dmem (resP m + BitVec.ofNat 64 o) := fun o ho => hS.word fun j hj hx => by
      have hin : InRange (resP m) 24 (resP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have := h.rNw
        unfold NoWrap at this
        exact (inRange_iff h.rNw).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      rcases hx with hx | hx | hx | hx
      · exact rK _ hin (fK _ hx)
      · have := mapped_in h.rMap hin
        rw [pnone _ hx] at this
        exact absurd this (by decide)
      · exact nboth h.rG h.rNw base_nw hin hx
      · exact rK _ hin (hwK _ hx)
    have rowsK : ∀ qq < nSeq m, ∀ w < 2 * row m,
        word st2.data.dmem (q + BitVec.ofNat 64 (16 * (qq * row m) + 8 * w)) =
        word st.data.dmem (q + BitVec.ofNat 64 (16 * (qq * row m) + 8 * w)) := fun qq hqq w hw => by
      have hql : qq * row m + row m ≤ nSeq m * row m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hqq
      have hcq := hR.cap
      have hc : c ≠ 0 := fun e => by
        have h0 : c.toNat = 0 := by rw [e]; rfl
        omega
      obtain ⟨-, hFr, -⟩ := hR.blk hc
      have qnw := hFr.1
      unfold NoWrap at qnw
      refine hS.word fun j hj hx => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have hxq : InRange q (c.toNat * 16) (q + BitVec.ofNat 64 (16 * (qq * row m) + 8 * w + j)) :=
        (inRange_iff hFr.1).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      have h0 := fresh_none hFr hxq
      rcases hx with hx | hx | hx | hx
      · exact qK _ h0 (.inl hx)
      · rw [hdi] at hx
        exact hR.npb hc _ (.inr ⟨b, hb, hc0, hx⟩) hxq
      · exact nboth hFr.2.2.2 hFr.1 base_nw hxq hx
      · exact qK _ h0 (.inr hx)
    refine ⟨hpc2, ⟨by rw [hsp2, hsp1], CallFrame.rebase hcfo rfl hkm2,
      (hF.fs.same.trans hS).mono fun a ha => ?_, fun a ha hn => ?_, fun a ha => ?_,
      fun qq hqq w hw => (rowsK qq hqq w hw).trans (hF.fs.rows qq hqq w hw), ?_,
      (resK 8 (by decide)).trans hF.fs.w8, (resK 16 (by decide)).trans hF.fs.w16⟩, hb,
      (hcs2 .rbx rfl).trans ((reg_cs hm1 b_cs rfl).trans hF.rbx),
      (hcs2 .r14 rfl).trans ((reg_cs hm1 b_cs rfl).trans hF.r14),
      (hcs2 .r15 rfl).trans ((reg_cs hm1 b_cs rfl).trans hF.r15)⟩
    · rcases ha with (ha | ha | ha | ha | ha) | (ha | ha | ha | ha)
      · exact .inl ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl ha))
      · exact .inr (.inr (.inr (.inl ha)))
      · exact .inr (.inr (.inr (.inr ((freed_succ hc0).mpr (.inl ha)))))
      · exact .inr (.inr (.inl (fK a ha)))
      · rw [hdi] at ha
        exact .inr (.inr (.inr (.inr ((freed_succ hc0).mpr (.inr ha)))))
      · exact .inr (.inr (.inr (.inl ha)))
      · exact .inr (.inr (.inl (hwK a ha)))
    · have hn' : ¬Freed d0 p b a := fun h' => hn ((freed_succ hc0).mpr (.inl h'))
      have hnb : ¬InRange (reg st1.data .rdi) (16 * (pcap d0 p b).toNat) a := fun h' => by
        rw [hdi] at h'
        exact hn ((freed_succ hc0).mpr (.inr h'))
      exact hso.2.1 a hnb (hk1 a (hF.fs.kept a ha hn'))
    · have hne' : a ≠ reg st1.data .rdi := by rw [hdi]; exact ha b (by omega) hc0
      rw [hlq a hne', hlv1, hF.fs.lv a fun b' hb' => ha b' (by omega)]
    · have := resK 0 (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans hF.fs.w0
  all_goals
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
    obtain ⟨c1, c2⟩ := hc1
    rw [hdec, eqV (by omega_only [tC]) (by decide)] at c1
    rw [hcap, eqN, decide_eq_true_eq] at c2
    have hc0 : pcap d0 p b = 0 := BitVec.eq_of_toNat_eq c2
    have hfs := fs_skip hF.fs hc0 (Match.dmem_eq hm1 hwf a_mem) hm1.df ((reg_of hm1 a_sp).trans (eval_ptr rfl 8))
    have hbx : st1.data.regs.get64 .rbx = p + BitVec.ofNat 64 (24 * (b + 1) + 8) := (reg_of hm1 a_bx).trans (by
      simp only [Sym.eval]
      rw [show E.regs .rbx = _ from hF.rbx, add24, show 24 * b + 8 + 24 = 24 * (b + 1) + 8 by omega])
    have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m - (b + 1)) :=
      (reg_of hm1 a_14).trans (by simp only [Sym.eval]; exact hdec)
    have h15 : st1.data.regs.get64 .r15 = p := (reg_all hm1 a_k (by simp)).trans hF.r15
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact .done _ ((to_next hfs hbx h14 h15 (.inl ⟨hpc1, by omega⟩)).elim .inl fun h' => .inr (.inl h'))
  · simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    exact .done _ ((to_next hfs hbx h14 h15 (.inr ⟨hpc1, by omega⟩)).elim .inl fun h' => .inr (.inl h'))

end

end

end X86.Pilot.Proj
