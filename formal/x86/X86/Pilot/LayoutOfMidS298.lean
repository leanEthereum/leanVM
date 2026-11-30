module

public import X86.Pilot.LayoutOfMidFin

/-!
# `cpu::layout::layout_of`: the row's `free` (`step298`)

Back from the third `table_blocks` (298): the row's capacity is nonzero, so `free` of its buffer, back at 302 with
the body of the tables below `t + 1` (`FR`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (tc3 VF u298 u298_ok capZ)
open X86.Code.F.Layout_layout_of (code jumps)

@[expose] public section

variable [XHost] [AllocModel]

/-- **Back from the third `table_blocks`**: `free` of the row. -/
theorem step298 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} (st : MachineState) (h : Mid k m t d0 3 st) :
    Eventually stepX (fun s => FR k m t s ∨ TOut k m t s) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 302)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.mr.r13
  have hal := fb_al hpre
  have hm : Match E VF st.data := by match_with using [VF] [hrsp, hr13] [hal]
  ok_split u298_ok with a0sp a0r13 a0kp a0ww a0rg a1kp a1di a1sp a1r13 a1ra a1ww a1rg
  have hpc : st.pc = Host.addrOf (k + 298) := h.pc
  have hrow := h.ms.row
  have hrc := hrow.cap
  have hwp := widths_pos h.ms.t6
  have l360 : E.load 0 360 8 = BitVec.ofNat 64 (rowC m st.data.dmem) := by
    rw [show 360 = 344 + 16 from rfl, ld0 hpre hk (by omega_only [])]
    unfold rowC
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpos : 0 < rowC m st.data.dmem := by omega_only [hrc, hwp]
  have hlt : rowC m st.data.dmem < 2 ^ 64 := by unfold rowC; exact BitVec.isLt _
  walk_open hp u298 hwf hpc hm [l360] [hpos, hlt] as st1 hm1 hc1 hpc1
  · have hl : limOk [(0, 8, 16)] = true := by decide
    have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
    have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
    unfold NoWrap at hwn
    have hXb : ∀ a : BitVec 64, (∃ q ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
        (Fb m).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + q.2.2) →
        (F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat := fun a ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega_only [h1, h2, g1, g2, g3, g5]
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq f1 fun i hi hx => by
      have := hpre.wG
      unfold Apart at this
      have hbw := AllocModel.base_nw
      unfold NoWrap at hbw
      have h2 := hXb _ hx
      rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at h2
      omega_only [this, h2, hi, g0, g1, g3, g5]
    have hX : LowW m (fun a => ∃ q ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
        (Fb m).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + q.2.2) := fun a ha => by
      have := hXb a ha
      refine ⟨?_, by omega_only [this]⟩
      rw [inRange_iff (by omega_only [hwn])]
      omega_only [this, g0, g1, g3, g5]
    have hms1 := h.ms.keepF hpre hX f1 (hm1.kept hwf) hlv1
    have hcf1 : CallFrame m (F m) (ws m) st1.data :=
      cf_unsh (CallFrame.walk1 (cf_sh h.cf) hm1 hwf a1ww rfl (by simp [wordsAvoid, wsh, ws]) (limOk_r hl))
    have hfw1 : WordsAt st1.data.dmem (F m) (fws m) := of_wsh (WordsAt.walk1 (wsh_of h.fw) hm1 hwf a1ww rfl
      (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (limOk_r hl))
    have hod1 : ∀ i < 6, st1.data.dmem.get? (F m + BitVec.ofNat 64 (440 + i)) = some (UInt8.ofNat i) := fun i hi => by
      rw [f1 _ fun hx => by
        have := hXb _ hx
        rw [toNat_add_ofNat _ _ (by omega_only [g1, g4, hi])] at this
        omega_only [this]]
      exact h.od i hi
    have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
    have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
      rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega_only [g1, g3, g5])]
    have hr1 := hms1.row
    have hdi : reg st1.data .rdi = rowP m st1.data.dmem := by
      refine (reg_of hm1 a1di).trans ((h.mr.r14).trans ?_)
      unfold rowP
      exact (f1.word fun i hi hx => by
        have := hXb _ hx
        rw [show (352#64 : BitVec 64) = BitVec.ofNat 64 352 from rfl, off2,
          toNat_add_ofNat _ _ (by omega_only [g1, g4, hi])] at this
        omega_only [this]).symm
    have rF : ∀ b < rowC m st1.data.dmem * 8, m.dmem.get? (rowP m st1.data.dmem + BitVec.ofNat 64 b) = none :=
      fun b hb => fresh_of_kept hms1.k0 (hr1.f0 b hb)
    have eWin : (Alloc.win st1.data).toNat = (F m).toNat - 8 - stack := by
      unfold Alloc.win; rw [toNat_below (by omega_only [hs1, g1, g3, g5]), hs1]
    have wM : Mapped m.dmem (Alloc.win st1.data) (stack + 8) := by
      have he : Alloc.win st1.data = W m + BitVec.ofNat 64 (wN - 936 - 8 - stack) :=
        BitVec.eq_of_toNat_eq (by rw [eWin, toNat_add_ofNat _ _ (by omega_only [g0, g3, g5, hwn])]
                                  omega_only [g0, g1, g3, g5])
      rw [he]; exact hpre.wMap.shift (by omega_only [g5])
    have hrn := hr1.nw
    have hP : FreePre st1.data := by
      have hwG := hpre.wG
      unfold Apart at hwG
      refine ⟨⟨by omega_only [hs1, g1, g3, g5], wM.of_kept hms1.kp, by unfold NoWrap; omega_only [eWin, g1, g3, g4, g5],
        by unfold Apart; omega_only [eWin, hwG, g0, g1, g3, g5], hcf1.df.trans hpre.df⟩,
        .inr ⟨rowC m st1.data.dmem * 8, ?_⟩⟩
      rw [hdi]
      exact ⟨hr1.lv, hr1.map, hr1.nw, hr1.rg,
        fresh_ap rF hr1.nw (by omega_only [hrc, hwp, hr1.cap]) wM (by omega_only [])⟩
    have hlvb : live st1.data.dmem (reg st1.data .rdi) = some (rowC m st1.data.dmem * 8) := by rw [hdi]; exact hr1.lv
    have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hr1.ne
    have hFw : ∀ o, o + 8 ≤ 944 → ∀ j < 8,
        ¬(InRange (reg st1.data .rdi) (rowC m st1.data.dmem * 8) (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        InRange (Alloc.win st1.data) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o ho j hj hx => by
      rcases hx with hx | hx | hx
      · rw [hdi] at hx
        have hm' : (m.dmem.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome := by
          rw [off2]
          have := frM hpre (o := o + j) (n := 1) (by omega_only [ho, hj]) 0 (by decide)
          rwa [BitVec.add_zero] at this
        exact notIn_some rF hm' hx
      · exact word_reg hpre ho j hj hx
      · exact word_low hpre ho (by omega_only [eWin, g1, g3, g5]) j hj hx
    refine CallFrame.free hcf1 hpc1 hfree hP (X := fun x => InRange (reg st1.data .rdi) (rowC m st1.data.dmem * 8) x ∨
      InRange base size x ∨ InRange (Alloc.win st1.data) stack x) (Rf := InRange (reg st1.data .rdi)
      (rowC m st1.data.dmem * 8)) (fun d' hq => ?_) (fun p hp' j hj => hFw p.1 (ws_off m p hp').2 j hj)
      fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ (.inl ?_)
    · have h' := hq.2 _ hlvb hnz
      exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
    obtain ⟨-, hl2, hlq, hfr2, hso⟩ := hq.2 _ hlvb hnz
    rw [hdi] at hl2 hlq hfr2 hso hcfo
    have hkm2 : Kept m.dmem st2.data.dmem := fun x hx0 => hcfo.kept x (fun hr => notIn_some rF hx0 hr) hx0
    have hWn : ∀ x, InRange (Alloc.win st1.data) stack x → InRange (W m) wN x ∧ x.toNat < (F m).toNat :=
      fun x hx => by
        rw [inRange_iff (by omega_only [eWin, g1, g3, g4, g5]), eWin] at hx
        refine ⟨?_, by omega_only [hx, g1, g3, g5]⟩
        rw [inRange_iff (by omega_only [hwn])]
        omega_only [hx, g0, g1, g3, g5]
    have hbd : Body m st2.data.dmem (t + 1) := bodyFin hpre hms1 hWn hfr2 hso.2.1 hlq
    have hFw' : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬(InRange (rowP m st1.data.dmem) (rowC m st1.data.dmem * 8)
        (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        InRange (Alloc.win st1.data) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o ho j hj hx =>
      hFw o ho j hj (by rw [hdi]; exact hx)
    have hkq : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st1.data r = reg st.data r := fun r hr =>
      reg_all hm1 a1kp hr
    refine ⟨hpc2, h.ms.t6, by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _, CallFrame.rebase hcfo rfl hkm2,
      hfw1.keep hfr2 fun p hp' j hj => hFw' p.1 (by have := fws_off m p hp'; omega_only [this]) j hj,
      fun i hi => ?_, (hcs2 .r13 rfl).trans (((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160)),
      (hcs2 .rbp rfl).trans ((hkq .rbp (by simp)).trans h.mr.rbp), hbd⟩
    have := hFw' (440 + i) (by omega_only [hi]) 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [hfr2 _ this]
    exact hod1 i hi

/-- **After the row** (302): the next table's head, or block 42 after the last. -/
theorem step302 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (h : FR k m t st) : Eventually stepX (TOut k m t) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.t6
  obtain ⟨⟨c, S, sp⟩, hw, hok⟩ :=
    LayoutOfTurnWalks.famM (n := 6) (f := fun t => run code jumps tc3 302 (LayoutOfTurnWalks.T302 t))
      (P := LayoutOfTurnWalks.ok302) LayoutOfTurnWalks.t302_ok ht6
  ok_split (show _ from by unfold LayoutOfTurnWalks.ok302 at hok; exact hok) with a0c a0s a1bp a1sp a1r13 a1ww a1rg
  change c = [] at a0c
  change sp = _ at a0s
  subst a0c a0s
  have hk := h.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 302)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.r13
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 t := h.rbp
  have hal := fb_al hpre
  have hm : Match E (LayoutOfTurnWalks.T302 t) st.data := by
    match_with using [LayoutOfTurnWalks.T302] [hrsp, hr13, hrbp] [hal]
  walk_open hp hw hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hmem : st1.data.dmem = st.data.dmem := mem_nil hf
  have hsp1 : rspOf st1.data = F m := ((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m)
  have hr131 : reg st1.data .r13 = F m + 160#64 := ((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160)
  have hbp1 : reg st1.data .rbp = BitVec.ofNat 64 (t + 1) := reg_of hm1 a1bp
  have hcf1 : CallFrame m (F m) (ws m) st1.data := ⟨by rw [hmem]; exact h.cf.words, (hm1.df).trans h.cf.df,
    by rw [hmem]; exact h.cf.kept⟩
  have hfw1 : WordsAt st1.data.dmem (F m) (fws m) := by rw [hmem]; exact h.fw
  have hod1 : ∀ i < 6, st1.data.dmem.get? (F m + BitVec.ofNat 64 (440 + i)) = some (UInt8.ofNat i) := by
    rw [hmem]; exact h.od
  have hbd1 : Body m st1.data.dmem (t + 1) := by rw [hmem]; exact h.bd
  refine .done _ ?_
  have hpc1' : st1.pc = Host.addrOf (k + if t + 1 = 6 then 306 else 50) := hpc1
  by_cases h6 : t + 1 = 6
  · simp only [h6, ite_true] at hpc1'
    exact .inr ⟨h6, hpc1', hsp1, hcf1, hfw1, by rw [← h6]; exact hbd1⟩
  · simp only [h6, ite_false] at hpc1'
    exact .inl ⟨by omega_only [ht6, h6], hpc1', by omega_only [ht6, h6], hsp1, hbp1, hr131, hcf1, hfw1, hod1, hbd1⟩

end

end X86.Pilot.LayoutOf
