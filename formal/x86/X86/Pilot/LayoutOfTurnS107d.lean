module

public import X86.Pilot.LayoutOfTurnS107c

/-!
# `cpu::layout::layout_of`: the pull loop's second entry and the push side's `from_iter`

From the pull loop's head at entry 1: entry 1's `C` in slot `at`, the flush's `len` checked, `from_iter` over the push
`C`s into the frame's 80 (`stepT107b`, to `R1`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **The pull loop's second entry and the push side's `from_iter`.** -/
theorem stepT107b {k : Nat} (hp : Placed code k) (hfi : Spec (Labels.label fiL) FI3.Pre FI3PostS) {m : MachineData}
    (hpre : Pre m) {t : Nat} {d0 : DataMem} {i : Nat} (st : MachineState) (h : PL k m t d0 i 1 st) :
    Eventually stepX (R1 k m t d0 i) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hil := h.ilt
  have hk := h.fs.fx.cf.kept
  obtain ⟨he1, hw1, ha16, hC1⟩ := pull_at hpre ht6 hil (e := 1) (by decide)
  obtain ⟨hpl, hpush, hlw, hl16, -, -⟩ := hpre.fl t ht6 i hil
  generalize hA : ((flOf m t i).pull[1]).1 = a at hw1 ha16
  obtain ⟨ls, hw, hok⟩ := famL p1_ok ha16
  rcases ls with _ | ⟨⟨q0, S0, z0⟩, _ | ⟨⟨q1, S1, z1⟩, _ | ⟨⟨q2, S2, z2⟩, _ | ⟨⟨q3, S3, z3⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
  · simp [ok1] at hok
  · simp [ok1] at hok
  · simp [ok1] at hok
  · simp [ok1] at hok
  rotate_left
  · simp [ok1] at hok
  ok_split (show _ from by simp only [ok1] at hok; exact hok) with c0 c1 c2 s0 s1 s2 c3 s3 kp r13 co so ww rg
  ok_split (show _ from by unfold LayoutOfTurnWalks.callOk at co; exact co) with di si sp ra w160 w168 w176
  change z0 = _ at s0
  change z1 = _ at s1
  change z2 = _ at s2
  change z3 = _ at s3
  change q3 = _ at c3
  subst s0 s1 s2 s3 c3
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hlm : Mapped st.data.dmem (flA t i) 456 := by
    have := flMap hpre hk ht6 hil (o := 0) (n := 456) (by omega); rwa [BitVec.add_zero] at this
  obtain ⟨hln, hla⟩ := flNw hpre ht6 hil (o := 0) (n := 456) (by omega) (by decide)
  rw [BitVec.add_zero] at hln hla
  have hfw : Apart (lab (flL t)) (456 * flN.getD t 0) (W m) (wN + 8) := hpre.obW (.fl t) ht6
  have hil' : 456 * (i + 1) ≤ 456 * flN.getD t 0 := Nat.mul_le_mul_left 456 hil
  have hFn' := hFn
  have hln' := hln
  unfold Apart at hfw
  unfold NoWrap at hFn' hln'
  let E := Env.ofMachine st.data [(Fb m, 960), (flA t i, 456)] (fun _ => 0) (Host.addrOf (k + 141)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hlm, hln⟩] [hfw, hil', hla, g0, g2, g3, g5, hFn', hln']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.fs.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hr12 : st.data.regs.get64 .r12 = flA t i := h.r12
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 1 := h.rcx
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 1 := h.rax
  have hal := fb_al hpre
  have hk0 : Kept m.dmem m.dmem := fun _ h => h
  have hpe : ∀ b, b < 64 → E.mem0.get? (E.base 0 + BitVec.ofNat 64 (176 + b)) =
      m.dmem.get? (flA t i + BitVec.ofNat 64 (384 + b)) := fun b hb => by
    rw [show E.base 0 = Fb m from rfl, show 176 + b = (160 + b) + 16 by omega, Fb_add]
    exact h.pe b hb
  have hm : Match E (T107 1 a) st.data := by
    refine Match.withKnownBytes (by match_with using [] [hrsp, hr13, hrcx, hrax] [hal]) fun b hb => ?_
    rw [show 176 + 32 * 1 + b = 176 + (32 + b) by omega, hpe _ (by omega), show 384 + (32 + b) = 416 + b by omega,
      ← off2, get?_of_word ((flMap hpre hk0 ht6 hil (o := 416) (n := 8) (by omega))) hb]
    rw [show 384 + 32 * 1 = 416 from rfl] at hw1
    rw [hw1]
    rfl
  have htag : E.load 0 216 4 = BitVec.ofNat 64 ((flOf m t i).pull[1]).2.tag := by
    refine load4_tag (C.tag_lt5 _) fun b hb => ?_
    rw [show 216 + b = 176 + (40 + b) by omega, hpe _ (by omega), show 384 + (40 + b) = 392 + 32 * 1 + b by omega,
      ← off2]
    exact hC1.tag b hb
  have hfr : SameOutside m.dmem st.data.dmem (Wr m) := (h.fs.fx.bd.fr.trans h.fs.fx.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre h.fs.fx.bd h.fs.fx.k0 a hx).2.2.2
  have hnwr : ∀ b < 456, ¬Wr m (flA t i + BitVec.ofNat 64 b) := fun b hb hx => by
    obtain ⟨ee, hl⟩ := fl_in hil (o := b) (n := 1) (by omega)
    rw [ee] at hx
    have hnwo := hpre.obNw (.fl t) ht6
    rcases hx with hx | hx | hx | hx
    · exact not_inRange_of_apart (hpre.obO (.fl t) ht6) hnwo hpre.oNw (by omega) hx
    · exact not_inRange_of_apart ((hpre.obW (.fl t) ht6).mono (Nat.le_refl _) (by omega)) hnwo
        (hpre.wNw.mono (by omega)) (by omega) hx
    · exact not_inRange_of_apart (hpre.obG (.fl t) ht6) hnwo AllocModel.base_nw (by omega) hx
    · have := hpre.obMap (.fl t) ht6 (456 * i + b) (by omega); rw [hx] at this; exact absurd this (by decide)
  have hlen : E.load 1 448 8 = BitVec.ofNat 64 (flOf m t i).len := by
    rw [load_eq rfl hlm (by omega), ← hlw]
    exact hfr.word fun j hj => by rw [off2]; exact hnwr (448 + j) (by omega)
  walk_open hp hw hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have := cond_of hc1 c0
    rw [tagN_false (j := 1) (C.tag_lt5 _) htag] at this
    exact absurd this (by decide)
  · exfalso
    have := cond_of hc1 c1
    rw [tagN_false (j := 1) (C.tag_lt5 _) htag] at this
    exact absurd this (by decide)
  · exfalso
    have := cond_of hc1 c2
    rw [lenL_false hl16 hlen] at this
    exact absurd this (by decide)
  -- The call.
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf ww (call_lims a ha16).1
    (avoid_of (ws_off m) (by decide) (call_lims a ha16).2.1)
    (by rw [wordsAvoid_wsh, fws_fst]; exact call_fws a ha16) (call_lims a ha16).2.2
  have hk1 := hfx1.cf.kept
  have f1 := frR hm1 hwf ww (r := 0) rfl (by simp)
  have hXw : ∀ x : BitVec 64,
      (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 160, 184), (0, 520 + 24 * a, 544 + 24 * a)],
      (Fb m).toNat + p.2.1 ≤ x.toNat ∧ x.toNat < (Fb m).toNat + p.2.2) →
      ((F m).toNat - 8 ≤ x.toNat ∧ x.toNat < (F m).toNat) ∨
      ((F m).toNat + 144 ≤ x.toNat ∧ x.toNat < (F m).toNat + 168) ∨
      ((F m).toNat + 504 + 24 * a ≤ x.toNat ∧ x.toNat < (F m).toNat + 528 + 24 * a) := fun x ⟨p, hp', h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> simp only at h1 h2 <;> omega
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hdi1 : reg st1.data .rdi = F m + 80#64 := ((reg_of hm1 di).trans (eval_ptr rfl 96)).trans (Fb_add m 80)
  have hsi1 : reg st1.data .rsi = F m + 144#64 := ((reg_of hm1 si).trans (eval_ptr rfl 160)).trans (Fb_add m 144)
  have hW1 : ∀ o v, o + 8 ≤ 944 → loadSym S3.mem 0 (o + 16) 8 = v →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = v.eval E := fun o v ho hv => by
    rw [← Fb_add, hm1.word hwf (r := 0) (sz := 960) (by rw [rg]; rfl) rfl (by omega), hv]
  have hlen16 : (flOf m t i).len ≤ 16 := hl16
  have hcl : ((flOf m t i).push.take (flOf m t i).len).length = (flOf m t i).len := by
    rw [List.length_take, hpl]; omega
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m) := (hfx1.bd.fr.trans hfx1.fr).mono fun x hx =>
    hx.elim id fun hx => (miss_Xk hpre hfx1.bd hfx1.k0 x hx).2.2.2
  have hq0 : word st1.data.dmem (F m + 144#64) = flA t i := (hW1 144 _ (by decide) w160).trans h.r12
  have he0 : word st1.data.dmem (F m + 152#64) =
      flA t i + BitVec.ofNat 64 (24 * ((flOf m t i).push.take (flOf m t i).len).length) := by
    rw [hW1 152 _ (by decide) w168, hcl]
    show BinOp.apply .add .W64 (reg st.data .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 1 448 8)
      (BinOp.apply .mul .W64 (E.load 1 448 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hlen, mulN, addN, mulN, h.r12]
    unfold BinOp.apply
    simp only [low_W64, ext_W64]
    congr 2
    omega
  have hcp0 : word st1.data.dmem (F m + 160#64) = F m + 136#64 :=
    (hW1 160 _ (by decide) w176).trans ((eval_ptr rfl 152).trans (Fb_add m 136))
  have hqn : NoWrap (flA t i) (24 * ((flOf m t i).push.take (flOf m t i).len).length) := by
    rw [hcl]; exact hln.mono (by omega)
  have hcs : ∀ j (hj : j < ((flOf m t i).push.take (flOf m t i).len).length),
      CAt st1.data.dmem (Zr m) (flA t i + BitVec.ofNat 64 (24 * j)) ((flOf m t i).push.take (flOf m t i).len)[j] := by
    intro j hj
    rw [List.getElem_take]
    have hj' : j < (flOf m t i).push.length := by rw [hpl]; rw [hcl] at hj; omega
    refine (hpush j hj').keep hfr1 fun x hz hs hx => ?_
    rcases hx with hx | hx | hx | hx
    · exact hz.2.2.1 hx
    · exact zr_notW hz hpre.wNw hx
    · exact hz.2.1 hx
    · rw [hx] at hs; exact absurd hs (by decide)
  have hdep : C.depthL ((flOf m t i).push.take (flOf m t i).len) ≤ 8 :=
    Nat.le_trans (depthL_take _ _) (hpre.dep t ht6 i hil).1
  obtain ⟨hP, hcsO, hno⟩ := fiPre hpre hk1 hfr1 (hfx1.cf.df.trans hpre.df) hsp1 hdi1 hsi1 hq0 he0 hcp0
    (by rw [hcl]; exact hlen16) hqn hcs hdep fun x hz => ⟨hz.1, hz.2.1, hz.2.2.2.1⟩
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hFF : (FI3.F st1.data).toNat + FI3.nF st1.data = (F m).toNat - 8 := by
    have := (FI3.geo hP).1; rw [hs1] at this; exact this
  have hFW : (W m).toNat ≤ (FI3.F st1.data).toNat := by
    have := hP.kLo
    have h1 : FI3.nF st1.data ≤ stack + 1168 := by
      unfold FI3.nF FI3.dM; rw [hcsO]; omega
    omega
  have hO : FI3.outOf st1.data = F m + 80#64 := hdi1
  have tF : ∀ o, o < 944 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  -- What the callee writes, as numbers.
  have hXc : ∀ x, FI3.Wr st1.data x → ((F m).toNat + 80 ≤ x.toNat ∧ x.toNat < (F m).toNat + 104) ∨
      ((W m).toNat ≤ x.toNat ∧ x.toNat < (F m).toNat - 8) ∨ InRange base size x ∨ st1.data.dmem.get? x = none := by
    intro x hx
    rcases hx with hx | hx | hx | hx
    · rw [hO, inRange_iff (by rw [tF 80 (by decide)]; omega), tF 80 (by decide)] at hx; exact .inl hx
    · rw [inRange_iff (by omega)] at hx; exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
  have hXm : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 80 ∨ 104 ≤ o) → ∀ j < 8,
      ¬FI3.Wr st1.data (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho hoo j hj hx => by
    rcases hXc _ hx with hx | hx | hx | hx
    · rw [off2, tF (o + j) (by omega)] at hx; omega
    · rw [off2, tF (o + j) (by omega)] at hx; omega
    · exact word_reg hpre ho j hj hx
    · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this; exact absurd this (by decide)
  refine CallFrame.step hfx1.cf hpc1 hfi hP (X := FI3.Wr st1.data)
    (fun d' hq => ⟨hq.1.2.2.2.1, hq.1.2.2.2.2⟩)
    (fun p hp j hj => hXm p.1 (ws_off m p hp).2 (.inr (by have := ws_off m p hp; omega)) j hj)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (FI3.Wr st1.data) := hq.1.2.2.2.1
  have hlv2 := hq.2
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) := hfx1.fw.keep hf2 fun p hp j hj =>
    hXm p.1 (by have := fws_off m p hp; omega) (by
      have := fws_off m p hp
      simp only [fws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
        List.mem_range] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | ⟨t', ht', rfl⟩ <;> simp <;> omega) j hj
  have hfx2 : TFix m t d0 st2 := TFix.step hpre hfx1 hcf2 hfw2 hf2 (fun x hx => by
      rcases hXc x hx with hx | hx | hx | hx
      · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
      · exact .inl (.inl (by rw [inRange_iff (by omega)]; omega))
      · exact .inl (.inr (.inr (.inl hx)))
      · exact .inr hx)
    (fun j hj => by have h' := hXm 440 (by decide) (.inr (by decide)) j (by omega); rwa [off2] at h')
    hlv2 (hfx1.kd.trans hq.1.2.2.2.2.2.1)
  -- The walk's and the callee's writes together.
  have hkw : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have f12 := f1.trans hf2
  have hXk : XOk m st.data.dmem (fun x => (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 160, 184),
      (0, 520 + 24 * a, 544 + 24 * a)], (Fb m).toNat + p.2.1 ≤ x.toNat ∧ x.toNat < (Fb m).toNat + p.2.2) ∨
      FI3.Wr st1.data x) := by
    intro x hx
    rcases hx with hx | hx
    · have := hXw x hx
      exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
    · rcases hXc x hx with h1 | h1 | h1 | h1
      · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
      · exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
      · exact .inr (.inl h1)
      · refine .inr (.inr ?_)
        cases e : st.data.dmem.get? x with
        | none => rfl
        | some y => have := hkw x (by rw [e]; rfl); rw [h1] at this; exact absurd this (by decide)
  have hnw : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 80 ∨ 104 ≤ o) → (o + 8 ≤ 144 ∨ 168 ≤ o) → o + 8 ≤ 504 → ∀ j < 8,
      ¬((∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 160, 184), (0, 520 + 24 * a, 544 + 24 * a)],
        (Fb m).toNat + p.2.1 ≤ (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat ∧
        (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat < (Fb m).toNat + p.2.2) ∨
        FI3.Wr st1.data (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
    intro o ho h1 h2 h3 j hj hx
    rcases hx with hx | hx
    · have := hXw _ hx
      rw [off2, tF (o + j) (by omega)] at this
      omega
    · exact hXm o ho h1 j hj hx
  have hsp2 : rspOf st2.data = F m := by
    rw [hsp2, hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.sub_add_cancel]
  have h13 : reg st2.data .r13 = F m + 160#64 :=
    (hcs2 .r13 rfl).trans (((reg_of hm1 r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  have hfsw : ∀ o ∈ fsW, o + 8 ≤ 944 ∧ (o + 8 ≤ 80 ∨ 104 ≤ o) ∧ (o + 8 ≤ 144 ∨ 168 ≤ o) ∧ o + 8 ≤ 504 := by
    intro o ho
    simp only [fsW, List.mem_cons, List.not_mem_nil, or_false] at ho
    omega
  have hfs2 : FS m t d0 i i st2 := h.fs.keep f12 hXk (fun o ho j hj => hnw o (hfsw o ho).1 (hfsw o ho).2.1
      (hfsw o ho).2.2.1 (hfsw o ho).2.2.2 j hj)
    (fun q hq => (hlv2 q (hkw q hq)).trans (MallocKit.live_eq f1 (fun j hj hx => by
      have := hXw _ hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega) q)) hfx2 hsp2 h13
  have wk2 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 80 ∨ 104 ≤ o) →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf2.word (hXm o h1 h2)
  have wkw : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 144 ∨ 168 ≤ o) → o + 8 ≤ 504 →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
    f1.word fun j hj hx => by
      have := hXw _ hx
      rw [off2, tF (o + j) (by omega)] at this
      omega
  have hp112 : ptrAt st2.data.dmem (F m + 104#64) = ptrAt st.data.dmem (F m + 104#64) := by
    unfold PushKit.ptrAt; rw [off2]
    exact (wk2 112 (by decide) (.inr (by decide))).trans (wkw 112 (by decide) (.inl (by decide)) (by decide))
  -- The buffers' and the row's headers at the call.
  have hh1 : ∀ v ∈ hs0 m, capAt st1.data.dmem v = capAt st.data.dmem v ∧
      ptrAt st1.data.dmem v = ptrAt st.data.dmem v := by
    intro v hv
    simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by unfold capAt; rw [wkw 104 (by decide) (.inl (by decide)) (by decide)], by
        unfold PushKit.ptrAt; rw [off2]; exact wkw 112 (by decide) (.inl (by decide)) (by decide)⟩
    · exact ⟨by unfold capAt; rw [wkw 32 (by decide) (.inl (by decide)) (by decide)], by
        unfold PushKit.ptrAt; rw [off2]; exact wkw 40 (by decide) (.inl (by decide)) (by decide)⟩
  have hh2 : ∀ v ∈ hs0 m, capAt st2.data.dmem v = capAt st1.data.dmem v ∧
      ptrAt st2.data.dmem v = ptrAt st1.data.dmem v := by
    intro v hv
    simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by unfold capAt; rw [wk2 104 (by decide) (.inr (by decide))], by
        unfold PushKit.ptrAt; rw [off2]; exact wk2 112 (by decide) (.inr (by decide))⟩
    · exact ⟨by unfold capAt; rw [wk2 32 (by decide) (.inl (by decide))], by
        unfold PushKit.ptrAt; rw [off2]; exact wk2 40 (by decide) (.inl (by decide))⟩
  have hrow1 : RowAt m t d0 st1.data.dmem := by
    refine h.fs.row.keep f1 ?_ hfx1.k0 ?_ (MallocKit.live_eq f1 (fun j hj hx => by
      have := hXw _ hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega) _)
    · intro x hx
      have := hXw x hx
      exact .inl (win_some hpre (by rw [inRange_iff (by omega)]; omega))
    · intro j hj hx
      have := hXw _ hx
      rw [off2, tF (344 + j) (by omega)] at this
      omega
  have hY := yn_of_fresh (m := m) (t := t) hpre hfx1.fr hk1 (d2 := st2.data.dmem) hrow1
    (fun v hv hc0 => by
      rw [(hh1 v hv).1] at hc0
      rw [(hh1 v hv).1, (hh1 v hv).2]
      simp only [hs0, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · obtain ⟨-, -, o3, o4, -⟩ := h.fs.push.own hc0
        exact ⟨o3.of_kept hkw, o4⟩
      · obtain ⟨-, -, o3, o4, -⟩ := h.fs.pull.own hc0
        exact ⟨o3.of_kept hkw, o4⟩)
    (wk2 352 (by decide) (.inr (by decide))) (by unfold rowC; rw [wk2 344 (by decide) (.inr (by decide))]) hh2
  have hbase : FI3.baseOf st1.data = baseT t := by
    have hcpo : FI3.cpOf st1.data = F m + 136#64 := by
      unfold FI3.cpOf FI3.itOf
      rw [show st1.data.regs.get64 .rsi = F m + 144#64 from hsi1, off2]
      exact hcp0
    unfold FI3.baseOf
    rw [hcpo, wkw 136 (by decide) (.inl (by decide)) (by decide)]
    exact h.fs.tw (136, baseT t) (by simp [twS])
  refine .done _ ⟨hpc2, hil, hfs2, ?_, ?_, ?_, ?_, ?_, fiVC hdi1 hP hcsO hno hbase hq hY, fun s hs b hb => ?_⟩
  · exact (hcs2 .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans h.rbp)
  · exact (hcs2 .rbx rfl).trans (((reg_all hm1 kp (q := .rbx) (by simp)).trans h.rbx).trans hp112.symm)
  · exact (hcs2 .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans h.r12)
  · exact (hcs2 .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans h.r14)
  · exact (hcs2 .r15 rfl).trans ((reg_all hm1 kp (q := .r15) (by simp)).trans h.r15)
  · have hc2 : st2.data.dmem.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) =
        st1.data.dmem.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) := hf2 _ fun hx => by
      rcases hXc _ hx with hx | hx | hx | hx
      · rw [tF _ (by omega)] at hx; omega
      · rw [tF _ (by omega)] at hx; omega
      · exact word_reg hpre (o := 504 + 24 * s + b) (by omega) 0 (by decide) (by rwa [BitVec.add_zero])
      · have := frame_some hpre hk1 (o := 504 + 24 * s + b) (j := 0) (by omega)
        rw [BitVec.add_zero, hx] at this; exact absurd this (by decide)
    rw [hc2]
    have hsrc : srcP m t i 2 s = if a = s then flA t i + BitVec.ofNat 64 424 else srcP m t i 1 s := by
      show (if ((flOf m t i).pull.getD 1 (0, .K 0)).1 = s then flA t i + BitVec.ofNat 64 (392 + 32 * 1)
        else srcP m t i 1 s) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he1, Option.getD_some, hA]
    rw [hsrc]
    by_cases hs' : a = s
    · subst hs'
      simp only [↓reduceIte]
      have := NewCall0XCopy.Match.copyX hm1 so (bd := Fb m) (szd := 960) rfl (by omega) (bs := Fb m) (szs := 960)
        rfl hb
      rw [show Fb m + BitVec.ofNat 64 (520 + 24 * a + b) = F m + BitVec.ofNat 64 (504 + 24 * a + b) by
        rw [show 520 + 24 * a + b = (504 + 24 * a + b) + 16 by omega, Fb_add]] at this
      rw [this, show (184 + 32 * 1 + b) = 176 + (40 + b) by omega, ← show E.base 0 = Fb m from rfl,
        hpe _ (by omega), show 384 + (40 + b) = 424 + b by omega, ← off2]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hC1.mapped b hb)
      rw [show (424 : Nat) = 392 + 32 * 1 from rfl, hy]
      rfl
    · simp only [hs', ↓reduceIte]
      rw [f1 _ fun hx => by
        have := hXw _ hx
        rw [tF _ (by omega)] at this
        omega]
      exact h.sl s hs b hb

end

end X86.Pilot.LayoutOf
