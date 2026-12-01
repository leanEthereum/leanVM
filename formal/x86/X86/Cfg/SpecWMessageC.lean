module

public import X86.Cfg.SpecWMessageB

/-!
# The pool task of `constraints::message_joined`, every step's writes confined: a vector's head

The pilot's `qstep`, `rstep`, `redcall`, `estep`, `mulcall` over `wstep (Wt m)`: the walks write the frame (`covF`,
the sums' heads by the family's decision `wEh_w`), `reduce` and `mul_unreduced` a part of it (`frW`).
-/

namespace X86.Pilot.MessageSteps6

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5

@[expose] public section

section
variable [XHostV]

/-- **The eight values' load**: `eq`'s values at 1216, `ends` at 190, the rows' bases; the first sum's head. -/
theorem qstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t b : Nat} (st : MachineState)
    (hQ : Q120 k m i t b st) : Eventually (wstep (Wt m)) (E147 k m i t b 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hQ.vb
  have hK := hV.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := vb_nat hpre hV
  have hp8 := hQ.p8
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hk : Kept m.dmem st.data.dmem := hB.cf.kept
  have hmF := ro_map hB hpre.fC
  have hmE := ro_map hB hpre.eC
  have eqn := hpre.eq.nw
  have eqa := ro_apart hpre hpre.eq
  have eqp := (eqP m).isLt
  have qf := hpre.qf
  have qe := hpre.qe
  unfold NoWrap at eqn
  unfold Apart at eqa qf qe
  have hvn : (eqP m + BitVec.ofNat 64 (16 * (per m * b))).toNat = (eqP m).toNat + 16 * (per m * b) :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmQ, hnQ⟩ := part_ok hpre.eq.map hpre.eq.nw hk (b := eqP m + BitVec.ofNat 64 (16 * (per m * b)))
    (n := 128) (by rw [hvn]; omega) (by rw [hvn]; omega)
  have a1 : Apart (G m) 2144 (eqP m + BitVec.ofNat 64 (16 * (per m * b))) 128 := by unfold Apart; rw [hvn]; omega
  have a2 := ro_apart hpre hpre.fC
  have a3 := ro_apart hpre hpre.eC
  have a4 : Apart (eqP m + BitVec.ofNat 64 (16 * (per m * b))) 128 (fP m) 72 := by unfold Apart; rw [hvn]; omega
  have a5 : Apart (eqP m + BitVec.ofNat 64 (16 * (per m * b))) 128 (endsP m) 2 := by unfold Apart; rw [hvn]; omega
  have a6 := hpre.fe
  let E := Env.ofMachine st.data [(G m, 2144), (eqP m + BitVec.ofNat 64 (16 * (per m * b)), 128), (fP m, 72),
    (endsP m, 2)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmQ, hnQ⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmE, hpre.eC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3, a4, a5, a6])
  have hm : Match E SQ st.data := by
    have h0 : Match E (init [2144, 128, 72, 2] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hQ.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · rw [Env.base_eq (b := eqP m + BitVec.ofNat 64 (16 * (per m * b))) (n := 128) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .shl .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 4)) = _
      rw [hQ.rsi, hQ.rcx, shl4']
      simp only [BinOp.apply, low_W64, ext_W64]
      simp
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl (hV.wk (216, fP m) (by simp [wkW]))
    · exact alias_ld (r0 := 2) (r := 3) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 64) (by decide))
  refine walk_thenW hp wQ hwf (by walk_ret)
    (allWithin_box wQ wQ_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hQ.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => .done _ ?_, trivial⟩
  ok_split wQ_0 with hrows hdi hw16 hww hrg
  have r := hrows
  unfold rowsOk at r
  ok_split r with hcx hrk hsp hbp h256 h190 h224 h232
  have h13 : wQ.S0.reg .r13 = some (.reg .r13) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r13 (by simp))
  have h15 : wQ.S0.reg .r15 = some (.reg .r15) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r15 (by simp))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wQ.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hV1 := vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.tk.bs.cf.kept
  refine ⟨hpc1, ⟨hV1, by decide, ?_, ?_, ?_, (hm1.regs .r15 _ h15).trans hQ.r15, (hm1.regs .r13 _ h13).trans hQ.r13,
      acc0 (acc_keep (by omega) hQ.acc hf1 (by decide))⟩,
    (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, (hm1.regs .rdi _ hdi).trans hQ.rdi, ?_⟩
  · refine vw_of (E := E) ?_ ((hw 224 (by decide)).trans (by rw [h224])) ((hw 232 (by decide)).trans (by rw [h232]))
      hQ.r15 hQ.r13 hQ.rbx
    rw [word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hQ.w368
  · intro l hl h hh
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hw16 (2 * l + h) (by simp; omega))
    rw [show 1216 + 16 * l + 8 * h = 1216 + 8 * (2 * l + h) by omega, hw _ (by omega), hx,
      show (Sym.load 1 (8 * (2 * l + h)) 8).eval E = E.load 1 (8 * (2 * l + h)) 8 from rfl,
      load_eq (r := 1) rfl hmQ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * (per m * b) + 8 * (2 * l + h) = 16 * (per m * b + l) + 8 * h by omega,
      ro_word hpre hi hB hpre.eq (by omega)]
    simp only [eqW, show (8 ≤ per m ∨ l < per m) from Or.inl hp8, ↓reduceIte]
  · exact ends_of hpre hi hB hk1 hm1 hwf (by rw [hrg]; rfl) rfl rfl h190
  · rw [hw 256 (by decide), h256]
    rfl

/-- **Back from `partial`**: `ends` at 190, the rows' bases; the first sum's head. -/
theorem rstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t b : Nat} (st : MachineState)
    (hP : P134 k m i t b st) : Eventually (wstep (Wt m)) (E147 k m i t b 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hP.vb
  have hK := hV.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF := ro_map hB hpre.fC
  have hmE := ro_map hB hpre.eC
  have a1 := ro_apart hpre hpre.fC
  have a2 := ro_apart hpre hpre.eC
  have a3 := hpre.fe
  let E := Env.ofMachine st.data [(G m, 2144), (fP m, 72), (endsP m, 2)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmE, hpre.eC.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E SR st.data := by
    have h0 : Match E (init [2144, 72, 2] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hV.wk (216, fP m) (by simp [wkW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 64) (by decide))
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_box wR wR_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hP.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => .done _ ?_, trivial⟩
  ok_split wR_0 with hrows hdi hww hrg
  have r := hrows
  unfold rowsOk at r
  ok_split r with hcx hrk hsp hbp h256 h190 h224 h232
  have h13 : wR.S0.reg .r13 = some (.reg .r13) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r13 (by simp))
  have h15 : wR.S0.reg .r15 = some (.reg .r15) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r15 (by simp))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wR.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hV1 := vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.tk.bs.cf.kept
  refine ⟨hpc1, ⟨hV1, by decide, ?_, eq_keep (by omega) hP.eq hf1 (by decide),
      ends_of hpre hi hB hk1 hm1 hwf (by rw [hrg]; rfl) rfl rfl h190, (hm1.regs .r15 _ h15).trans hP.r15,
      (hm1.regs .r13 _ h13).trans hP.r13, acc0 (acc_keep (by omega) hP.acc hf1 (by decide))⟩,
    (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, ?_, ?_⟩
  · refine vw_of (E := E) ?_ ((hw 224 (by decide)).trans (by rw [h224])) ((hw 232 (by decide)).trans (by rw [h232]))
      hP.r15 hP.r13 hP.rbx
    rw [word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hP.w368
  · rw [hm1.regs .rdi _ hdi]
    exact (load_eq (r := 0) (off := 192) rfl hmG (by decide)).trans (hV.wk (192, widthW m) (by simp [wkW]))
  · rw [hw 256 (by decide), h256]
    rfl

end

end

end X86.Pilot.MessageSteps6

namespace X86.Pilot.MessageSteps7

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **`reduce` of a sum**: from a walk's leaf at its call (the sum's word `w` at 864 + 8 w being `sw w`), the reduced
sum at 576, the linear part at 704. -/
theorem redcallW {k : Nat} (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i t b e : Nat} {d0 : MachineData} {ret : BitVec 64} {sw : Nat → Sym}
    {S : SState} {st1 : MachineState} (hsb : SBs m i t b e d0)
    (hwf : (Env.ofMachine d0 (RR m b) (fun _ => 0) ret).WF)
    (hm1 : Match (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) S st1.data) (hok : redOk e sw S = true)
    (hpc1 : Stop.Ok (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) k st1 (.call redL 349))
    (hsw : ∀ w < 32, (sw w).eval (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) =
      sumP m e b (gN m e) (eOfW w) (w / 4 % 2) (w % 2)) :
    Eventually (wstep (Wt m)) (R349 k m i t b e) st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  unfold redOk at hok
  ok_split hok with hdi hsi hr14 hbx hr12 hsp hbp hrk h832 hsum hlin hww hrg
  have h13 : S.reg .r13 = some (.reg .r13) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r13 (by simp))
  have h15 : S.reg .r15 = some (.reg .r15) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r15 (by simp))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hsb1 := sbs_keep hpre hsb hf1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf) ((hm1.regs .r15 _ h15).trans hsb.r15)
    ((hm1.regs .r13 _ h13).trans hsb.r13)
  have hB1 := hsb1.vb.tk.bs
  have hi : i ≤ eOf m := Nat.le_of_lt hsb1.vb.tk.lt
  have hk1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
  obtain ⟨hmG1, hnG1⟩ := mapG hpre hk1
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have e_acc : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 864 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 864)
  have e_out : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 576 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 576)
  have tk := hpre.tb.k
  have tn := hpre.tb.nw
  unfold Apart at tk
  unfold NoWrap at tn
  unfold TB at tk tn
  have e864 := g_add hpre (o := 864) (by decide)
  have e576 := g_add hpre (o := 576) (by decide)
  have e152 := g_add hpre (o := 152) (by decide)
  have hP : AccReduce.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (ro_map hB1 hpre.tb), hpre.tb.nw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e_acc]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 864) (n := 256) (by decide) (by decide)).1
    · rw [e_acc]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 864) (n := 256) (by decide) (by decide)).2
    · rw [e_out]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 576) (n := 128) (by decide) (by decide)).1
    · rw [e_out]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 576) (n := 128) (by decide) (by decide)).2
    · rw [hsp1]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 152) (n := 8) (by decide) (by decide)).1
    · rw [hsp1]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 152) (n := 8) (by decide) (by decide)).2
    · have := ro_word hpre hi hB1 hpre.tb (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans hpre.t0
    · exact (ro_word hpre hi hB1 hpre.tb (o := 8) (by decide)).trans hpre.t1
    · rw [e_acc, e864]; omega
    · rw [e_out, e576]; omega
    · rw [e_acc, e_out]; unfold Apart; rw [e864, e576]; omega
    · rw [e_acc, hsp1]; unfold Apart; rw [e864, e152]; omega
    · rw [e_acc]; unfold Apart; rw [e864]; omega
    · rw [e_out, hsp1]; unfold Apart; rw [e576, e152]; omega
    · rw [e_out]; unfold Apart; rw [e576]; omega
    · rw [hsp1]; unfold Apart; rw [e152]; omega
  have hX : ∀ p, InRange (AccReduce.outOf st1.data) 128 p → FrL m [(576, 704)] p := fun p h => by
    rw [e_out] at h
    exact frL_of_inRange (by omega) (by decide) h
  refine CallFrame.stepW hB1.cf hpc1 hred hP
    (fun p h => frW hpre (by decide) (hX p h)) (X := FrL m [(576, 704)]) (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩)
    (ws_notFr hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  refine ⟨hpc2, ⟨sbs_keep hpre hsb1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 ((hcs2 .r15 rfl).trans hsb1.r15) ((hcs2 .r13 rfl).trans hsb1.r13),
      by rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx]; rfl, by rw [hcs2 .r12 rfl, hm1.regs .r12 _ hr12]; rfl, ?_⟩,
    by rw [rsp_back hsp1 hsp2], by rw [hcs2 .r14 rfl, hm1.regs .r14 _ hr14]; exact eval_ptr rfl 864,
    fun el hel c hc => ?_, fun el hel c hc => ?_⟩
  · rw [word_keepL (by omega) hf2 (by decide) (by decide), hw 832 (by decide), h832]
    rfl
  · have h := hwd el hel c hc
    rw [e_out, BitVec.add_assoc, ← BitVec.ofNat_add, show 576 + (16 * el + 8 * c) = 576 + 16 * el + 8 * c by omega] at h
    rw [h]
    have hA : ∀ q < 2, AccReduce.accW st1.data el c q = sumP m e b (gN m e) el c q := fun q hq => by
      unfold AccReduce.accW
      have hx := beq_iff_eq.mp (List.all_eq_true.mp hsum (8 * (el / 2) + 4 * c + 2 * (el % 2) + q)
        (List.mem_range.mpr (by omega)))
      rw [e_acc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 864 + (64 * (el / 2) + 32 * c + 16 * (el % 2) + 8 * q) =
          864 + 8 * (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) by omega, hw _ (by omega), hx, hsw _ (by omega)]
      rw [show eOfW (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) = el by unfold eOfW; omega,
        show (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) / 4 % 2 = c by omega,
        show (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) % 2 = q by omega]
    rw [hA 0 (by decide), hA 1 (by decide)]
  · have hx := beq_iff_eq.mp (List.all_eq_true.mp hlin (2 * el + c) (List.mem_range.mpr (by omega)))
    rw [word_keepL (by omega) hf2 (o := 704 + 16 * el + 8 * c)
        (by simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
        (by omega),
      show 704 + 16 * el + 8 * c = 704 + 8 * (2 * el + c) by omega, hw _ (by omega), hx,
      lin_ev hpre hsb _ _ _ (by omega), show (2 * el + c) / 2 = el by omega, show (2 * el + c) % 2 = c by omega]

end

end

end X86.Pilot.MessageSteps7

namespace X86.Pilot.MessageSteps8

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7

@[expose] public section

section
variable [XHostV]

/-- **A sum's head**: `reduce` of the zero sum when it has no pairs, else the first pair's head. -/
theorem estepW {k : Nat} (hp : Placed code k) (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt
    AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i t b e : Nat} (st : MachineState) (hE : E147 k m i t b e st) :
    Eventually (wstep (Wt m)) (fun st' => R349 k m i t b e st' ∨ G176 k m i t b e 0 st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hsb := hE.sb
  have he := hsb.e3
  have hV := hsb.vb
  obtain ⟨hmG, hnG⟩ := mapG hpre hV.tk.bs.cf.kept
  obtain ⟨hwf, -, -, eL, eH⟩ := rr_wf hpre hV (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  let E := Env.ofMachine st.data (RR m b) (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  have la := hpre.la
  have ha := hpre.ha
  have hm : Match E (SEh e) st.data := by
    have h0 : Match E (init [2144, 128, 128] [(.rsp, .ptr 0 160), (.rcx, .lit e)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hE.rsp.trans (eval_ptr rfl 160).symm, hE.rcx, trivial⟩ trivial trivial
        trivial
    have h1 := ((((h0.withAlias (x := .load 0 224 8) (r := 1) (o := 0)
      (alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl
        (hsb.vw (224, lowsP m + BitVec.ofNat 64 (128 * (wd m * b))) (by simp [vbW])))).withAlias
      (x := .load 0 232 8) (r := 2) (o := 0) (alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl
        (hsb.vw (232, highsP m + BitVec.ofNat 64 (128 * (wd m * b))) (by simp [vbW])))).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)).withAlign (r := 1) (k := 5)
      (by rw [Env.base_eq (b := lo0 m b) (n := 128) rfl, eL]; omega)).withAlign (r := 2) (k := 5)
      (by rw [Env.base_eq (b := hi0 m b) (n := 128) rfl, eH]; omega)
    refine h1.withKnownWords fun w hw => ?_
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨rfl, G m, 2144, rfl, (frame_part hmG hnG (Kept.refl _) (o := 256) (n := 8) (by decide) (by decide)).1,
      hE.w256⟩
  have hok := eh_ok e he
  unfold ehOk at hok
  rcases hw : wEh e with _ | lv
  · rw [hw] at hok
    simp at hok
  rw [hw] at hok
  have hw' : run code jumps [176] 147 (SEh e) = some lv := hw
  have hret : ∀ lf ∈ lv, lf.stop.RetOk E k := fun lf hlf => by
    have hP := List.all_eq_true.mp hok lf hlf
    rcases lf with ⟨cs, S, stop⟩
    cases stop
    case call l j =>
      have hj : j = 349 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_and, false_or, or_false,
          Stop.call.injEq] at hP
        exact hP.1.1.2
      subst hj
      rfl
    all_goals trivial
  have h248 : (Sym.load 0 248 8).eval E = BitVec.ofNat 64 (wd m / 2) :=
    (load_eq (r := 0) (off := 248) rfl hmG (by decide)).trans (hV.wk (248, BitVec.ofNat 64 (wd m / 2)) (by simp [wkW]))
  have hwl : wd m / 2 < 2 ^ 64 := by have := (widthW m).isLt; unfold wd; omega
  have hzH : zH.eval E = decide (wd m / 2 = 0) := eq0_ev h248 hwl
  have hzE : e < 2 → (zE e).eval E = decide (endsB m e = 0) := fun he2 => by
    have hb := frame_part hmG hnG (Kept.refl _) (o := 190 + e) (n := 1) (by omega) (by decide)
    refine zE_ev ((load_eqN (r := 0) rfl hmG (by omega)).trans (hsb.ends e he2)) ?_
    rw [← hsb.ends e he2]
    exact wordN1_lt hb.1
  refine walk_casesW hp hw' hwf hret (fun lf hlf => mem_of_allOf (allWithin_box hw' (wEh_w e he) (r := 0) (lo := 0) (hi
      := 2144) rfl (by decide) (covF hpre)) hlf) hE.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
  have hP := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] at hP
  rcases hP with (⟨-, hz⟩ | ⟨⟨hs, hr⟩, hzz⟩) | ⟨⟨⟨hs, hh⟩, hz⟩, he2⟩
  · -- `width = 0`, which an odd width is not
    have h := CondsOk.of_mem hc hz
    have hx : (Sym.bin .and .W64 (.reg .rdi) (.reg .rdi)).eval E = BitVec.ofNat 64 (wd m) := by
      show BinOp.apply .and .W64 _ _ = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      exact hE.rdi.trans (toN _)
    rw [show zW = SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0) from rfl,
      eq0_ev hx (widthW m).isLt] at h
    have := hpre.odd
    simp only [decide_eq_true_eq] at h
    omega
  · -- no pairs: `reduce` of zero
    rw [hs] at hpc1
    have hg0 : gN m e = 0 := by
      unfold gN
      split
      · rename_i h
        rcases hzz with hz | ⟨he2, hz⟩
        · have := CondsOk.of_mem hc hz
          rw [hzH] at this
          simpa using this
        · have := CondsOk.of_mem hc hz
          rw [hzE he2] at this
          simp only [decide_eq_true_eq] at this
          rcases h with h | h
          · omega
          · exact absurd this h
      · rfl
    exact X86.Eventually.monoW (redcallW hred hpre hsb hwf hm1 hr hpc1 fun w hw => by rw [hg0]; rfl) fun _ h => .inl h
  · -- the first pair's head
    rw [hs] at hpc1
    unfold headOk at hh
    ok_split hh with hbx hcx h12 h14 hk3 hsp hbp hv h376 hww hrg
    have hreg : ∀ q ∈ [Reg64.rdi, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 q hq))
    have hwz : wd m / 2 ≠ 0 := by
      have := CondsOk.of_mem hc hz
      rw [hzH] at this
      simpa using this
    have hall : gN m e = wd m / 2 := by
      have hc2 : e = 2 ∨ endsB m e ≠ 0 := by
        by_cases h2 : e = 2
        · exact .inl h2
        right
        rcases he2 with h | hz'
        · exact absurd h h2
        have := CondsOk.of_mem hc hz'
        rw [hzE (by omega)] at this
        simpa using this
      unfold gN
      split
      · rfl
      · contradiction
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    refine .done _ (.inr ⟨hpc1, ⟨sbs_keep hpre hsb hf1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
        (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf) ((hreg .r15 (by simp)).trans hsb.r15)
        ((hreg .r13 (by simp)).trans hsb.r13), by omega, hall,
        by rw [word_keepL (by omega) hf1 (by decide) (by decide)]; exact hE.w256,
        by rw [hw 376 (by decide), h376]; rfl, by rw [hm1.regs .r12 _ h12]; rfl,
        by rw [hm1.regs .r14 _ h14, h248, Nat.sub_zero],
        by rw [hm1.regs .rbx _ hbx, Nat.mul_zero, Nat.add_zero]
           exact (load_eq (r := 0) (off := 240) rfl hmG (by decide)).trans
             (hV.r240 _ (List.mem_singleton_self _))⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, (hreg .rdi (by simp)).trans hE.rdi,
      fun q hq => ?_⟩)
    rw [hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hv q (List.mem_range.mpr hq)))]
    rfl

end

end

end X86.Pilot.MessageSteps8

namespace X86.Pilot.MessageSteps9

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps8
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

section
variable [XHostV]

/-- **`mul_unreduced` on frame operands** at `os` and `orh` into 864: its contract's product and frame. -/
theorem mulcallW (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {k j : Nat} {env : Env} {st1 : MachineState} (hB1 : Bs m i st1.data)
    (hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152) {os orh : Nat}
    (e1 : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 os)
    (e2 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 orh)
    (e3 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 864) (h1 : 160 ≤ os) (h2 : os + 128 ≤ orh)
    (h3 : orh + 128 ≤ 864 ∨ 1120 ≤ orh) (h4 : orh + 128 ≤ 2144) (h5 : os + 128 ≤ 864) (a1 : os % 32 = 0)
    (a2 : orh % 32 = 0) (hpc1 : Stop.Ok env k st1 (.call mulL j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + j) → rspOf st2.data = G m + BitVec.ofNat 64 160 →
      (∀ el < 8, ∀ c < 2, ∀ q < 2, word st2.data.dmem (G m + BitVec.ofNat 64 (864 + (64 * (el / 2) + 32 * c +
        16 * (el % 2) + 8 * q))) = (kar c (MulUnreduced.aW st1.data el 0) (MulUnreduced.aW st1.data el 1)
          (MulUnreduced.bW st1.data el 0) (MulUnreduced.bW st1.data el 1)).extractLsb' (64 * q) 64) →
      SameOutside st1.data.dmem st2.data.dmem (FrL m [(864, 1120)]) → Saved st1.data st2.data →
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r) →
      R st2) :
    Eventually (wstep (Wt m)) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hB1.cf.kept
  have eo := g_add hpre (o := os) (by omega)
  have er := g_add hpre (o := orh) (by omega)
  have e864 := g_add hpre (o := 864) (by decide)
  have e152 := g_add hpre (o := 152) (by decide)
  have fp : ∀ o n, o + n ≤ 2144 → 0 < n → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n ∧
      NoWrap (G m + BitVec.ofNat 64 o) n := fun o n h h' => frame_part hmG hnG (Kept.refl _) h h'
  have hP : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact (fp os 128 (by omega) (by decide)).1
    · rw [e1]; exact (fp os 128 (by omega) (by decide)).2
    · rw [e2]; exact (fp orh 128 (by omega) (by decide)).1
    · rw [e2]; exact (fp orh 128 (by omega) (by decide)).2
    · rw [e3]; exact (fp 864 256 (by decide) (by decide)).1
    · rw [e3]; exact (fp 864 256 (by decide) (by decide)).2
    · rw [hsp1]; exact (fp 152 8 (by decide) (by decide)).1
    · rw [hsp1]; exact (fp 152 8 (by decide) (by decide)).2
    · rw [e1, eo]; omega
    · rw [e2, er]; omega
    · rw [e3, e864]; omega
    · rw [e1, e2]; unfold Apart; rw [eo, er]; omega
    · rw [e1, e3]; unfold Apart; rw [eo, e864]; omega
    · rw [e1, hsp1]; unfold Apart; rw [eo, e152]; omega
    · rw [e2, e3]; unfold Apart; rw [er, e864]; omega
    · rw [e2, hsp1]; unfold Apart; rw [er, e152]; omega
    · rw [e3, hsp1]; unfold Apart; rw [e864, e152]; omega
  have hX : ∀ p, InRange (MulUnreduced.outOf st1.data) 256 p → FrL m [(864, 1120)] p := fun p h => by
    rw [e3] at h
    exact frL_of_inRange (by omega) (by decide) h
  refine CallFrame.stepW hB1.cf hpc1 hmul hP
    (fun p h => frW hpre (by decide) (hX p h)) (X := FrL m [(864, 1120)]) (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩)
    (ws_notFr hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2', hsv2⟩ := hq
  have hcs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcs2 _ rfl
  refine cont st2 hpc2 (by rw [rsp_back hsp1 hsp2]) (fun el hel c hc q hq => ?_) (hf2'.mono hX) hsv2 hcs
  have h := hwd el hel c hc q hq
  rwa [e3, BitVec.add_assoc, ← BitVec.ofNat_add] at h

end

end

end X86.Pilot.MessageSteps9
