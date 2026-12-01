module

public import X86.Cfg.SpecWHashManyB

/-!
# `hash_many_from_state_uninit`, every step's writes confined: the scatter, the remaining inputs, the contract

The pilot's `fstep`, `rstep`, `q_call` (`hash_from_state`), `qstep`, `q2step`, `xstep`, `group`, `groups`,
`rest`, `spec` over `wstep (Wt m)`: `SpecW` with `Wt` the `Post`'s frame.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (lanesAt)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

section
variable [XHostV]

/-- **The scatter**: the four digests written, the next group's inputs; to its head or past the groups. -/
theorem fstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hA : A260 k m g st) : Eventually (wstep (Wt m)) (fun st' => H72 k m (g + 1) st' ∨ R304 k m st') st := by
  have hc := f_cond hpre hA
  refine walk_thenW hp wF (ef_wf hpre hA) (by walk_ret)
    (NC15Model.cov2 wF wF_w rfl rfl (covG hpre) (covOutF hpre hA.gc.lt)) hA.pc (ef_match hpre hA)
    ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hc1 : (!((SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1200 8) (.load 0 1200 8)) (.lit 0)).eval
        (EF m st.data g))) = true := hc'.1
    rw [hc] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    have h := fout hpre hA hm'
    have hng : 4 * (g + 1) + 4 ≤ nOf m := by have := h.lt; unfold ngOf at hc1; omega
    exact ⟨hpc', ⟨hng, h.cf, ⟨fun p hp => (List.mem_append.mp hp).elim (h.ccs.words p) (h.gwn.words p), h.ccs.df,
      h.ccs.kept⟩, h.rsp, h.rbp, h.r12, h.r13, h.rbx, h.done, h.frame⟩, h.rdx, h.rsi, h.rdi, h.r15⟩
  · have hc1 : (!((SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1200 8) (.load 0 1200 8)) (.lit 0)).eval
        (EF m st.data g))) = false := hc'.1
    rw [hc] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    have h := fout hpre hA hm'
    refine ⟨hpc', h.cf, ⟨fun p hp => ?_, h.ccs.df, h.ccs.kept⟩, h.rsp, h.rbp, h.r12, h.r15, h.rsi,
      by rw [← hc1]; exact h.done, by rw [← hc1]; exact h.frame⟩
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact h.ccs.word_at (by simp [cs])

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV]

/-- **Past the groups**: to the remaining inputs, or to the epilogue when the groups took every input. -/
theorem rstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hR : R304 k m st) : Eventually (wstep (Wt m)) (fun st' => X356 k m st' ∨ Q324 k m (4 * ngOf m) st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hk : Kept m.dmem st.data.dmem := hR.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hR.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have h1104 : E.load 0 1104 8 = BitVec.ofNat 64 (nOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hR.rw.word_at (by simp [rs]))
  have h1096 : E.load 0 1096 8 = BitVec.ofNat 64 (olenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans ((hR.rw.word_at (by simp [rs])).trans (toN _))
  have olt := P.olt
  have ol := P.ol
  have hnl : nOf m < 2 ^ 58 := by omega
  have h4 : 4 * ngOf m ≤ nOf m := by unfold ngOf; omega
  have hnm : nmS.eval E = BitVec.ofNat 64 (4 * ngOf m) := nm_eval h1104 hnl
  have hcond : (SBool.cmp .eq .W64 nmS (.load 0 1104 8)).eval E = decide (4 * ngOf m = nOf m) := by
    show CmpOp.apply .eq .W64 (nmS.eval E) (E.load 0 1104 8) = _
    rw [hnm, h1104, eqN (by omega) (by omega)]
  refine walk_thenW hp wRj hwf (by walk_ret)
    (allWithin_box wRj wRj_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hR.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hc1 : (SBool.cmp .eq .W64 nmS (.load 0 1104 8)).eval E = true := hc.1
    rw [hcond] at hc1
    have he : 4 * ngOf m = nOf m := of_decide_eq_true hc1
    ok_split wRj_0 with hsp hkp hww
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    refine ⟨hpc', hR.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap),
      (hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbp (by simp)))).trans hR.rbp, ?_, ?_⟩
    · rw [← he]; exact doneK hpre hR.done h4 hf (fun p h => gT0 hpre (by decide) h)
    · rw [← he]; exact wrK hR.frame hf (fun p h => gT0 hpre (by decide) h)
  · have hc1 : (SBool.cmp .eq .W64 nmS (.load 0 1104 8)).eval E = false := hc.1
    rw [hcond] at hc1
    have hlt : 4 * ngOf m < nOf m := by have := of_decide_eq_false hc1; omega
    ok_split wRj_1 with hsp hkp hcx hbx h13 h14 h15 hsi h56 hww hr
    have hkq : ∀ q ∈ [Reg64.rbp, .r12], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    have h12 : E.regs .r12 = BitVec.ofNat 64 (lenOf m) := hR.r12.trans (toN _)
    have hdl := P.dl
    have d1 := P.d1
    have hmul : (4 * ngOf m) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ h4
    rw [Nat.mul_assoc] at hmul
    have hsiv : E.regs .rsi = BitVec.ofNat 64 (nOf m * lenOf m) := by
      rw [show E.regs .rsi = _ from hR.rsi, toN (m.regs.get64 .rsi)]
      exact congrArg _ P.dl
    refine ⟨hpc', ⟨Nat.le_refl _, hR.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap),
      hR.rw.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap),
      (hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans hR.rbp,
      (hkq .r12 (by simp)).trans hR.r12, ?_, doneK hpre hR.done h4 hf (fun p h => gT0 hpre (by decide) h),
      wrK hR.frame hf (fun p h => gT0 hpre (by decide) h)⟩, hlt, (hm'.regs .rcx _ hcx).trans hnm,
      (hm'.regs .rsi _ hsi).trans hR.rsi, (hm'.regs .r15 _ h15).trans ?_, (hm'.regs .rbx _ hbx).trans ?_,
      (hm'.regs .r13 _ h13).trans ?_, (hm'.regs .r14 _ h14).trans ?_⟩
    · rw [hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl (by decide), h56]
      exact hR.r15
    · show BinOp.apply .and .W64 (E.load 0 1096 8) (BitVec.ofNat 64 18446744073709551488) = _
      rw [h1096]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [and_m128v, BitVec.toNat_ofNat]
      exact congrArg (BitVec.ofNat 64) (by unfold ngOf nOf at *; omega)
    · show BinOp.apply .and .W32 (E.load 0 1096 8) (BitVec.ofNat 64 127) = _
      rw [h1096, and127, BitVec.toNat_ofNat]
      congr 1
      unfold ngOf nOf at *
      omega
    · show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (E.load 0 1096 8)
        (BitVec.ofNat 64 7)) (E.regs .r12)) (BitVec.ofNat 64 2) = _
      rw [h1096, shrN _ (by decide), h12, BitVec.toNat_ofNat,
        show olenOf m % 2 ^ 64 / 2 ^ 7 = ngOf m by unfold ngOf nOf at *; omega, mulN, shlN _ (by decide),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ngOf m * lenOf m < 2 ^ 64 by omega)]
      congr 1
      rw [Nat.mul_comm, Nat.mul_assoc]
    · show BinOp.apply .add .W64 (E.regs .rsi) (BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 1)
        (nmS.eval E)) (E.regs .r12)) = _
      rw [hsiv, hnm, h12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact r14_eq (Nat.le_of_lt hlt)

/-! ## A remaining input -/

/-- **A remaining input's `hash_from_state`**: its digest at 288. -/
theorem q_callW (hhf : SpecW (Labels.label hfsL) HashFromState.Pre HashFromState.Wt HashFromState.Post) {k : Nat}
  {env : Env}
    {m : MachineData} (hpre : Pre m) {i : Nat} {st1 : MachineState} (hq : QAt m i st1)
    (hpc1 : Stop.Ok env k st1 (.call hfsL 349)) : Eventually (wstep (Wt m)) (Q349 k m i) st1 := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmG, hnG⟩ := mapG hpre hq.cf.kept (n := 2112) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hout : HashFromState.outOf st1.data = G m + BitVec.ofNat 64 1312 := hq.rdi
  have hF := q_F hq.rsp
  refine CallFrame.stepW hq.cf hpc1 hhf (q_pre hpre hq)
    (fun p h => by simp only [HashFromState.Wt, hout, hF] at h; exact gWin2 hpre (by decide) (by decide) p h)
    (X := fun p => InRange (G m + BitVec.ofNat 64 1312) 32 p ∨ InRange (G m + BitVec.ofNat 64 184) 832 p)
    (fun d' h => by obtain ⟨-, hf, hsv⟩ := h; rw [hout, hF] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hQ hcf2 hcs2 => .done _ ?_
  obtain ⟨hdg, hf2, hsv2⟩ := hQ
  rw [hout, hF] at hf2
  have cq2 := hq.cq.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl)
  have hX : ∀ p, (InRange (G m + BitVec.ofNat 64 1312) 32 p ∨ InRange (G m + BitVec.ofNat 64 184) 832 p) →
      InRange (T m) 3024 p := fun p h => h.elim (gT hpre (by decide)) (gT hpre (by decide))
  refine ⟨hpc2, ⟨hq.ge, hcf2, ⟨fun p hp => cq2.words p (List.mem_append_left _ hp), cq2.df, cq2.kept⟩,
    by rw [rsp_back hq.rsp hsp2, fG], (hcs2 .rbp rfl).trans hq.rbp, (hcs2 .r12 rfl).trans hq.r12,
    cq2.word_at (by simp [qw]), doneK hpre hq.done (by have := hq.lt; omega) hf2 hX, wrK hq.frame hf2 hX⟩,
    hq.lt, (hcs2 .r15 rfl).trans hq.r15, (hcs2 .rbx rfl).trans hq.rbx, (hcs2 .r13 rfl).trans hq.r13,
    (hcs2 .r14 rfl).trans hq.r14, cq2.word_at (by simp [qw]), cq2.word_at (by simp [qw]), fun j hj => ?_⟩
  have hlen : HashFromState.lenOf st1.data = lenOf m := by
    unfold HashFromState.lenOf lenOf; rw [hq.rdx]
  rw [add_ofNat_add, ← hout, hdg j hj, final_eq,
    show HashFromState.stOf st1.data = stOf m from hq.rcx, show HashFromState.dataOf st1.data = inp m i from hq.rsi,
    hlen, fin_congr hpre hq.frame (Nat.le_of_lt hq.lt) hq.lt]

/-- **A remaining input**: its bounds checks, then `hash_from_state`. -/
theorem qstepW {k : Nat} (hp : Placed code k)
    (hhf : SpecW (Labels.label hfsL) HashFromState.Pre HashFromState.Wt HashFromState.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hQ : Q324 k m i st) :
    Eventually (wstep (Wt m)) (Q349 k m i) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hc := hQ.rc
  have hlt := hQ.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hc.cf.kept (n := 2112) (by decide)
  have olt := P.olt; have ol := P.ol; have hdl := P.dl; have d1 := P.d1
  let E := EQ k m st.data
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have h1096 : E.load 0 1096 8 = BitVec.ofNat 64 (olenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans ((hc.rw.word_at (by simp [rs])).trans (toN _))
  have h12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 (lenOf m) := hc.r12.trans (toN _)
  have hsiv : (Sym.reg .rsi).eval E = BitVec.ofNat 64 (nOf m * lenOf m) := by
    show st.data.regs.get64 .rsi = _
    rw [hQ.rsi, toN (m.regs.get64 .rsi)]
    exact congrArg _ P.dl
  have hn1 : nOf m * lenOf m < 2 ^ 64 := by omega
  have hni : (nOf m - i) * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hil : i * lenOf m ≤ nOf m * lenOf m := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
  have hL : lenOf m ≤ (nOf m - i) * lenOf m := Nat.le_mul_of_pos_left _ (by omega)
  have t0 : (SBool.cmp .ult .W64 (.load 0 1096 8) (.reg .r15)).eval E = false := by
    show CmpOp.apply .ult .W64 (E.load 0 1096 8) (st.data.regs.get64 .r15) = false
    rw [h1096, hQ.r15, ultN (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  have t1 : (SBool.or (SBool.cmp .ult .W64 (.reg .rbx) (.lit 31)) (SBool.cmp .eq .W64 (.reg .rbx) (.lit 31))).eval E =
      false := by
    show (CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 31) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 31)) = false
    rw [hQ.rbx, ultN (by omega) (by omega), eqN (by omega) (by omega)]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hsub : (Sym.bin .sub .W64 (.reg .r14) (.reg .r12)).eval E = BitVec.ofNat 64 ((nOf m - i) * lenOf m) := by
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r14) ((Sym.reg .r12).eval E) = _
    rw [hQ.r14, h12, Nat.add_mul, Nat.one_mul, bvSub (by omega), Nat.add_sub_cancel]
  have t2 := gtFalse (X := .reg .r13) (Y := .reg .rsi)
    (show (Sym.reg .r13).eval E = BitVec.ofNat 64 (i * lenOf m) from hQ.r13) hsiv (by omega) hn1 hil
  have t3 := gtFalse (X := .reg .r12) (Y := .bin .sub .W64 (.reg .r14) (.reg .r12)) h12 hsub (by omega) (by omega) hL
  refine walk_thenW hp wQ (eq_wf hpre hQ) (by walk_ret)
    (allWithin_box wQ wQ_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hQ.pc hm
    ⟨fun _ ⟨_, hc', _⟩ => absurd (t0.symm.trans hc'.1) Bool.false_ne_true,
    fun _ ⟨_, hc', _⟩ => absurd (t1.symm.trans hc'.1) Bool.false_ne_true,
    fun _ ⟨_, hc', _⟩ => absurd (t2.symm.trans hc'.1) Bool.false_ne_true,
    fun _ ⟨_, hc', _⟩ => absurd (t3.symm.trans hc'.1) Bool.false_ne_true,
    fun st1 ⟨hm1, _, hpc1⟩ => q_callW hhf hpre (q_walk hpre hQ hm1) hpc1, trivial⟩

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **A remaining input's digest copied**: to the next remaining input, or to the epilogue. -/
theorem q2stepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hQ : Q349 k m i st) :
    Eventually (wstep (Wt m)) (fun st' => Q324 k m (i + 1) st' ∨ X356 k m st') st := by
  have P := pn hpre
  have hc := hQ.rc
  have hlt := hQ.lt
  obtain ⟨hmG, -⟩ := mapG hpre hc.cf.kept (n := 2112) (by decide)
  have olt := P.olt; have ol := P.ol
  have h1048 : (ED m st.data i).load 0 1048 8 = BitVec.ofNat 64 (i + 1) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hQ.w24
  have h1104 : (ED m st.data i).load 0 1104 8 = BitVec.ofNat 64 (nOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hc.rw.word_at (by simp [rs]))
  have h1112 : (ED m st.data i).load 0 1112 8 = m.regs.get64 .rsi :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hc.rw.word_at (by simp [rs]))
  have hcond : (SBool.cmp .ult .W64 (.load 0 1048 8) (.load 0 1104 8)).eval (ED m st.data i) =
      decide (i + 1 < nOf m) := by
    show CmpOp.apply .ult .W64 ((ED m st.data i).load 0 1048 8) ((ED m st.data i).load 0 1104 8) = _
    rw [h1048, h1104, ultN (by omega) (by omega)]
  ok_split wQ2_ok with hsp hcx hsi hkp hdg hww hr
  refine walk_thenW hp wQ2 (ed_wf hpre hQ) (by walk_ret)
    (allWithin_box wQ2 wQ2_w (r := 2) (lo := 0) (hi := 32) rfl (by decide) (covOutD hpre hQ.lt)) hQ.pc
      (ed_match hpre hQ)
    ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hc1 : (SBool.cmp .ult .W64 (.load 0 1048 8) (.load 0 1104 8)).eval (ED m st.data i) = true := hc'.1
    rw [hcond] at hc1
    have hl : i + 1 < nOf m := of_decide_eq_true hc1
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', q2rc hpre hQ hm', hl, (hm'.regs .rcx _ hcx).trans h1048, (hm'.regs .rsi _ hsi).trans h1112,
      (hkq .r15 (by simp)).trans (hQ.r15.trans (by rw [Nat.mul_add, Nat.mul_one])),
      (hkq .rbx (by simp)).trans (hQ.rbx.trans (congrArg _ (by omega))), (hkq .r13 (by simp)).trans hQ.r13,
      (hkq .r14 (by simp)).trans (hQ.r14.trans (by rw [show nOf m - (i + 1) + 1 = nOf m - i by omega]))⟩
  · have hc1 : (SBool.cmp .ult .W64 (.load 0 1048 8) (.load 0 1104 8)).eval (ED m st.data i) = false := hc'.1
    rw [hcond] at hc1
    have hl : i + 1 = nOf m := by have := of_decide_eq_false hc1; omega
    have h := q2rc hpre hQ hm'
    refine ⟨hpc', h.cf, (hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbp (by simp)))).trans hc.rbp,
      ?_, ?_⟩
    · rw [← hl]; exact h.done
    · rw [← hl]; exact h.frame

/-- **The epilogue**: the saves popped, the return. -/
theorem xstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X356 k m st) : Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := mapSA hpre hX.cf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hpo hmem
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_w (fun _ h => by simp at h)) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  refine ⟨exit_ret rfl hmS (by decide) (hX.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (by rw [← sa_add m, BitVec.add_assoc]; rfl),
    hd ▸ hX.done, hd ▸ hX.frame, exit_saved hm' rfl hmS hpo (fun p hp => ?_)
      (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved])).elim), hd ▸ hX.cf.kept,
    hm'.df.trans (hX.cf.df.trans rfl)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

@[expose] public section

section
variable [XHostV]

/-- **A group of four inputs**: from its head to the next group's head or past the groups. -/
theorem groupW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post) {m : MachineData} (hpre : Pre m)
      {g : Nat}
    (st : MachineState) (hH : H72 k m g st) :
    Eventually (wstep (Wt m)) (fun st' => H72 k m (g + 1) st' ∨ R304 k m st') st := by
  refine Eventually.bindW (gHeadW hp hms hpre st hH) fun st1 h1 =>
    Eventually.bindW (bcastW hp hmc hpre st1 h1) fun st2 h2 => ?_
  have hC : Eventually (wstep (Wt m)) (C107 k m g) st2 := Eventually.bindW (startW hp hpre st2 h2) fun st3 h3 =>
    h3.elim (fun hK => blocksW hp hpm hpre st3 hK) fun hC => .done _ hC
  exact Eventually.bindW hC fun st3 hC => Eventually.bindW (tailW hp hmc hpre st3 hC) fun st4 hV =>
    Eventually.bindW (vstepW hp hpm hpre st4 hV) fun st5 hA => fstepW hp hpre st5 hA

/-- **The groups**: from the first group's head, past the groups. -/
theorem groupsW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (hH : H72 k m 0 st) : Eventually (wstep (Wt m)) (R304 k m) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := R304 k m) (fun j st => ∃ g, j = ngOf m - g ∧ H72 k m g st)
    (fun _ st ⟨g, hj, hH⟩ => Eventually.monoW (groupW hp hms hmc hpm hpre st hH) fun st' h =>
      h.elim (fun hH' => .inr ⟨ngOf m - (g + 1), by have := hH.gc.lt; unfold ngOf at hj ⊢; omega, g + 1, rfl, hH'⟩)
        .inl)
    ⟨0, rfl, hH⟩

/-- **The remaining inputs**: from input `i`, each through `hash_from_state`, to the epilogue. -/
theorem restW {k : Nat} (hp : Placed code k)
    (hhf : SpecW (Labels.label hfsL) HashFromState.Pre HashFromState.Wt HashFromState.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hQ : Q324 k m i st) :
    Eventually (wstep (Wt m)) (X356 k m) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := X356 k m) (fun j st => ∃ i, j = nOf m - i ∧ Q324 k m i st)
    (fun _ st ⟨i, hj, hQ⟩ => Eventually.bindW (qstepW hp hhf hpre st hQ) fun st1 h1 =>
      Eventually.monoW (q2stepW hp hpre st1 h1) fun st' h =>
        h.elim (fun hQ' => .inr ⟨nOf m - (i + 1), by have := hQ.lt; omega, i + 1, rfl, hQ'⟩) .inl)
    ⟨i, rfl, hQ⟩

/-- **The contract**: placed anywhere, `hash_many_from_state_uninit` writes digest `i`, Keccak-256 from `state` over
input `i`, for every `i < out.len() / 32`. -/
theorem specW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    (hhf : SpecW (Labels.label hfsL) HashFromState.Pre HashFromState.Wt HashFromState.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryEW hp hpre) fun st1 h1 => Eventually.bindW (entryPW hp hpre st1 h1) fun st2 h2 => ?_
  have hR : Eventually (wstep (Wt m)) (R304 k m) st2 :=
    h2.elim (fun hH => groupsW hp hms hmc hpm hpre st2 hH) fun hR => .done _ hR
  refine Eventually.bindW hR fun st3 hR => Eventually.bindW (rstepW hp hpre st3 hR) fun st4 h4 => ?_
  have hX : Eventually (wstep (Wt m)) (X356 k m) st4 :=
    h4.elim (fun hX => .done _ hX) fun hQ => restW hp hhf hpre st4 hQ
  exact Eventually.bindW hX fun st5 hX => xstepW hp hpre st5 hX

end

end

end X86.Pilot.HashMany
