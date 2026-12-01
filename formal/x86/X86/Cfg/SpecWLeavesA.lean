module

public import X86.Cfg.SpecWLeavesKit

/-!
# `leaf::leaves`, every step's writes confined: the calls, the prologue, the exit, `g_pow`

The pilot's `mbuCall`, `redCall`, `entry`, `exitStep`, `hStepI` over `wstep (Wt m)`.
-/

namespace X86.Pilot.LeavesCalls

open X86.Sym X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv X86.Pilot.LeavesGeo
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **`mul_base_unreduced` of term `t`**: the broadcast weight times the factors, at 256. -/
theorem mbuCallW {k : Nat} (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
  {m : MachineData}
    (hpre : Pre m) {t : Nat} {env : Env} {st : MachineState} (hpc : Stop.Ok env k st (.call mbuL 235))
    (hC : MC m t st) : Eventually (wstep (Wt m)) (AM k m t) st := by
  have hB := hC.ctx.base
  refine call_leafW hpc hmbu (mbuPre hpre hB.cf.kept hC.rsi hC.rdi hC.rsp)
    (fun p h => fbW hpre (o := 256) (n := 256) (by decide) hC.rdi p h) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  simp only [reg] at hf hout
  rw [hC.rdi] at hf
  have hY : ∀ p, InRange (FB m + BitVec.ofNat 64 256) 256 p → (FB m).toNat + 256 ≤ p.toNat ∧
      p.toNat < (FB m).toNat + 512 := fun p hp => by have := inF hpre (o := 256) (n := 256) (by decide) hp; omega
  refine ⟨hpc2, ⟨hC.ctx.zr, hC.ctx.tl, (hsv.1 .r13 rfl).trans hC.ctx.r13,
    spill_keep hpre hC.ctx.spill hf fun p hp => by have := hY p hp; omega,
    base_call hpre hB hsv hf (fun p hp => inF_fb hpre (by decide) hp) (cws_off hpre (by rw [wordsOff_cws]; decide)
        (by decide))⟩,
    rsp_back hC.rsp hsp2, (hsv.1 .rbx rfl).trans hC.rbx, (hsv.1 .r14 rfl).trans hC.r14, fun w hw => ?_⟩
  have h0 := word_of_li (hout w hw)
  simp only [reg] at h0
  rw [hC.rdi, fb_off] at h0
  unfold fwd
  rw [h0, termOut_eq]
  unfold MulBaseUnreduced.outWord
  simp only [reg]
  rw [hC.rsi, fb_off, hC.fac _ (by omega)]
  have hb := hC.bc (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) (by omega)
  unfold fwd at hb
  rw [hb, show (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) % 2 = w / 4 % 2 by omega]

/-! ## `Acc8::reduce` -/

/-- **`reduce` of the accumulators after every term**: the reduced rows at 544. -/
theorem redCallW {k : Nat} (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
  {m : MachineData}
    (hpre : Pre m) {env : Env} {st : MachineState} (hpc : Stop.Ok env k st (.call redL 291)) (hR : RC m st) :
    Eventually (wstep (Wt m)) (AR k m) st := by
  have hB := hR.base
  refine call_leafW hpc hred (redPre hpre hB.cf.kept hB.fr hR.rsi hR.rdi hR.rsp)
    (fun p h => fbW hpre (o := 544) (n := 128) (by decide) hR.rdi p h) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  simp only [AccReduce.outOf] at hf hout
  rw [hR.rdi] at hf hout
  refine ⟨hpc2, hR.zr, rsp_back hR.rsp hsp2, (hsv.1 .rbx rfl).trans hR.rbx, (hsv.1 .r14 rfl).trans hR.r14,
    (hsv.1 .r15 rfl).trans hR.r15, fun e he c hc => ?_,
    base_call hpre hB hsv hf (fun p hp => inF_fb hpre (by decide) hp) (cws_off hpre (by rw [wordsOff_cws0]; decide)
      (by decide))⟩
  have h0 := hout e he c hc
  rw [fb_off] at h0
  unfold fwd
  rw [show 544 + 16 * e + 8 * c = 544 + (16 * e + 8 * c) by omega, h0]
  unfold AccReduce.accW
  simp only [AccReduce.accOf]
  rw [hR.rsi, fb_off, fb_off]
  have e0 := hR.acc (8 * (e / 2) + 4 * c + 2 * (e % 2)) (by omega)
  have e1 := hR.acc (8 * (e / 2) + 4 * c + 2 * (e % 2) + 1) (by omega)
  unfold fwd at e0 e1
  rw [show 256 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 0) = 256 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2)) by
    omega, e0, show 256 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 1) =
      256 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + 1) by omega, e1]

end

end

end X86.Pilot.LeavesCalls

namespace X86.Pilot.LeavesEntry

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail

@[expose] public section

section
variable [XHostV]

/-- **The entry**: the first term's head, `reduce`'s return, or the exit. -/
theorem entryW {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => LH k m 0 st ∨ AR k m st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hmS, hnS⟩ := LeavesExit.sa_part hpre
  have hS := sep hpre
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (LeavesExit.sa_add m)).symm, trivial⟩ trivial trivial
      trivial
  ok_split wE_ok with e_bp e_kp e0 e8 e16 e24 e32 e40 e48 e_ww e_rg e_sp
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hkr : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q =
      m.regs.get64 q := fun q hq => keeps_reg hm1 e_kp hq
  have hsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ e_sp]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 896) = _
    rw [ptr0 rfl]
    exact fb128 m
  have hbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ e_bp).trans (eval_ptr rfl 40)
  have hwE : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E0 :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [e_rg]; rfl) rfl ho
  have hcf1 : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hwE 0 (by decide)).trans (by rw [e0]; rfl)
    · exact (hwE 8 (by decide)).trans (by rw [e8]; rfl)
    · exact (hwE 16 (by decide)).trans (by rw [e16]; rfl)
    · exact (hwE 24 (by decide)).trans (by rw [e24]; rfl)
    · exact (hwE 32 (by decide)).trans (by rw [e32]; rfl)
    · exact (hwE 40 (by decide)).trans (by rw [e40]; rfl)
    · refine (hwE 48 (by decide)).trans ?_
      rw [e48]
      exact (load_eq (r := 0) rfl hmS (by decide)).trans (by rw [LeavesExit.sa_add])
  have hfr1 : SameOutside m.dmem st1.data.dmem (InRange (T m) 1104) :=
    (X86.Match.sameOutside_lim hm1 hwf0 e_ww (r := 0) (b := SA m) (sz := 56) rfl hnS (by decide)).mono
      fun a ⟨p, hp, h⟩ => by
        simp only [List.mem_singleton] at hp
        subst hp
        have h' : InRange (SA m) 48 a := by simpa using h
        rw [inRange_iff (by unfold NoWrap at hnS; omega)] at h'
        rw [inRange_iff (by omega)]
        omega
  -- The prologue.
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk1
  have tOn := hS.tOn
  have onN := hpre.onNw
  unfold Apart at tOn
  unfold NoWrap at onN
  have hon : BytesAt st1.data.dmem onesT onesBytes := hpre.onAt.of_sameOutside hfr1 fun i hi hx => by
    rw [onesBytes_length] at hi
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have mOn : Mapped st1.data.dmem onesT 128 := by
    have h := Mapped.of_bytesAt hon
    rwa [onesBytes_length] at h
  let EP := Env.ofMachine st1.data [(FB m, 1024), (selfP m, 64), (outP m, 128), (onesT, 128)] (fun _ => 0)
    (Host.addrOf (k + 291)).toBitVec
  have a1 := fbApart hpre hS.tS.symm
  have a2 := fbApart hpre hS.tO.symm
  have a3 := fbApart hpre hS.tOn.symm
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.sMap.of_kept hk1, hpre.sNw⟩, ⟨hpre.oMap.of_kept hk1, hpre.oNw⟩,
    ⟨mOn, hpre.onNw⟩, trivial⟩ (by simp [EP, a1, a2, a3, hS.sO, hS.sOn, hS.oOn])
  have hsw : ∀ o, o + 8 ≤ 64 → (Sym.load 1 o 8).eval EP = sw m o :=
    fun o ho => loadIn hpre hfr1 hk1 (r := 1) rfl hpre.sMap hpre.sNw hS.tS.symm ho
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [1024, 64, 128, 128] [(.rsp, .ptr 0 128), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
        [(onesL, 3)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hsp1.trans (eval_ptr rfl 128).symm,
        ((hkr .rsi (by simp)).trans (ptr0 (env := EP) rfl).symm), ((hkr .rdi (by simp)).trans (ptr0 (env := EP)
            rfl).symm),
        trivial⟩ ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    have hb3 : BytesAt EP.mem0 (EP.base 3) onesBytes := by
      rw [Env.base_eq (b := onesT) (n := 128) rfl]
      exact hon
    exact (h0.withAlign (alignF hpre rfl)).withKnownTable hb3 knownOnes
  have hB0 : BaseL m [] st1 := ⟨hbp1, hcf1, ⟨fun p hp => (nomatch hp), hm1.df, hk1⟩, hfr1⟩
  ok_split andL (andL wP_ok) with s0_sp s0_kp s0_out s0_ww s0_rg
  ok_split andR (andL wP_ok) with s1_sp s1_di s1_si s1_bx s1_14 s1_15 s1_kp s1_cs s1_acc s1_ww s1_rg
  ok_split andR wP_ok with s2_sp s2_bx s2_13 s2_14 s2_kp s2_cs s2_acc s2_ww s2_rg
  have hr8 : (Sym.reg .r8).eval EP = zW m := hkr .r8 (by simp)
  have hcR : ∀ b : Bool, (SBool.or (.cmp .ult .W64 (.load 1 40 8) (.reg .r8)) (.cmp .eq .W64 (.load 1 40 8)
      (.reg .r8))).eval EP = b → (b = true ↔ rowsN m ≤ zN m) := by
    intro b hb
    rw [← hb]
    show (CmpOp.apply .ult .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP) ||
      CmpOp.apply .eq .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP)) = true ↔ _
    rw [hsw 40 (by decide), hr8]
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, rowsN, zN]
    constructor
    · rintro (h | h)
      · omega
      · rw [h]; exact Nat.le_refl _
    · intro h
      rcases Nat.lt_or_ge (sw m 40).toNat (zW m).toNat with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by omega))
  have hcT : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval EP = b →
      (b = true ↔ termsN m = 0) := by
    intro b hb
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 16 8).eval EP) ((Sym.load 1 16 8).eval EP))
      (BitVec.ofNat 64 0) = true ↔ _
    rw [hsw 16 (by decide)]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, termsN]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have saN : ∀ (X : BitVec 64 → Prop), (∀ a, X a → ((FB m).toNat ≤ a.toNat ∧ a.toNat < (FB m).toNat + 1024) ∨
      ((outP m).toNat ≤ a.toNat ∧ a.toNat < (outP m).toNat + 128)) →
      ∀ p ∈ ws m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro X hX p hp i hi hx
    have tO := hS.tO
    have oN := hpre.oNw
    unfold Apart at tO
    unfold NoWrap at oN
    have hp1 : p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hX _ hx
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have frOut : ∀ a : BitVec 64, (((FB m).toNat ≤ a.toNat ∧ a.toNat < (FB m).toNat + 1024) ∨
      ((outP m).toNat ≤ a.toNat ∧ a.toNat < (outP m).toNat + 128)) → InRange (outP m) 128 a ∨ InRange (T m) 1104 a :=
    fun a h => by
      have oN := hpre.oNw
      unfold NoWrap at oN
      rcases h with h | h
      · exact .inr ((inRange_iff (by omega)).mpr (by omega))
      · exact .inl ((inRange_iff oN).mpr h)
  refine walk_thenW hp wP hwfP (by walk_ret)
    (NC15Model.cov2 wP wP_w rfl rfl (covF hpre) (covOut hpre)) hpc1 hmP
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => Eventually.monoW ?_ fun _ h => .inr (.inl h),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- `z ≥ rows`: `ONES`.
    have hge := (hcR _ hc.1).mp rfl
    have hf := hm'.sameOutside_within hwfP s0_ww
    refine ⟨hpc', (keeps_reg hm' s0_kp (by simp)).trans hbp1,
      hcf1.keep hf (saN _ fun a h => wP_frame (by decide) h) hm'.df (hm'.kept hwfP),
      (hfr1.trans hf).mono fun a h => h.elim .inr fun h => frOut a (wP_frame (by decide) h), fun e he c hc => ?_⟩
    rw [hm'.word hwfP (r := 2) (o := 16 * e + 8 * c) (sz := 128) (by rw [s0_rg]; rfl) rfl (by omega),
      show 16 * e + 8 * c = 8 * (2 * e + c) by omega,
      beq_iff_eq.mp (List.all_eq_true.mp s0_out (2 * e + c) (List.mem_range.mpr (by omega)))]
    unfold leafW oneW
    simp only [hge, ↓reduceIte, Sym.eval]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp
  · -- No term: `reduce` of zeros.
    have hlt : ¬ rowsN m ≤ zN m := fun h => by have := (hcR _ hc.2.1).mpr h; simp at this
    have h0 := (hcT _ hc.1).mp rfl
    have hBw : BaseL m [] st' := base_walk hpre hB0 hm' hwfP rfl s1_ww (by decide) (by decide)
      (keeps_reg hm' s1_kp (by simp))
    have hW : ∀ o, o + 8 ≤ 1024 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (o := o) (sz := 1024) (by rw [s1_rg]; rfl) rfl ho
    have hcs : ∀ o s, (o, s) ∈ cS.take 2 ++ (cS.drop 3).take 3 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) =
        s.eval EP := fun o s h => by
      have ho : o + 8 ≤ 1024 := by
        simp only [cS, List.take, List.drop, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at h
        omega
      rw [hW o ho, beq_iff_eq.mp (List.all_eq_true.mp s1_cs (o, s) h)]
    have hcc : CallFrame m (FB m) (cws0 m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df.trans hm1.df, hk1.trans (hm'.kept hwfP)⟩
      simp only [cws0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hcs 144 (.reg .r8) (by simp [cS])).trans hr8
      · exact (hcs 152 (.reg .rcx) (by simp [cS])).trans (hkr .rcx (by simp))
      · exact (hcs 168 (.load 1 16 8) (by simp [cS])).trans (hsw 16 (by decide))
      · refine (hcs 176 (.bin .sub .W64 (.load 1 40 8) (.reg .r8)) (by simp [cS])).trans ?_
        show BinOp.apply .sub .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP) = _
        rw [hsw 40 (by decide), hr8]
      · exact (hcs 184 (.reg .rdx) (by simp [cS])).trans (hkr .rdx (by simp))
    refine redCallW hred hpre hpc' ⟨by omega, (hm'.regs .rsp _ s1_sp).trans (eval_ptr rfl 120),
      (hm'.regs .rdi _ s1_di).trans (eval_ptr rfl 544), (hm'.regs .rsi _ s1_si).trans (eval_ptr rfl 256),
      (hm'.regs .rbx _ s1_bx).trans (eval_ptr rfl 544), (hm'.regs .r14 _ s1_14).trans (ptr0 rfl),
      (hm'.regs .r15 _ s1_15).trans (ptr0 rfl), fun w hw => ?_, ⟨hBw.rbp, hBw.cf, hcc, hBw.fr⟩⟩
    unfold fwd
    rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp s1_acc w (List.mem_range.mpr hw)), h0]
    rfl
  · -- The first term's head.
    have hlt : ¬ rowsN m ≤ zN m := fun h => by have := (hcR _ hc.2.1).mpr h; simp at this
    have h0 : termsN m ≠ 0 := fun h => by have := (hcT _ hc.1).mpr h; simp at this
    have hBw : BaseL m [] st' := base_walk hpre hB0 hm' hwfP rfl s2_ww (by decide) (by decide)
      (keeps_reg hm' s2_kp (by simp))
    have hW : ∀ o, o + 8 ≤ 1024 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP.S2.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (o := o) (sz := 1024) (by rw [s2_rg]; rfl) rfl ho
    have hcs : ∀ o s, (o, s) ∈ cS → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = s.eval EP := fun o s h => by
      have ho : o + 8 ≤ 1024 := by
        simp only [cS, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        omega
      rw [hW o ho, beq_iff_eq.mp (List.all_eq_true.mp s2_cs (o, s) h)]
    have hcc : CallFrame m (FB m) (cws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df.trans hm1.df, hk1.trans (hm'.kept hwfP)⟩
      simp only [cws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcs 144 (.reg .r8) (by simp [cS])).trans hr8
      · exact (hcs 152 (.reg .rcx) (by simp [cS])).trans (hkr .rcx (by simp))
      · refine (hcs 160 (.bin .add .W64 (.lit 8) (.reg .r8)) (by simp [cS])).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) ((Sym.reg .r8).eval EP) = _
        rw [hr8]
      · exact (hcs 168 (.load 1 16 8) (by simp [cS])).trans (hsw 16 (by decide))
      · refine (hcs 176 (.bin .sub .W64 (.load 1 40 8) (.reg .r8)) (by simp [cS])).trans ?_
        show BinOp.apply .sub .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .r8).eval EP) = _
        rw [hsw 40 (by decide), hr8]
      · exact (hcs 184 (.reg .rdx) (by simp [cS])).trans (hkr .rdx (by simp))
      · exact (hcs 208 (.ptr 1 0) (by simp [cS])).trans (ptr0 rfl)
      · exact (hcs 216 (.ptr 2 0) (by simp [cS])).trans (ptr0 rfl)
      · exact (hcs 232 (.load 1 8 8) (by simp [cS])).trans (hsw 8 (by decide))
    refine ⟨hpc', by omega, by omega, (hm'.regs .rsp _ s2_sp).trans (eval_ptr rfl 128),
      (hm'.regs .rbx _ s2_bx).trans (eval_ptr rfl 192), (hm'.regs .r13 _ s2_13).trans rfl,
      (hm'.regs .r14 _ s2_14).trans ((hsw 16 (by decide)).trans (toN _)), fun r hr => ?_,
      ⟨hBw.rbp, hBw.cf, hcc, hBw.fr⟩⟩
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp s2_acc r (List.mem_range.mpr hr)))]
    rfl

end

end

end X86.Pilot.LeavesEntry

namespace X86.Pilot.LeavesExit

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo

@[expose] public section

section
variable [XHostV]

/-- **The exit**: the pops and the return. -/
theorem exitStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := sa_part hpre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hcf := hX.cf
  have hmS' : Mapped st.data.dmem (SA m) 56 := hmS.of_kept hcf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS', hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hbx h12 h13 h14 h15 hbp hmem
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_w (fun _ h => by simp at h)) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hok : popsOk wX.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] = true := by
    simp [popsOk, popOf, hbx, h12, h13, h14, h15, hbp]
  have hw : ∀ o v, (o, v) ∈ ws m → word st.data.dmem (SA m + BitVec.ofNat 64 o) = v := fun o v h => hcf.word_at h
  refine ⟨exit_ret (r := 0) rfl hmS' (by decide) (hw 48 _ (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (by rw [← sa_add m, BitVec.add_assoc]; rfl), ?_, ?_, ?_⟩
  · rw [hd]
    exact hX.res
  · rw [hd]
    exact hX.fr
  · refine ⟨exit_saved hm' rfl hmS' hok (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hcf.kept, hm'.df.trans hcf.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by simpa using hw 0 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 8 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 16 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 24 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 32 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 40 _ (by simp [ws])⟩
    · exfalso
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hn (by simp)

end

end

end X86.Pilot.LeavesExit

namespace X86.Pilot.LeavesHeadI

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit

@[expose] public section

section
variable [XHostV]

/-- **An index term**: `g_pow(z)`, to `I2`. -/
theorem hStepIW {k : Nat} (hp : Placed code k)
  (hgp : SpecW (Labels.label gpowL) GPow.Pre (fun m => InRange (GPow.F m) 104) GPow.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LH k m t st) (hk2 : tag m t = 2) :
    Eventually (wstep (Wt m)) (I2 k m t) st := by
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := hpre.terms hH.zr t hH.tl
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hT.tT
  let R := [(FB m, 1024), (tA m t, 40)]
  let E := Env.ofMachine st.data R (accV m t) (Host.addrOf (k + 119)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hT.tMap.of_kept hk, hT.tNw⟩, trivial⟩ (by simp [E, R, a1])
  have hv : HV m t E := hv_of hpre hB hH.zr hT rfl rfl
  have hm : Match E SH st.data := by
    have h0 : Match E (init [1024, 40] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.rbx.trans (eval_ptr rfl 192).symm, trivial⟩ trivial trivial trivial
    refine match_withAcc ((h0.withAlign (alignF hpre rfl)).withAlias ?_) fun r hr => hH.acc r hr
    show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 8)) = _
    rw [hv.c232, hH.r13, mul40, Env.base_eq (b := tA m t) (n := 40) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  have eT0 := cT0 (E := E) hv.t0
  have eT1 := cT1 (E := E) hv.t0 hT.kind
  have hk2' : (tw m t 0).toNat = 2 := hk2
  ok_split wI_ok2 with i_sp i_di i_14 i_15 i_bx i_kp i_sl i_ww i_rg
  refine walk_thenW hp wI hwf (by walk_ret)
    (allWithin_box wI wI_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hH.pc hm
      ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · -- `g_pow`.
    intro st1 ⟨hm1, hc, hpc1⟩
    have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl i_ww (by decide) (by rw [wordsAvoid_cws]; decide)
      (keeps_reg hm1 i_kp (by simp))
    have hsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ i_sp).trans (eval_ptr rfl 120)
    refine call_leafW hpc1 hgp (gpowPre hpre hB1.cf.kept hB1.fr hsp1)
      (fun p h => rspW hpre (r := 120) (z := 104) (n := 104) hsp1 (by decide) (by decide) p h) fun st2 hpc2 hsp2 hQ =>
        .done _ ?_
    obtain ⟨hrax, hfr, hsv⟩ := hQ
    have hF : GPow.F st1.data = FB m + BitVec.ofNat 64 16 := by
      unfold GPow.F
      rw [hsp1, show (120 : Nat) = 16 + 104 from rfl, ← fb_off, BitVec.add_sub_cancel]
    rw [hF] at hfr
    refine ⟨hpc2, ⟨hH.zr, hH.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 i_kp (by simp)).trans hH.r13),
      spill_keep hpre (spill_of hm1 hwf rfl (by rw [i_rg]; rfl) i_sl) hfr fun p hp => by
        have := inF hpre (by decide) hp; omega,
      base_call hpre hB1 hsv hfr (fun p hp => inF_fb hpre (by decide) hp)
        (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide))⟩,
      hk2, rsp_back hsp1 hsp2, (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ i_bx).trans (eval_ptr rfl 192)),
      hrax.trans (gpow_eq hpre hB1.fr ((hm1.regs .rdi _ i_di).trans hv.c144)),
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ i_14).trans hv.t24),
      (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ i_15).trans hv.t32)⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT1] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT1] at h
    simp at h
    omega

end

end

end X86.Pilot.LeavesHeadI
