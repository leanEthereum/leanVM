module

public import X86.Cfg.SpecWNC13BodyN

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: a group's head and the half groups (`known`)

The pilot's `s262_leaf`, `s262`, `s133_call`, `s133`, `s153` over `wstep (Wt m)`.
-/

namespace X86.Pilot.NC13BodyG

open X86.Sym X86.Cfg X86.Code.F.New_call_13 X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN

@[expose] public section

section
variable [XHost]

/-- The leaf facts of `wH i`, a call to `known`. -/
theorem s262_leafW {k : Nat} (hkn : SpecW (Labels.label knownL) GkrKnown.Pre GkrKnown.Wt GkrKnown.Post)
    {m : MachineData} (hO : OnesZ m) (hpre : PreX m) {b task t j i : Nat} {st : MachineState}
    (h : At262 k m b task t j i st)
    {S : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
      (Host.addrOf (k + 270)).toBitVec) S st1.data)
    (hwf : (Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
      (Host.addrOf (k + 270)).toBitVec).WF)
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
      (Host.addrOf (k + 270)).toBitVec) k st1 (.call knownL 270))
    (kp : keeps S [.rbp, .r13, .r15] = true) (bx : S.reg .rbx = some (.load 0 (400 + 8 * i) 8))
    (cx : S.reg .rcx = some (.lit 16)) (dx : S.reg .rdx = some (.bin .shl .W64 (.load 0 (400 + 8 * i) 8) (.lit 4)))
    (si : S.reg .rsi = some (.load 1 40 8)) (di : S.reg .rdi = some (.load 1 32 8)) (sp : S.reg .rsp = some (.ptr 0 24))
    (r12 : S.reg .r12 = some (.lit i)) (ww : writesWithin S [(0, 24, 32)] = true) :
    Eventually (wstep (Wt m)) (At270 k m b task t j i) st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have hgi := hni.gi
  have hgw := hgi.gw
  have ht := hgw.t3
  have hk : Kept m.dmem st.data.dmem := hgi.tc.cf.kept
  obtain ⟨hmG, -⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, -, -⟩ := treeR hP hk ht
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) hgi.tc.cf
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hlim : ∀ p, LimX (G m).toNat [(0, 24, 32)] p → (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 :=
    fun p hp => by
      rw [limX_cons] at hp
      exact hp.elim id fun hp => absurd hp limX_nil
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have e24 := g_add hP (o := 24) (by decide)
  have hdi : st1.data.regs.get64 .rdi = onesP m t := by
    rw [hm1.regs .rdi _ di]
    exact (load_eq rfl hmT (by decide)).trans (treeW hP hgi.tc.frame ht (by decide))
  have hsi : GkrKnown.lenOf st1.data = onesN m t := by
    unfold GkrKnown.lenOf
    rw [hm1.regs .rsi _ si]
    exact congrArg BitVec.toNat ((load_eq rfl hmT (by decide)).trans (treeW hP hgi.tc.frame ht (by decide)))
  have hw4 : (Sym.load 0 (400 + 8 * i) 8).eval (Env.ofMachine st.data [(G m, 2368),
      (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0) (Host.addrOf (k + 270)).toBitVec) = kH m task j i := by
    refine (load_eq rfl hmG (by have := h.i2; omega)).trans ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by have := h.i2; omega
    · exact hni.w400
    · exact hni.w408
  have hdx : st1.data.regs.get64 .rdx = kH m task j i <<< 4 := by
    rw [hm1.regs .rdx _ dx]
    show BinOp.apply .shl .W64 _ (BitVec.ofNat 64 4) = _
    rw [hw4, shl4]
  have hPre : GkrKnown.Pre st1.data := by
    have hz : (Z m).toNat ≤ (G m + BitVec.ofNat 64 24).toNat := by rw [e24]; omega
    have hz2 : (G m + BitVec.ofNat 64 24).toNat + 8 ≤ (Z m).toNat + 8200 := by rw [e24]; omega
    obtain ⟨h8m, h8n⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    refine ⟨?_, ?_, by rw [hsp1]; exact h8m, by rw [hsp1]; exact h8n, ?_⟩
    · rw [hdi, hsi]; exact (hpre.oMap t ht).of_kept hk1
    · rw [hdi, hsi]; exact hpre.oNw t ht
    · rw [hdi, hsi, hsp1]; exact onesAp hO hpre ht hz hz2
  refine CallFrame.stepW hcf1 hpc1 hkn hPre
    (fun _ h => h.elim) (X := fun _ => False) (fun d' hq => ⟨fun p _ => by rw [hq.2.1], hq.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hal, hd2, -⟩ := hq
  have hf2 : SameOutside st.data.dmem st2.data.dmem (LimX (G m).toNat [(0, 24, 32)]) := by rw [hd2]; exact hf1
  have hfw : ∀ o, o + 8 ≤ 2368 → (32 ≤ o ∨ o + 8 ≤ 24) → fwd m st2.data.dmem o = fwd m st.data.dmem o :=
    fun o ho ho' => fwd_keep hP hf2 ho fun p hp => by have := hlim p hp; omega
  have tc2 := tc_keep hpre hgi.tc hf2 (fun p hp => by
      have := hlim p hp
      unfold Prot
      omega) (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans hgi.tc.rbp)) hcf2
  have hknown : GkrKnown.known st1.data.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 =
      GkrKnown.known m.dmem (onesP m t) (onesN m t) (kH m task j i <<< 4) 16 :=
    known_keep hpre (hgi.tc.frame.trans hf1) (fun p hp => hp.elim frT_wr fun hp => .inr (.inr (by
      have := hlim p hp
      rw [inRange_iff (by omega)]
      omega))) ht _ _
  refine ⟨hpc2, ⟨⟨tc2, ⟨ht, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64,
    (hfw 72 (by decide) (by decide)).trans hgw.w72, (hfw 88 (by decide) (by decide)).trans hgw.w88,
    (hfw 176 (by decide) (by decide)).trans hgw.w176⟩, (hfw 40 (by decide) (by decide)).trans hgi.w40,
    (hfw 80 (by decide) (by decide)).trans hgi.w80⟩, hni.np, hni.rs, hni.eq,
    (hfw 56 (by decide) (by decide)).trans hni.w56,
    (hfw 400 (by decide) (by decide)).trans hni.w400, (hfw 408 (by decide) (by decide)).trans hni.w408,
    (hcs2 .r13 rfl).trans ((keep_reg hm1 kp .r13 (by simp)).trans hni.r13),
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans hni.r15)⟩, h.i2,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)).trans
      (h.acc c hc e he c' hc' q hq), ?_, ?_, ?_⟩
  · have hcx : st1.data.regs.get64 .rcx = 16 := hm1.regs .rcx _ cx
    rw [hal, hdi, hsi, hdx, hcx, hknown]
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ bx, hw4]
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ r12]
    rfl

/-- **A half group through `known`.** -/
theorem s262W {k : Nat} (hp : Placed code k)
    (hkn : SpecW (Labels.label knownL) GkrKnown.Pre GkrKnown.Wt GkrKnown.Post) :
    S262W k := by
  intro m hpre heqp b task t j i st h
  have hO : OnesZ m := heqp.oZ
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hni := h.ni
  have ht := hni.gi.gw.t3
  have hk : Kept m.dmem st.data.dmem := hni.gi.tc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  obtain ⟨eT, hmT, hnT, haT⟩ := treeR hP hk ht
  have aGT : Apart (G m) 2368 (treesP m + BitVec.ofNat 64 (48 * t)) 48 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 2368), (treesP m + BitVec.ofNat 64 (48 * t), 48)] (fun _ => 0)
    (Host.addrOf (k + 270)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmT, hnT⟩, trivial⟩ (by simp [E, aGT])
  have hm : ∀ i' : Nat, st.data.regs.get64 .rax = BitVec.ofNat 64 i' → st.data.regs.get64 .r12 = BitVec.ofNat 64 i' →
      Match E (((init [2368, 48] [(.rsp, .ptr 0 32), (.rax, .lit i'), (.r12, .lit i')]).withAlign 0 5).withAlias
        (.reg .r13) 1 0) st.data := fun i' hax h12 => by
    have h0 : Match E (init [2368, 48] [(.rsp, .ptr 0 32), (.rax, .lit i'), (.r12, .lit i')]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hni.gi.tc.rsp.trans (eval_ptr rfl 32).symm, hax, h12, trivial⟩ trivial
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (r := 1) rfl]
    show st.data.regs.get64 .r13 = _
    rw [hni.r13]
    simp
  obtain rfl | rfl : i = 0 ∨ i = 1 := by have := h.i2; omega
  · ok_split wH0_ok with kp ax bx cx dx si di sp r12 ret ww rg
    refine walk_thenW hp wH0 hwf (by walk_ret)
      (allWithin_box wH0 wH0_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc
        (hm 0 h.rax h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    exact s262_leafW hkn hO hpre h hm1 hwf hpc1 (keeps_sub kp (by simp)) bx cx dx si di sp r12 ww
  · ok_split wH1_ok with kp ax bx cx dx si di sp r12 ret ww rg
    refine walk_thenW hp wH1 hwf (by walk_ret)
      (allWithin_box wH1 wH1_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc
        (hm 1 h.rax h.r12) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    exact s262_leafW hkn hO hpre h hm1 hwf hpc1 (keeps_sub kp (by simp)) bx cx dx si di sp r12 ww


/-! ## A group's head -/

/-- `wG`'s second leaf: through `known`. -/
theorem s133_callW (hkn : SpecW (Labels.label knownL) GkrKnown.Pre GkrKnown.Wt GkrKnown.Post) {k : Nat}
    {m : MachineData} (hO : OnesZ m) (hpre : PreX m) {b task t j : Nat} {st : MachineState}
    (h : At133 k m b task t j st)
    {st1 : MachineState} (hm1 : Match (EG k m t task j st) wG.S1 st1.data)
    (hnle : decide (rowsN m t ≤ span m * gK m task j * 4) = false)
    (hpc1 : Stop.Ok (EG k m t task j st) k st1 (.call knownL 153)) :
    Eventually (wstep (Wt m)) (At153 k m b task t j) st1 := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have htc := h.tc
  have hgw := h.gw
  have ht := hgw.t3
  have hwf := eg_wf hpre h
  obtain ⟨lC, lS, lT, lK, lKS, -⟩ := eg_loads hpre h
  ok_split wG_1 with kp cx dx si di sp r12 r14 m40 m80 ww rg
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hlim : ∀ p : BitVec 64, LimX (G m).toNat [(0, 24, 32), (0, 40, 48), (0, 80, 88)] p →
      (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 ∨
      (G m).toNat + 40 ≤ p.toNat ∧ p.toNat < (G m).toNat + 48 ∨
      (G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 88 := fun p hp => by
    simp only [limX_cons] at hp
    rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)
    · exact absurd hp limX_nil
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have e24 := g_add hP (o := 24) (by decide)
  have hdi : st1.data.regs.get64 .rdi = onesP m t := (hm1.regs .rdi _ di).trans (lT 32 (by decide))
  have hsi : GkrKnown.lenOf st1.data = onesN m t := by
    unfold GkrKnown.lenOf
    rw [hm1.regs .rsi _ si]
    exact congrArg BitVec.toNat (lT 40 (by decide))
  have hPre : GkrKnown.Pre st1.data := by
    have hz : (Z m).toNat ≤ (G m + BitVec.ofNat 64 24).toNat := by rw [e24]; omega
    have hz2 : (G m + BitVec.ofNat 64 24).toNat + 8 ≤ (Z m).toNat + 8200 := by rw [e24]; omega
    obtain ⟨h8m, h8n⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    refine ⟨?_, ?_, by rw [hsp1]; exact h8m, by rw [hsp1]; exact h8n, ?_⟩
    · rw [hdi, hsi]; exact (hpre.oMap t ht).of_kept hk1
    · rw [hdi, hsi]; exact hpre.oNw t ht
    · rw [hdi, hsi, hsp1]; exact onesAp hO hpre ht hz hz2
  refine CallFrame.stepW hcf1 hpc1 hkn hPre (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.1], hq.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hal, hd2, -⟩ := hq
  have hf2 : SameOutside st.data.dmem st2.data.dmem (LimX (G m).toNat [(0, 24, 32), (0, 40, 48), (0, 80, 88)]) := by
    rw [hd2]; exact hf1
  have hfw : ∀ o, o + 8 ≤ 2368 → (32 ≤ o ∧ o + 8 ≤ 40 ∨ 48 ≤ o ∧ o + 8 ≤ 80 ∨ 88 ≤ o) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o :=
    fun o ho ho' => fwd_keep hP hf2 ho fun p hp => by have := hlim p hp; omega
  have hw1 : ∀ o, o + 8 ≤ 2368 → fwd m st2.data.dmem o = (loadSym wG.S1.mem 0 o 8).eval (EG k m t task j st) :=
    fun o ho => by
      unfold fwd
      rw [hd2]
      exact hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have tc2 := tc_keep hpre htc hf2 (fun p hp => by
      have := hlim p hp
      unfold Prot
      omega) (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2
  have hknown : GkrKnown.known st1.data.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) =
      GkrKnown.known m.dmem (onesP m t) (onesN m t) (span m * gK m task j) (span m) :=
    known_keep hpre (htc.frame.trans hf1) (fun p hp => hp.elim frT_wr fun hp => .inr (.inr (by
      have := hlim p hp
      rw [inRange_iff (by omega)]
      omega))) ht _ _
  refine ⟨hpc2, ⟨tc2, ⟨ht, hgw.jlt, (hfw 64 (by decide) (by decide)).trans hgw.w64,
    (hfw 72 (by decide) (by decide)).trans hgw.w72, (hfw 88 (by decide) (by decide)).trans hgw.w88,
    (hfw 176 (by decide) (by decide)).trans hgw.w176⟩, ?_, ?_⟩,
    fun c hc e he c' hc' q hq => (hfw _ (by unfold GkrMsgModel.accOff; omega) (by omega)).trans
      (h.acc c hc e he c' hc' q hq), by simpa using hnle, ?_,
    (hcs2 .rbx rfl).trans ((keep_reg hm1 kp .rbx (by simp)).trans h.rbx), ?_,
    (hcs2 .r13 rfl).trans ((keep_reg hm1 kp .r13 (by simp)).trans h.r13), ?_,
    (hcs2 .r15 rfl).trans ((keep_reg hm1 kp .r15 (by simp)).trans h.r15)⟩
  · rw [hw1 40 (by decide), m40]
    exact h.rdx
  · rw [hw1 80 (by decide), m80]
    exact lK
  · have hcx : st1.data.regs.get64 .rcx = span m := (hm1.regs .rcx _ cx).trans lS
    have hdx : st1.data.regs.get64 .rdx = span m * gK m task j := (hm1.regs .rdx _ dx).trans lKS
    rw [hal, hdi, hsi, hdx, hcx, hknown]
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ r12]
    show BinOp.apply .sub .W64 ((Sym.load 3 16 8).eval _) (BinOp.apply .mul .W64 (kS.eval _)
      (BitVec.ofNat 64 4)) = _
    rw [lT 16 (by decide), lKS]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ r14]
    exact lKS

/-- **A group's head**: padded past the rows, or through `known`. -/
theorem s133W {k : Nat} (hp : Placed code k)
    (hkn : SpecW (Labels.label knownL) GkrKnown.Pre GkrKnown.Wt GkrKnown.Post) :
    S133W k := by
  intro m hpre heqp b task t j st h
  have hO : OnesZ m := heqp.oZ
  have hcond := (eg_loads hpre h).2.2.2.2.2
  refine walk_thenW hp wG (eg_wf hpre h) (by walk_ret)
    (NC15Model.cov2 wG wG_cw rfl rfl (covG hpre.toPre)
      (covGrp hpre.toPre (NC13BodyN.grp_of h.tc h.gw.t3 h.gw.jlt))) h.pc (eg_match hpre h)
        ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · exact .done _ (.inl (s133_pad hpre h hm1 (by rw [← hcond]; exact hc.1) hpc1))
  · exact Eventually.monoW (s133_callW hkn hO hpre h hm1 (by rw [← hcond]; exact hc.1) hpc1) fun _ h => .inr h

end

end

end X86.Pilot.NC13BodyG

namespace X86.Pilot.NC13BodyG

open X86.Sym X86.Cfg X86.Code.F.New_call_13 X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN

@[expose] public section

section
variable [XHost]

/-- **Back from a group's `known`**: padded, the group's end, the first half group, or the first fold turn. -/
theorem s153W {k : Nat} (hp : Placed code k) : S153W k := by
  intro m hpre b task t j st h
  obtain ⟨cAL, cTag, cEq, c128, -, -, -⟩ := eq_conds hpre h
  refine walk_thenW hp wQ (eq_wf hpre h) (by walk_ret)
    (NC15Model.cov2 wQ wQ_cw rfl rfl (covG hpre.toPre)
      (covGrp hpre.toPre (NC13BodyN.grp_of h.gi.tc h.gi.gw.t3 h.gi.gw.jlt))) h.pc (eq_match hpre h)
        ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have e1 := hc.1
    have e2 := hc.2.1
    have e3 := hc.2.2.1
    simp only at e1 e2 e3
    rw [cEq] at e1
    rw [snot, cTag] at e2
    rw [cAL] at e3
    exact .done _ (.inl (q0 hpre h hm1 hpc1 (by simpa using e3) (by simpa using e2) (by simpa using e1)))
  · have e1 := hc.1
    have e2 := hc.2.1
    have e3 := hc.2.2.1
    simp only at e1 e2 e3
    rw [cEq] at e1
    rw [snot, cTag] at e2
    rw [cAL] at e3
    exact .done _ (.inr (.inr (q1 hpre h hm1 hpc1 (by simpa using e3) (by simpa using e2) (by simpa using e1))))
  · have e1 := hc.1
    simp only at e1
    rw [c128] at e1
    cases e1
  · have e2 := hc.2.1
    have e3 := hc.2.2.1
    simp only at e2 e3
    rw [snot, cTag] at e2
    rw [cAL] at e3
    exact .done _ (.inr (.inl (q3 hpre h hm1 hpc1 (by simpa using e3) (by simpa using e2))))
  · have e3 := hc.1
    simp only at e3
    rw [cAL] at e3
    exact .done _ (.inl (q4 hpre h hm1 hpc1 (by simpa using e3)))

end

end

end X86.Pilot.NC13BodyG
