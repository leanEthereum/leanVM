module

public import X86.Cfg.SpecWNC13BodyG

/-!
# `gkr::Layer::pass`' pool task, every step's writes confined: the fold (`mul_unreduced`, `reduce`, `SplitEq::lanes`)

The pilot's `s195`, `s217`, `lanes_step`, `s220` over `wstep (Wt m)`.
-/

namespace X86.Pilot.NC13BodyF

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.GkrMsgModel (addA add8 mul8 mulU8 accOff)

@[expose] public section

section
variable [XHostV]

/-- **A fold turn through `mul_unreduced`**: the lower values copied, `r (lo + hi)` unreduced at 1056. -/
theorem s195W {k : Nat} (hp : Placed code k)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post) :
    S195W k := by
  intro m hpre b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hfi := h.fi
  have htc := hfi.gi.tc
  have hgw := hfi.gi.gw
  have ht := hgw.t3
  have hi8 := h.i8
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  -- The turn's rows.
  have hRB := rows_bound hP.sp (hP.rowsM t ht) (hP.rNw t ht) hfi.np
  have hRN := hP.rNw t ht
  unfold NoWrap at hRN
  have hrP := (rowsP m t).isLt
  let rb := rowsP m t + rX m task j + BitVec.ofNat 64 (256 * i)
  have erb : rb.toNat = (rowsP m t).toNat + (rX m task j).toNat + 256 * i := by
    simp only [rb, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨hmR, hnR⟩ := part_ok (hP.rMap t ht) (hP.rNw t ht) hk (b := rb) (n := 256) (by omega) (by omega)
  have hRZ : ∀ p, InRange (Z m) 8200 p → ¬ InRange rb 256 p := fun p hz hr => by
    refine ((hpre.zRd p hz).1 t ht).1 ?_
    rw [inRange_iff (by omega)] at hr ⊢
    omega
  have aGR : Apart (G m) 2368 rb 256 := apart_pt hnG hnR (by decide) (by decide) fun p hr hg => by
    rw [inRange_iff (by omega)] at hg
    exact hRZ p (by rw [inRange_iff (by omega)]; omega) hr
  -- A word of the turn's rows, kept since the entry.
  have hrow : ∀ o, o + 8 ≤ 256 → word st.data.dmem (rb + BitVec.ofNat 64 o) = word m.dmem (rb + BitVec.ofNat 64 o) :=
    fun o ho => by
      have e : rb + BitVec.ofNat 64 o = rowsP m t + BitVec.ofNat 64 ((rX m task j).toNat + 256 * i + o) := by
        simp only [rb]
        rw [toN (rX m task j), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
      rw [e]
      exact rdW htc.frame (fun p hp => ((wr_rd hpre (frT_wr hp)).1 t ht).1) (hP.rNw t ht) (by omega)
  have hloA : ∀ e, ∀ o, at8 m (loA m t task j i e) o = word m.dmem (rb + BitVec.ofNat 64 (lof e + o)) :=
    fun e o => by
      unfold at8 loA lof
      simp only [rb]
      rw [BitVec.add_assoc (rowsP m t + rX m task j), BitVec.add_assoc (rowsP m t + rX m task j), ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, Nat.add_assoc]
  -- The walk.
  let E := Env.ofMachine st.data [(G m, 2368), (rb, 256)] (fun _ => 0) (Host.addrOf (k + 217)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmR, hnR⟩, trivial⟩ (by simp [E, aGR])
  have hm : Match E SR st.data := by
    have h0 : Match E (init [2368, 256] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm,
        hfi.r13.trans (eval_ptr rfl 1056).symm, hfi.rbx.trans (eval_ptr rfl 800).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := rb) (n := 256) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
      (BitVec.ofNat 64 2)) = _
    rw [hfi.r14, h.r12, mulN, ofInt_natLit]
    simp only [BinOp.apply, low_W64, ext_W64, rb]
    rw [show 128 * i * 2 = 256 * i by omega, BitVec.add_assoc (rowsP m t + rX m task j),
      BitVec.add_assoc (rowsP m t + rX m task j), BitVec.add_comm (BitVec.ofNat 64 224)]
  ok_split wR_1 with kp bx dx si di sp r13 ww rg
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_box wR wR_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LimX (G m).toNat [(0, 24, 32), (0, 256, 512)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hcf1 : CallFrame m (SA m) (svWs m) st1.data := by
    refine htc.cf.keep hf1 (fun p hp j' hj h' => svWs_G hP p hp j' hj ?_) hm1.df (hm1.kept hwf)
    obtain ⟨q, hq, h1, h2⟩ := h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (dsimp only at h1 h2; exact ⟨by omega, by omega⟩)
  have hW1 : ∀ p, LimX (G m).toNat [(0, 24, 32), (0, 256, 512)] p →
      ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 512) := fun p hp => by
    rw [limX_cons, limX_cons] at hp
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr hp
    · exact absurd hp limX_nil
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hfw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wR.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have hld : ∀ o, o + 8 ≤ 256 → (Sym.load 1 o 8).eval E = word m.dmem (rb + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl hmR ho).trans (hrow o ho)
  -- The copies.
  have hlo : ∀ e < 8, ∀ hh < 2, fwd m st1.data.dmem (loc e + 8 * hh) = loV m t task j i e hh := fun e he hh hhh => by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp wR_lo e (List.mem_range.mpr he)) hh (List.mem_range.mpr hhh)
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have := loc_range he
    have := lof_lt he
    rw [hfw1 _ (by omega), hc.1, hld _ (by omega)]
    unfold loV
    rw [hloA]
  have hlh : ∀ e < 8, ∀ hh < 2, fwd m st1.data.dmem (384 + 16 * e + 8 * hh) =
      add8 (loV m t task j i) (hiV m t task j i) e hh := fun e he hh hhh => by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp wR_lo e (List.mem_range.mpr he)) hh (List.mem_range.mpr hhh)
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have := lof_lt he
    rw [hfw1 _ (by omega), hc.2]
    show (Sym.load 1 _ 8).eval E ^^^ (Sym.load 1 _ 8).eval E = _
    rw [hld _ (by omega), hld _ (by omega)]
    unfold add8 loV hiV
    rw [hloA, hloA, show lof e + 64 + 8 * hh = lof e + (64 + 8 * hh) by omega]
  -- `mul_unreduced`'s precondition.
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have eS : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 928 :=
    (hm1.regs .rsi _ si).trans (eval_ptr rfl 928)
  have eR : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 384 := (hm1.regs .rdx _ dx).trans (eval_ptr rfl 384)
  have eO : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 1056 :=
    (hm1.regs .rdi _ di).trans (eval_ptr rfl 1056)
  have hPre : MulUnreduced.Pre st1.data := by
    obtain ⟨sM, sN⟩ := mapG hP hk1 (o := 928) (n := 128) (by decide)
    obtain ⟨rM, rN⟩ := mapG hP hk1 (o := 384) (n := 128) (by decide)
    obtain ⟨oM, oN⟩ := mapG hP hk1 (o := 1056) (n := 256) (by decide)
    obtain ⟨kM, kN⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    have e1 := g_add hP (o := 928) (by decide)
    have e2 := g_add hP (o := 384) (by decide)
    have e3 := g_add hP (o := 1056) (by decide)
    have e4 := g_add hP (o := 24) (by decide)
    exact ⟨eS ▸ sM, eS ▸ sN, eR ▸ rM, eR ▸ rN, eO ▸ oM, eO ▸ oN, hsp1 ▸ kM, hsp1 ▸ kN,
      by rw [eS, e1]; omega, by rw [eR, e2]; omega, by rw [eO, e3]; omega,
      by rw [eS, eR]; unfold Apart; rw [e1, e2]; omega, by rw [eS, eO]; unfold Apart; rw [e1, e3]; omega,
      by rw [eS, hsp1]; unfold Apart; rw [e1, e4]; omega, by rw [eR, eO]; unfold Apart; rw [e2, e3]; omega,
      by rw [eR, hsp1]; unfold Apart; rw [e2, e4]; omega, by rw [eO, hsp1]; unfold Apart; rw [e3, e4]; omega⟩
  refine CallFrame.stepW hcf1 hpc1 hmul hPre (fun p h => gWin hpre.toPre (o := 1056) (n := 256) (by decide) p
      (by simp only [MulUnreduced.Wt, eO] at h; exact h)) (X := InRange (G m + BitVec.ofNat 64 1056) 256)
    (fun d' hq => ⟨eO ▸ hq.2.1, hq.2.2⟩) (svWs_off hP (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2, -⟩ := hq
  rw [eO] at hf2
  have e3 := g_add hP (o := 1056) (by decide)
  have hX : ∀ p, (LimX (G m).toNat [(0, 24, 32), (0, 256, 512)] p ∨ InRange (G m + BitVec.ofNat 64 1056) 256 p) →
      FIOk m p := fun p hp => by
    unfold FIOk Prot
    rcases hp with hp | hp
    · have := hW1 p hp; omega
    · rw [inRange_iff (by rw [e3]; omega), e3] at hp; omega
  have hf := hf1.trans hf2
  have hfw2 : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 1056 ∨ 1312 ≤ o) →
      fwd m st2.data.dmem o = fwd m st1.data.dmem o := fun o ho h1 => fwd_keep hP hf2 ho fun p hq => by
    rw [inRange_iff (by rw [e3]; omega), e3] at hq; omega
  have hg := grp_of htc ht hgw.jlt
  refine ⟨hpc2, fi_keep hpre hfi hf hX (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2
    ((hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx).trans (eval_ptr rfl 800)))
    ((hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r13).trans (eval_ptr rfl 1056)))
    ((hcs2 .r14 rfl).trans (keep_reg hm1 kp .r14 (by simp)))
    ((hcs2 .r15 rfl).trans (keep_reg hm1 kp .r15 (by simp))), hi8,
    (hcs2 .r12 rfl).trans ((keep_reg hm1 kp .r12 (by simp)).trans h.r12),
    fun q hq => (out_keep hpre hg hf hX (by omega)).trans (h.out q hq),
    fun e he hh hh' => (hfw2 _ (by have := loc_range he; omega) (by have := loc_range he; omega)).trans
      (hlo e he hh hh'), fun e he c hc q hq => ?_⟩
  -- The products.
  have hA : ∀ hh < 2, MulUnreduced.aW st1.data e hh = rV m e hh := fun hh hhh => by
    unfold MulUnreduced.aW
    rw [eS, offG]
    refine (fwd_keep hP hf1 (o := 928 + (16 * e + 8 * hh)) (by omega) fun p hq => ?_).trans
      (by rw [← Nat.add_assoc]; exact hfi.splat e he hh hhh)
    have := hW1 p hq
    omega
  have hB : ∀ hh < 2, MulUnreduced.bW st1.data e hh = add8 (loV m t task j i) (hiV m t task j i) e hh :=
    fun hh hhh => by
      unfold MulUnreduced.bW
      rw [eR, offG, ← Nat.add_assoc]
      exact hlh e he hh hhh
  unfold fwd
  rw [← offG, ← eO]
  unfold accOff
  rw [hwd e he c hc q hq, hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
  rfl

end

end

end X86.Pilot.NC13BodyF

namespace X86.Pilot.NC13BodyF

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.GkrMsgModel (addA add8 mul8 mulU8 accOff)

@[expose] public section

section
variable [XHostV]

/-- **Through `Acc8::reduce`**: `r (lo + hi)` at 800. -/
theorem s217W {k : Nat} (hp : Placed code k)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    S217W k := by
  intro m hpre b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hfi := h.fi
  have htc := hfi.gi.tc
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  let E := Env.ofMachine st.data [(G m, 2368)] (fun _ => 0) (Host.addrOf (k + 220)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (by simp [E])
  have hm : Match E SU st.data := by
    have h0 : Match E (init [2368] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm, hfi.r13.trans (eval_ptr rfl 1056).symm,
        hfi.rbx.trans (eval_ptr rfl 800).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)
  ok_split wU_ok with kp bx si di sp r13 ret ww rg
  refine walk_thenW hp wU hwf (by walk_ret)
    (allWithin_box wU wU_cw (r := 0) (lo := 0) (hi := 2368) rfl (by decide) (covG hpre.toPre)) h.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hf1⟩ := walkF hP rfl hm1 hwf ww (by decide) htc.cf
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have eA : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 1056 := (hm1.regs .rsi _ si).trans (eval_ptr rfl 1056)
  have eO : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 800 := (hm1.regs .rdi _ di).trans (eval_ptr rfl 800)
  have hW1 : ∀ p, LimX (G m).toNat [(0, 24, 32)] p → (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 :=
    fun p hp => by
      rw [limX_cons] at hp
      exact hp.elim id fun h => absurd h limX_nil
  -- `G_SPILL` kept, apart from the stack.
  have hF1 := htc.frame.trans hf1
  have hTw : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho => rdW hF1 (fun p hp => by
    rcases hp with hp | hp
    · exact (wr_rd hpre (frT_wr hp)).2.1
    · have := hW1 p hp
      exact (hpre.zRd p (by rw [inRange_iff (by omega)]; omega)).2.1) hP.tNw ho
  have hTZ : ∀ o n, o + n ≤ 2368 → 0 < n → Apart AccReduce.T 16 (G m + BitVec.ofNat 64 o) n := fun o n ho hn => by
    have e := g_add hP (o := o) (by omega)
    refine apart_pt hP.tNw (by unfold NoWrap; rw [e]; omega) (by decide) hn fun p hp => ?_
    rw [inRange_iff (by rw [e]; omega), e] at hp
    exact (hpre.zRd p (by rw [inRange_iff (by omega)]; omega)).2.1
  have hPre : AccReduce.Pre st1.data := by
    obtain ⟨aM, aN⟩ := mapG hP hk1 (o := 1056) (n := 256) (by decide)
    obtain ⟨oM, oN⟩ := mapG hP hk1 (o := 800) (n := 128) (by decide)
    obtain ⟨kM, kN⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    have e1 := g_add hP (o := 1056) (by decide)
    have e2 := g_add hP (o := 800) (by decide)
    have e3 := g_add hP (o := 24) (by decide)
    have h0 := hTw 0 (by decide)
    simp only [BitVec.add_zero] at h0
    exact ⟨eA ▸ aM, eA ▸ aN, eO ▸ oM, eO ▸ oN, hsp1 ▸ kM, hsp1 ▸ kN, hP.tMap.of_kept hk1, hP.tNw, h0.trans hP.t0,
      (hTw 8 (by decide)).trans hP.t1, by rw [eA, e1]; omega, by rw [eO, e2]; omega,
      by rw [eA, eO]; unfold Apart; rw [e1, e2]; omega, by rw [eA, hsp1]; unfold Apart; rw [e1, e3]; omega,
      by rw [eA]; exact Or.symm (hTZ 1056 256 (by decide) (by decide)),
      by rw [eO, hsp1]; unfold Apart; rw [e2, e3]; omega,
      by rw [eO]; exact Or.symm (hTZ 800 128 (by decide) (by decide)),
      by rw [hsp1]; exact Or.symm (hTZ 24 8 (by decide) (by decide))⟩
  refine CallFrame.stepW hcf1 hpc1 hred hPre (fun p h => gWin hpre.toPre (o := 800) (n := 128) (by decide) p
      (by simp only [AccReduce.Wt, eO] at h; exact h)) (X := InRange (G m + BitVec.ofNat 64 800) 128)
    (fun d' hq => ⟨eO ▸ hq.2.1, hq.2.2⟩) (svWs_off hP (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2, -⟩ := hq
  rw [eO] at hf2
  have e2 := g_add hP (o := 800) (by decide)
  have hX : ∀ p, (LimX (G m).toNat [(0, 24, 32)] p ∨ InRange (G m + BitVec.ofNat 64 800) 128 p) → FIOk m p :=
    fun p hp => by
      unfold FIOk Prot
      rcases hp with hp | hp
      · have := hW1 p hp; omega
      · rw [inRange_iff (by rw [e2]; omega), e2] at hp; omega
  have hf := hf1.trans hf2
  have hfw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 800 ∨ 928 ≤ o) → (o + 8 ≤ 24 ∨ 32 ≤ o) →
      fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h1 h2 => fwd_keep hP hf ho fun p hq => by
    rcases hq with hq | hq
    · have := hW1 p hq; omega
    · rw [inRange_iff (by rw [e2]; omega), e2] at hq; omega
  have hg := grp_of htc hfi.gi.gw.t3 hfi.gi.gw.jlt
  refine ⟨hpc2, fi_keep hpre hfi hf hX (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2
    ((hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx).trans (eval_ptr rfl 800)))
    ((hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r13).trans (eval_ptr rfl 1056)))
    ((hcs2 .r14 rfl).trans (keep_reg hm1 kp .r14 (by simp)))
    ((hcs2 .r15 rfl).trans (keep_reg hm1 kp .r15 (by simp))), h.i8,
    (hcs2 .r12 rfl).trans ((keep_reg hm1 kp .r12 (by simp)).trans h.r12),
    fun q hq => (out_keep hpre hg hf hX (by have := h.i8; omega)).trans (h.out q hq),
    fun e he hh hh' => (hfw _ (by have := loc_range he; omega) (by have := loc_range he; omega)
      (by have := loc_range he; omega)).trans (h.lo e he hh hh'), fun e he c hc => ?_⟩
  have hacc : ∀ h' < 2, AccReduce.accW st1.data e c h' = mulU8 (rV m) (add8 (loV m t task j i) (hiV m t task j i))
      e c h' := fun h' hh' => by
    unfold AccReduce.accW
    rw [eA, offG]
    refine (fwd_keep hP hf1 (o := 1056 + accOff e c h') (by unfold accOff; omega) fun p hq => ?_).trans
      (h.mu e he c hc h' hh')
    have := hW1 p hq
    omega
  unfold fwd
  rw [show 800 + 16 * e + 8 * c = 800 + (16 * e + 8 * c) by omega, ← offG, ← eO, hwd e he c hc,
    hacc 0 (by decide), hacc 1 (by decide), red_mulU]

end

end

end X86.Pilot.NC13BodyF

namespace X86.Pilot.NC13BodyLanes

open X86.Pilot.LayerMulAdd (mulE)
open X86.Sym X86.Cfg X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Task X86.Pilot.NC13Steps2
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13Steps3b

@[expose] public section

section
variable [XHostV]

/-- **A call to `SplitEq::lanes`** from the frame (output at 1056, RSP at 24) on `eq` at `kk`, its writes as numbers. -/
theorem lanes_stepW {k i : Nat} {m : MachineData} (hpre : PreX m) (heqp : EqPre m) {b task t j : Nat}
    (hg : Grp m b task t j) (heq : eqS m ≠ 0) {kk : BitVec 64}
    (hkk : kk ∈ [gK m task j, gK m task j * 2, gK m task j * 2 + 1]) {env : Env} {st : MachineState}
    (hcf : CallFrame m (SA m) (svWs m) st.data) (hpc : Stop.Ok env k st (.call lanesL i))
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 24) (hdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1056)
    (hsi : st.data.regs.get64 .rsi = eqS m) (hdx : st.data.regs.get64 .rdx = kk) {X : BitVec 64 → Prop}
    (hfr : SameOutside m.dmem st.data.dmem X) (hX : ∀ p, X p → Wr m p)
    (hln : SpecW (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Wt SplitEqLanes.Post) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + BitVec.ofNat 64 32 →
      SameOutside st.data.dmem st'.data.dmem (fun p => (G m).toNat - 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24 ∨
        (G m).toNat + 1056 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1184) →
      CallFrame m (SA m) (svWs m) st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ e < 8, ∀ c < 2, fwd m st'.data.dmem (1056 + 16 * e + 8 * c) = eqL m kk e c) →
      Eventually (wstep (Wt m)) R st') : Eventually (wstep (Wt m)) R st := by
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hk : Kept m.dmem st.data.dmem := hcf.kept
  have k0 := hP.kNw
  unfold NoWrap at k0
  have hT : (SplitEqLanes.T st.data).toNat = (G m).toNat - 744 := by
    unfold SplitEqLanes.T
    rw [hsp, BitVec.toNat_sub, g_add hP (by decide), BitVec.toNat_ofNat]
    omega
  have hO : (G m + BitVec.ofNat 64 1056).toNat = (G m).toNat + 1056 := g_add hP (by decide)
  have eMp := heqp.eMap heq
  have eNw := heqp.eNw heq
  unfold NoWrap at eNw
  -- `eq`'s words and the bytes the walks wrote.
  have hapE : ∀ p, X p → ¬ InRange (eqS m) 56 p := fun p hp => (wr_rd hpre (hX p hp)).2.2 heq
  have hwS : ∀ o, o + 8 ≤ 56 → SplitEqLanes.wS st.data o = eqW m o := fun o ho => by
    unfold SplitEqLanes.wS SplitEqLanes.selfOf
    rw [hsi]
    exact rdW hfr hapE eNw ho
  have hlb : SplitEqLanes.lbOf st.data = eqLb m := by
    unfold SplitEqLanes.lbOf SplitEqLanes.selfOf eqLb
    rw [hsi, hfr _ fun h => hapE _ h (inR_of rfl (by decide))]
  have hkb : SplitEqLanes.kbOf st.data = kk <<< 3 := by
    unfold SplitEqLanes.kbOf
    rw [hdx]
  have hblk : SplitEqLanes.blkOf st.data = eqBlk m kk := by
    unfold SplitEqLanes.blkOf eqBlk
    rw [hkb, hlb]
  have hhiN : SplitEqLanes.hiN st.data = (eqW m 40).toNat := by
    unfold SplitEqLanes.hiN
    rw [hwS 40 (by decide)]
  have hloN : SplitEqLanes.loN st.data = (eqW m 16).toNat := by
    unfold SplitEqLanes.loN
    rw [hwS 16 (by decide)]
  have hat : SplitEqLanes.atOf st.data = eqAt m kk := by
    unfold SplitEqLanes.atOf eqAt
    rw [hwS 16 (by decide), hkb]
  have hok := hpre.eqOk heq b task t j hg kk hkk
  have tN := hP.tNw
  unfold NoWrap at tN
  have hT16 : ∀ p, X p → ¬ InRange AccReduce.T 16 p := fun p hp => (wr_rd hpre (hX p hp)).2.1
  have hZb : ∀ i < 776, InRange (Z m) 8200 (SplitEqLanes.T st.data + BitVec.ofNat 64 i) := fun i hi => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hZo : ∀ i < 128, InRange (Z m) 8200 (G m + BitVec.ofNat 64 1056 + BitVec.ofNat 64 i) := fun i hi => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  have hTn : NoWrap (SplitEqLanes.T st.data) 776 := by unfold NoWrap; omega
  have hOn : NoWrap (G m + BitVec.ofNat 64 1056) 128 := by unfold NoWrap; omega
  have hEn : NoWrap (eqS m) 56 := heqp.eNw heq
  have hhiE : SplitEqLanes.hiE st.data = eqW m 32 + BitVec.ofNat 64 (16 * eqBlk m kk) := by
    unfold SplitEqLanes.hiE
    rw [hwS 32 (by decide), hblk]
  have hloE : SplitEqLanes.loE st.data = eqW m 8 + BitVec.ofNat 64 (16 * eqAt m kk) := by
    unfold SplitEqLanes.loE
    rw [hwS 8 (by decide), hat]
  have hnLo : SplitEqLanes.nLo st.data = min 8 ((eqW m 16).toNat - eqAt m kk) := by
    unfold SplitEqLanes.nLo
    rw [hloN, hat]
  have hatlt : 1 ≤ (eqW m 16).toNat → eqAt m kk < (eqW m 16).toNat := fun h1 => by
    unfold eqAt
    rw [BitVec.toNat_and]
    have := Nat.and_le_left (n := (eqW m 16 + BitVec.ofNat 64 (2 ^ 64 - 1)).toNat) (m := (kk <<< 3).toNat)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
    have := (eqW m 16).isLt
    omega
  have hzW : ∀ i < 776, Wr m (SplitEqLanes.T st.data + BitVec.ofNat 64 i) := fun i hi => .inr (.inr (hZb i hi))
  have hPre : SplitEqLanes.Pre st.data :=
    { kLo := by rw [hsp, g_add hP (by decide)]; omega
      kMap := (part_ok hP.kMap hP.kNw hk (by rw [hT]; omega) (by rw [hT]; omega)).1
      kNw := hTn
      sMap := by unfold SplitEqLanes.selfOf; rw [hsi]; exact eMp.of_kept hk
      sNw := by unfold SplitEqLanes.selfOf; rw [hsi]; exact hEn
      oMap := by unfold SplitEqLanes.outOf; rw [hdi]; exact (mapG hP hk (o := 1056) (n := 128) (by decide)).1
      oNw := by unfold SplitEqLanes.outOf; rw [hdi]; exact hOn
      oAl := by unfold SplitEqLanes.outOf; rw [hdi, hO]; omega
      lb := by rw [hlb]; exact hok.1
      gMap := hP.tMap.of_kept hk
      gNw := hP.tNw
      g0 := by
        have h0 := rdW hfr hT16 hP.tNw (o := 0) (by decide)
        rw [BitVec.add_zero] at h0
        rw [h0]
        exact hP.t0
      g1 := (rdW hfr hT16 hP.tNw (o := 8) (by decide)).trans hP.t1
      sK := by
        unfold SplitEqLanes.selfOf
        rw [hsi]
        exact apart_of hEn hTn (by decide) (by decide) fun i hi => z_eq hpre heq (hZb i hi)
      oK := by unfold SplitEqLanes.outOf Apart; rw [hdi, hO, hT]; omega
      sO := by
        unfold SplitEqLanes.selfOf SplitEqLanes.outOf
        rw [hsi, hdi]
        exact apart_of hEn hOn (by decide) (by decide) fun i hi => z_eq hpre heq (hZo i hi)
      gK := apart_of hP.tNw hTn (by decide) (by decide) fun i hi => (hpre.zRd _ (hZb i hi)).2.1
      gO := by
        unfold SplitEqLanes.outOf
        rw [hdi]
        exact apart_of hP.tNw hOn (by decide) (by decide) fun i hi => (hpre.zRd _ (hZo i hi)).2.1
      rd := fun hb => by
        rw [hblk, hhiN] at hb
        have hsel : SplitEqLanes.selfOf st.data = eqS m := hsi
        exact rd_ok hpre heqp hg heq hkk hk hTn hzW hhiE hloE hnLo hloN hsel hb (hatlt (hok.2 hb).1) }
  have hlv : ∀ e h o, h < 2 → o = 16 * (eqAt m kk + e) + 8 * h → SplitEqLanes.lv st.data e h =
      if eqAt m kk + e < (eqW m 16).toNat then at8 m (eqW m 8) o else 0 := by
    intro e h o hh ho
    unfold SplitEqLanes.lv
    rw [hat, hloN]
    by_cases hc : eqAt m kk + e < (eqW m 16).toNat
    · simp only [hc, ↓reduceIte]
      rw [hloE, offG, show 16 * eqAt m kk + (16 * e + 8 * h) = o by omega]
      exact tabW hfr (fun p hp => (hpre.eqT heq p (hX p hp)).1) (by omega)
    · simp only [hc, ↓reduceIte]
  have hhv : eqBlk m kk < (eqW m 40).toNat → ∀ h o, h < 2 → o = 16 * eqBlk m kk + 8 * h →
      SplitEqLanes.hv st.data h = at8 m (eqW m 32) o := fun hb h o hh ho => by
    unfold SplitEqLanes.hv
    rw [hhiE, offG, show 16 * eqBlk m kk + 8 * h = o by omega]
    exact tabW hfr (fun p hp => (hpre.eqT heq p (hX p hp)).2) (by omega)
  have hsv : ∀ p ∈ svWs m, ∀ j < 8, ¬(InRange (SplitEqLanes.outOf st.data) 128
      (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange (SplitEqLanes.T st.data) 768 (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := by
    intro p hp j hj h
    have := svWs_in hP p hp j hj
    unfold SplitEqLanes.outOf at h
    rw [hdi, inRange_iff (by omega), inRange_iff (by omega), hO, hT] at h
    omega
  refine CallFrame.stepW hcf hpc hln hPre (fun p hp => by
      simp only [SplitEqLanes.Wt, SplitEqLanes.outOf] at hp
      rw [hdi, inRange_iff (by omega), inRange_iff (by omega), hO, hT] at hp
      rcases hp with hp | hp
      · exact gW hpre.toPre (lo := 0) (hi := 1184) (by omega) (by omega) (by decide) (by decide)
      · exact gW hpre.toPre (lo := 744) (hi := 24) (by omega) (by omega) (by decide) (by decide))
          (X := fun p => InRange (SplitEqLanes.outOf st.data) 128 p ∨
    InRange (SplitEqLanes.T st.data) 768 p) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hsv
    fun st' hpc' hsp' hq hcf' hcs' => cont st' hpc' (rsp_back hsp hsp') (hq.2.2.1.mono fun p hp => ?_) hcf' hcs' ?_
  · unfold SplitEqLanes.outOf at hp
    rw [hdi, inRange_iff (by omega), inRange_iff (by omega), hO, hT] at hp
    omega
  · intro e he c hc
    unfold fwd
    rw [show G m + BitVec.ofNat 64 (1056 + 16 * e + 8 * c) =
      SplitEqLanes.outOf st.data + BitVec.ofNat 64 (16 * e + 8 * c) by
        unfold SplitEqLanes.outOf
        rw [hdi, offG, show 1056 + (16 * e + 8 * c) = 1056 + 16 * e + 8 * c by omega]]
    by_cases hb : eqBlk m kk < (eqW m 40).toNat
    · rw [hq.1 (by rw [hblk, hhiN]; exact hb) e he c hc, hlv e 0 (16 * (eqAt m kk + e)) (by decide) (by omega),
        hlv e 1 (16 * (eqAt m kk + e) + 8) (by decide) (by omega), hhv hb 0 (16 * eqBlk m kk) (by decide) (by omega),
        hhv hb 1 (16 * eqBlk m kk + 8) (by decide) (by omega)]
      rw [eqL_in hb]
    · unfold eqL
      simp only [hb, ↓reduceIte]
      rw [show 16 * e + 8 * c = 8 * (2 * e + c) by omega]
      exact hq.2.1 (by rw [hblk, hhiN]; omega) (2 * e + c) (by omega)

end

end

end X86.Pilot.NC13BodyLanes

namespace X86.Pilot.NC13BodyF

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN X86.Pilot.NC13BodyLanes
open X86.Pilot.GkrMsgModel (addA add8 mul8 mulU8 accOff)

@[expose] public section

section
variable [XHostV]

/-- **A turn's values stored**: the next turn, the group's end without `eq`, or through `SplitEq::lanes`. -/
theorem s220W {k : Nat} (hp : Placed code k)
    (hln : SpecW (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Wt SplitEqLanes.Post) :
    S220W k := by
  intro m hpre heqp b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hfi := h.fi
  have hgi := hfi.gi
  have htc := hgi.tc
  have hgw := hgi.gw
  have ht := hgw.t3
  have hi8 := h.i8
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  have hg := grp_of htc ht hgw.jlt
  have hGn := hP.gNw b task t j hg
  have hGZ := hpre.zGrp b task t j hg
  unfold NoWrap at hGn
  unfold Apart at hGZ
  let gb := grA m t task j + BitVec.ofNat 64 (128 * i)
  have egb : gb.toNat = (grA m t task j).toNat + 128 * i := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmB, hnB⟩ := part_ok (hP.gMap b task t j hg) (hP.gNw b task t j hg) hk (b := gb) (n := 128)
    (by omega) (by omega)
  have aGB : Apart (G m) 2368 gb 128 := by unfold Apart; rw [egb]; omega
  let E := Env.ofMachine st.data [(G m, 2368), (gb, 128)] (fun _ => 0) (Host.addrOf (k + 246)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmB, hnB⟩, trivial⟩ (by simp [E, aGB])
  have hm : Match E SO st.data := by
    have h0 : Match E (init [2368, 128] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm,
        hfi.r13.trans (eval_ptr rfl 1056).symm, hfi.rbx.trans (eval_ptr rfl 800).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := gb) (n := 128) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r12) = _
    rw [hfi.r15, h.r12, show BitVec.ofInt 64 0 = 0 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  ok_split wO_1 with k0 bx0 sp0 r120 r130 ww0 rg0 k1 bx1 dx1 sp1 r131 ww1 rg1 k2 bx2 dx2 si2 di2 sp2 r132 r142 ww2 rg2
  have hld0 : ∀ o, o + 8 ≤ 2368 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho =>
    load_eq (r := 0) rfl hmG ho
  -- What a leaf of `wO` writes: the stack at 24 and the turn's values.
  have leaf : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st1.data →
      writesWithin S lim = true → lim.all (fun q => q == (0, 24, 32) || q == (1, 0, 128)) = true →
      S.regions = [2368, 128] → ((List.range 8).all fun e => (List.range 2).all fun h =>
        loadSym S.mem 1 (16 * e + 8 * h) 8 ==
          .bin .xor .W64 (.load 0 (loc e + 8 * h) 8) (.load 0 (800 + 16 * e + 8 * h) 8)) = true →
      CallFrame m (SA m) (svWs m) st1.data ∧
      SameOutside st.data.dmem st1.data.dmem (fun p => (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 ∨
        gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) ∧
      (∀ q < 128, 16 * i ≤ q → q < 16 * i + 16 →
        word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q) ∧
      (∀ q < 128, (q < 16 * i ∨ 16 * i + 16 ≤ q) →
        word st1.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
          word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q))) := by
    intro S st1 lim hm1 hww hl hrg hout
    have hf : SameOutside st.data.dmem st1.data.dmem (fun p => (G m).toNat + 24 ≤ p.toNat ∧
        p.toNat < (G m).toNat + 32 ∨ gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) :=
      (hm1.sameOutside_within hwf hww).mono fun p ⟨q, hq, b', sz, hb, h1, h2⟩ => by
        have := List.all_eq_true.mp hl q hq
        simp only [Bool.or_eq_true, beq_iff_eq] at this
        rcases this with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact .inl ⟨h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact .inr ⟨by simpa using h1, h2⟩
    refine ⟨htc.cf.keep hf (fun p hp j' hj h' => ?_) hm1.df (hm1.kept hwf), hf, fun q hq h1 h2 => ?_,
      fun q hq h1 => ?_⟩
    · have := svWs_in hP p hp j' hj
      omega
    · obtain ⟨r, rfl⟩ : ∃ r, q = 16 * i + r := ⟨q - 16 * i, by omega⟩
      have hc := List.all_eq_true.mp (List.all_eq_true.mp hout (r / 2) (List.mem_range.mpr (by omega))) (r % 2)
        (List.mem_range.mpr (by omega))
      simp only [beq_iff_eq] at hc
      have hlr := loc_range (e := r / 2) (by omega)
      rw [show 16 * i + r = 16 * i + 2 * (r / 2) + r % 2 by omega, grpW_fold hfi.np hfi.rs (by omega) (by omega),
        show grA m t task j + BitVec.ofNat 64 (8 * (16 * i + 2 * (r / 2) + r % 2)) =
          gb + BitVec.ofNat 64 (16 * (r / 2) + 8 * (r % 2)) by
            simp only [gb]
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            congr 2
            omega,
        hm1.word hwf (r := 1) (sz := 128) (by rw [hrg]; rfl) rfl (by omega), hc]
      show (Sym.load 0 _ 8).eval E ^^^ (Sym.load 0 _ 8).eval E = _
      rw [hld0 _ (by omega), hld0 _ (by omega), h.lo _ (by omega) _ (by omega),
        show 800 + 16 * (r / 2) + 8 * (r % 2) = 800 + 16 * (r / 2) + 8 * (r % 2) from rfl,
        h.red _ (by omega) _ (by omega)]
    · have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
        toNat_add_ofNat _ _ (by omega)
      exact keepW hf (by rw [e]; omega) fun p hp => by
        rw [e]
        have := egb
        omega
  -- The turn's counter and the leaf conditions.
  have hr12 : (Sym.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)).eval E = BitVec.ofNat 64 (128 * (i + 1)) := by
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 18446744073709551488) = _
    rw [h.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hcI : ((SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E = true
      ↔ i = 7) := by
    show decide ((Sym.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)).eval E = BitVec.ofNat 64 1024) = true ↔ _
    rw [hr12, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    · intro e
      rw [e]
  have hcE : ((SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 56 8) (.load 0 56 8)) (.lit 0)).eval E = true ↔
      eqS m = 0) := by
    show decide (BinOp.apply .and .W64 ((Sym.load 0 56 8).eval E) ((Sym.load 0 56 8).eval E) = BitVec.ofNat 64 0)
      = true ↔ _
    rw [hld0 56 (by decide), hfi.w56, decide_eq_true_eq]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rfl
  -- The group's words after a leaf: the cut through its writes.
  have hXt : ∀ p, ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 ∨
      gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) → InRange (grA m t task j) 1024 p ∨
        ((Z m).toNat ≤ p.toNat ∧ p.toNat < (Z m).toNat + 8200 ∧ ¬ Prot m p) := fun p hp => by
    rcases hp with hp | hp
    · exact .inr ⟨by omega, by omega, by unfold Prot; omega⟩
    · exact .inl (by rw [inRange_iff (by omega)]; omega)
  have hv : ∀ (d : MachineData), (∀ q < 128, 16 * i ≤ q → q < 16 * i + 16 →
      word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q) →
      (∀ q < 128, (q < 16 * i ∨ 16 * i + 16 ≤ q) → word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
        word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q))) →
      ∀ q < 128, word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
        word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) ∨
        word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q := fun d hn ho q hq => by
    by_cases h1 : 16 * i ≤ q ∧ q < 16 * i + 16
    · exact .inr (hn q hq h1.1 h1.2)
    · exact .inl (ho q hq (by omega))
  have hall : ∀ (d : MachineData), (∀ q < 128, 16 * i ≤ q → q < 16 * i + 16 →
      word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q) →
      (∀ q < 128, (q < 16 * i ∨ 16 * i + 16 ≤ q) → word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) =
        word st.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q))) →
      ∀ q < 16 * (i + 1), word d.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q :=
    fun d hn ho q hq => by
      by_cases h1 : q < 16 * i
      · rw [ho q (by omega) (.inl h1)]
        exact h.out q h1
      · exact hn q (by omega) (by omega) (by omega)
  have hfwK : ∀ (d : DataMem), SameOutside st.data.dmem d (fun p => (G m).toNat + 24 ≤ p.toNat ∧
      p.toNat < (G m).toNat + 32 ∨ gb.toNat ≤ p.toNat ∧ p.toNat < gb.toNat + 128) →
      ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 24 ∨ 32 ≤ o) → fwd m d o = fwd m st.data.dmem o :=
    fun d hf o ho h1 => fwd_keep hP hf ho fun p hp => by omega
  refine walk_thenW hp wO hwf (by walk_ret)
    (NC15Model.cov2 wO wO_cw rfl rfl (covG hpre.toPre)
      (fun q h1 h2 => covGrp hpre.toPre hg q (by omega) (by omega))) h.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- The next turn.
    have hc1 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E =
        false := by simpa [CondsOk, AllOf, SBool.eval] using hc
    have hi : i + 1 < 8 := by
      have : ¬ i = 7 := fun e => by rw [hcI.mpr e] at hc1; cases hc1
      omega
    obtain ⟨hcf1, hf1, hn1, ho1⟩ := leaf _ st1 _ hm1 ww0 (by decide) rg0
      (List.all_eq_true.mp wO_out _ (by simp))
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 32 := (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 32)
    have hbp := (keep_reg hm1 k0 .rbp (by simp)).trans htc.rbp
    have hfw := hfwK _ hf1
    refine .done _ (.inl ⟨hpc1, ⟨⟨tc_grp hpre htc hg hf1 hXt (hv _ hn1 ho1) hsp hbp hcf1,
      ⟨ht, hgw.jlt, (hfw 64 (by decide) (by omega)).trans hgw.w64, (hfw 72 (by decide) (by omega)).trans hgw.w72,
        (hfw 88 (by decide) (by omega)).trans hgw.w88, (hfw 176 (by decide) (by omega)).trans hgw.w176⟩,
      (hfw 40 (by decide) (by omega)).trans hgi.w40, (hfw 80 (by decide) (by omega)).trans hgi.w80⟩,
      fun c hc e he c' hc' q hq => (hfw _ (by unfold accOff; omega) (by unfold accOff; omega)).trans
        (hfi.acc c hc e he c' hc' q hq), hfi.np, hfi.rs, (hfw 56 (by decide) (by omega)).trans hfi.w56,
      fun e he hh hh' => (hfw _ (by omega) (by omega)).trans (hfi.splat e he hh hh'),
      (hm1.regs .rbx _ bx0).trans (eval_ptr rfl 800), (hm1.regs .r13 _ r130).trans (eval_ptr rfl 1056),
      (keep_reg hm1 k0 .r14 (by simp)).trans hfi.r14, (keep_reg hm1 k0 .r15 (by simp)).trans hfi.r15⟩, hi,
      (hm1.regs .r12 _ r120).trans hr12, hall _ hn1 ho1⟩)
  · -- Without `eq`: the group's end.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 56 8) (.load 0 56 8)) (.lit 0)).eval E = true ∧
        (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E = true := by
      simpa [CondsOk, AllOf, SBool.eval] using hc
    have heq := hcE.mp hc1.1
    have hi := hcI.mp hc1.2
    subst hi
    obtain ⟨hcf1, hf1, hn1, ho1⟩ := leaf _ st1 _ hm1 ww1 (by decide) rg1
      (List.all_eq_true.mp wO_out _ (by simp))
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 32 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 32)
    have hbp := (keep_reg hm1 k1 .rbp (by simp)).trans htc.rbp
    have hfw := hfwK _ hf1
    refine .done _ (.inr (.inl ⟨hpc1, tc_next (tc_grp hpre htc hg hf1 hXt (hv _ hn1 ho1) hsp hbp hcf1)
      (hall _ hn1 ho1), ⟨ht, hgw.jlt, (hfw 64 (by decide) (by omega)).trans hgw.w64,
        (hfw 72 (by decide) (by omega)).trans hgw.w72, (hfw 88 (by decide) (by omega)).trans hgw.w88,
        (hfw 176 (by decide) (by omega)).trans hgw.w176⟩, fun c hc e he c' hc' q hq => ?_,
      (hm1.regs .rbx _ bx1).trans ((hld0 48 (by decide)).trans htc.w48),
      (hm1.regs .rdx _ dx1).trans ((hld0 40 (by decide)).trans hgi.w40),
      (hm1.regs .r13 _ r131).trans ((hld0 88 (by decide)).trans hgw.w88),
      (keep_reg hm1 k1 .r15 (by simp)).trans hfi.r15⟩))
    rw [hfw _ (by unfold accOff; omega) (by unfold accOff; omega), hfi.acc c hc e he c' hc' q hq, accTo_succ]
    have hz : grpAcc m t task j c = NC13Model.zA := by simp [grpAcc, heq]
    rw [hz]
    simp [addA, NC13Model.zA]
  · -- Through `lanes`.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 56 8) (.load 0 56 8)) (.lit 0)).eval E = false ∧
        (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) (.lit 1024)).eval E = true := by
      simpa [CondsOk, AllOf, SBool.eval] using hc
    have heq : eqS m ≠ 0 := fun e => by rw [hcE.mpr e] at hc1; cases hc1.1
    have hi := hcI.mp hc1.2
    subst hi
    obtain ⟨hcf1, hf1, hn1, ho1⟩ := leaf _ st1 _ hm1 ww2 (by decide) rg2
      (List.all_eq_true.mp wO_out _ (by simp))
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp2).trans (eval_ptr rfl 24)
    refine lanes_stepW hpre heqp hg heq (kk := gK m task j) (by simp) hcf1 hpc1 hsp
      ((hm1.regs .rdi _ di2).trans (eval_ptr rfl 1056))
      ((hm1.regs .rsi _ si2).trans ((hld0 56 (by decide)).trans hfi.w56))
      ((hm1.regs .rdx _ dx2).trans ((hld0 80 (by decide)).trans hgi.w80)) (htc.frame.trans hf1) (fun p hp => ?_) hln
      fun st2 hpc2 hsp2 hf2 hcf2 hcs2 hlanes => .done _ ?_
    · rcases hp with hp | hp | hp
      · exact frT_wr hp
      · exact .inr (.inr (by rw [inRange_iff (by omega)]; omega))
      · exact .inr (.inl ⟨b, task, t, j, hg, by rw [inRange_iff (by omega)]; omega⟩)
    have hX2 : ∀ p, ((G m).toNat - 744 ≤ p.toNat ∧ p.toNat < (G m).toNat + 24 ∨
        (G m).toNat + 1056 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1184) → FIOk m p := fun p hp => by
      unfold FIOk Prot; omega
    have hf := hf1.trans hf2
    have hfw : ∀ o, o + 8 ≤ 2368 → 32 ≤ o → (o + 8 ≤ 1056 ∨ 1184 ≤ o) →
        fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho h1 h2 => fwd_keep hP hf ho fun p hp => by
      rcases hp with hp | hp <;> omega
    have hbp := (hcs2 .rbp rfl).trans ((keep_reg hm1 k2 .rbp (by simp)).trans htc.rbp)
    have hout : ∀ q < 128, word st2.data.dmem (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q :=
      fun q hq => (out_keep hpre hg hf2 hX2 hq).trans (hall _ hn1 ho1 q (by omega))
    refine .inr (.inr ⟨hpc2, ⟨tc_grp hpre htc hg hf (fun p hp => by
        rcases hp with hp | hp
        · exact hXt p hp
        · have := hX2 p hp
          exact .inr ⟨this.1, this.2.1, this.2.2.1⟩)
        (fun q hq => .inr (hout q hq)) hsp2 hbp hcf2,
      ⟨ht, hgw.jlt, (hfw 64 (by decide) (by omega) (by omega)).trans hgw.w64,
        (hfw 72 (by decide) (by omega) (by omega)).trans hgw.w72,
        (hfw 88 (by decide) (by omega) (by omega)).trans hgw.w88,
        (hfw 176 (by decide) (by omega) (by omega)).trans hgw.w176⟩,
      (hfw 40 (by decide) (by omega) (by omega)).trans hgi.w40,
      (hfw 80 (by decide) (by omega) (by omega)).trans hgi.w80⟩,
      fun c hc e he c' hc' q hq => (hfw _ (by unfold accOff; omega) (by unfold accOff; omega)
        (by unfold accOff; omega)).trans (hfi.acc c hc e he c' hc' q hq), hfi.np, hfi.rs, heq, hout, hlanes,
      (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx2).trans ((hld0 48 (by decide)).trans htc.w48)),
      (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r132).trans ((hld0 88 (by decide)).trans hgw.w88)),
      (hcs2 .r14 rfl).trans ((hm1.regs .r14 _ r142).trans (eval_ptr rfl 1056)),
      (hcs2 .r15 rfl).trans ((keep_reg hm1 k2 .r15 (by simp)).trans hfi.r15)⟩)

end

end

end X86.Pilot.NC13BodyF
