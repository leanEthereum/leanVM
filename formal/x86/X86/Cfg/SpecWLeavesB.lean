module

public import X86.Cfg.SpecWLeavesA

/-!
# `leaf::leaves`, every step's writes confined: the term heads

The pilot's `hStepF`, `hStepQc`, `hStepQp` (`partial` into the frame) over `wstep (Wt m)`.
-/

namespace X86.Pilot.LeavesHeadF

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit

@[expose] public section

section
variable [XHostV]

/-- **A column or product term, `n ≥ 8`**: `mul_base_unreduced` of a column, or a product's checks. -/
theorem hStepFW {k : Nat} (hp : Placed code k)
  (hmbu : SpecW (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LH k m t st) (hkind : tag m t ≠ 2)
    (hbig : 8 ≤ nN m) : Eventually (wstep (Wt m)) (fun s => AM k m t s ∨ P78 k m t s) st := by
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := hpre.terms hH.zr t hH.tl
  have hC := hT.colI hkind
  have hwn : wn m = 8 := Nat.min_eq_right hbig
  have dMap : Mapped m.dmem (dataA m (tI m t)) 64 := by have h := hC.dMap; rwa [hwn] at h
  have dNw : NoWrap (dataA m (tI m t)) 64 := by have h := hC.dNw; rwa [hwn] at h
  have dT : Apart (dataA m (tI m t)) 64 (T m) 1112 := by have h := hC.dT; rwa [hwn] at h
  have hd : Apart (hA m (tI m t)) 16 (dataA m (tI m t)) 64 := by have h := hC.hd; rwa [hwn] at h
  have dt : Apart (dataA m (tI m t)) 64 (tA m t) 40 := by have h := hC.dt; rwa [hwn] at h
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hT.tT
  have a2 := fbApart hpre hC.hT
  have a3 := fbApart hpre dT
  let R := [(FB m, 1024), (tA m t, 40), (hA m (tI m t), 16), (dataA m (tI m t), 64)]
  let E := Env.ofMachine st.data R (accV m t) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hT.tMap.of_kept hk, hT.tNw⟩, ⟨hC.hMap.of_kept hk, hC.hNw⟩,
    ⟨dMap.of_kept hk, dNw⟩, trivial⟩ (by simp [E, R, a1, a2, a3, hC.ht.symm, dt.symm, hd])
  have hv : HV m t E := hv_of hpre hB hH.zr hT rfl rfl
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 2 o 8).eval E = word m.dmem (hA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl hC.hMap hC.hNw hC.hT ho
  have hdd : ∀ o, o + 8 ≤ 64 → (Sym.load 3 o 8).eval E = word m.dmem (dataA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 3) rfl dMap dNw dT ho
  have hm : Match E SHf st.data := by
    have h0 : Match E (init [1024, 40, 16, 64] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.rbx.trans (eval_ptr rfl 192).symm, trivial⟩ trivial trivial trivial
    refine match_withAcc ((((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_).withAlias ?_) fun r hr => ?_
    · show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hv.c232, hH.r13, mul40, Env.base_eq (b := tA m t) (n := 40) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 1 8 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hv.c184, hv.t8, shl4, Env.base_eq (b := hA m (tI m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval E) (BinOp.apply .mul .W64 ((Sym.load 0 144 8).eval E)
        (BitVec.ofNat 64 8)) = _
      have h20 := hhd 0 (by decide)
      rw [BitVec.add_zero] at h20
      rw [h20, hv.c144, Env.base_eq (b := dataA m (tI m t)) (n := 64) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · exact hH.acc r hr
  -- The branch conditions.
  have hlen := hC.len
  rw [hwn] at hlen
  have hcl : colLen m (tI m t) < 2 ^ 64 := (word m.dmem (hA m (tI m t) + BitVec.ofNat 64 8)).isLt
  have hcn : colsN m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  have hnn : nN m < 2 ^ 64 := by have := (sw m 40).isLt; unfold nN rowsN; omega
  have eT0 := cT0 (E := E) hv.t0
  have eT1 := cT1 (E := E) hv.t0 hT.kind
  have eI := cUlt (E := E) hv.t8 hv.c152 (by unfold tI; exact (tw m t 8).isLt) hcn
  have eJ := cUlt (E := E) hv.t16 hv.c152 (by unfold tJ; exact (tw m t 16).isLt) hcn
  have eN7 := cN7 (E := E) hv.c176 hnn
  have eN8 := cN8 (E := E) hv.c176 hnn
  have eZ := cZ (E := E) hv.c144
  have h160 : (Sym.load 0 160 8).eval E = BitVec.ofNat 64 (zN m + 8) := by
    rw [hv.c160, toN (zW m)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.add_comm]
    rfl
  have eL := cL (E := E) h160 (by omega) (hhd 8 (by decide))
  have hi := hC.lt
  ok_split wF_ok4 with f_sp f_di f_si f_bx f_kp f_m0 f_m1 f_bc f_sl f_ww f_rg
  ok_split wF_ok10 with g_sp g_bx g_di g_si g_12 g_9 g_15 g_kp g_sl g_ww g_rg
  refine walk_thenW hp wF hwf (by walk_ret)
    (allWithin_box wF wF_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hH.pc hm
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eI] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eN7] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eZ] at h
    simp at h
    unfold zN at hlen
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eL] at h
    simp at h
    unfold colLen at hlen
    omega
  · -- A column: `mul_base_unreduced`.
    intro st' ⟨hm', hc, hpc'⟩
    have h0 := hc.2.2.2.2.1
    dsimp only at h0
    rw [eT0] at h0
    simp at h0
    have hk0 : tag m t = 0 := h0
    refine Eventually.monoW (mbuCallW hmbu hpre hpc' ⟨⟨hH.zr, hH.tl, (keeps_reg hm' f_kp (by simp)).trans hH.r13,
      spill_of hm' hwf rfl (by rw [f_rg]; rfl) f_sl,
      base_walk hpre hB hm' hwf rfl f_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm' f_kp (by simp))⟩,
      (hm'.regs .rsp _ f_sp).trans (eval_ptr rfl 120), (hm'.regs .rdi _ f_di).trans (eval_ptr rfl 256),
      (hm'.regs .rsi _ f_si).trans (eval_ptr rfl 544), (hm'.regs .rbx _ f_bx).trans (eval_ptr rfl 192),
      (keeps_reg hm' f_kp (by simp)).trans hH.r14,
      bc_of hm' hwf rfl (by rw [f_rg]; rfl) f_bc (by rw [hv.t24]; unfold wT; simp [hk0])
        (by rw [hv.t32]; unfold wT; simp [hk0]), fun e he => ?_⟩) fun _ h => .inl h
    rw [fac_of (hm'.vregs _ _ f_m0) (hm'.vregs _ _ f_m1) he, ld4_getD 3 0 he, Nat.zero_add, hdd _ (by omega)]
    unfold kT ld
    simp [hk0, show e < nN m by omega]
  · intro st' ⟨_, hc, _⟩
    have h1 := hc.1
    dsimp only at h1
    have h0 := hc.2.1
    rw [eT1] at h1
    rw [eT0] at h0
    simp at h1 h0
    have hk3 := hT.kind
    unfold tag at hkind hk3
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eI] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eZ] at h
    simp at h
    unfold zN at hlen
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eL] at h
    simp at h
    unfold colLen at hlen
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    have h1 := hc.2.2.2.2.2.1
    have h0 := hc.2.2.2.2.2.2.1
    dsimp only at h0
    rw [eJ] at h
    rw [eT1] at h1
    rw [eT0] at h0
    simp at h h1 h0
    have hk1 : tag m t = 1 := by have := hT.kind; unfold tag; omega
    have := (hT.colJ hk1).lt
    omega
  · -- A product's checks.
    intro st' ⟨hm', hc, hpc'⟩
    have h1 := hc.2.2.2.2.2.1
    dsimp only at h1
    have h0 := hc.2.2.2.2.2.2.1
    rw [eT1] at h1
    rw [eT0] at h0
    simp at h1 h0
    have hk1 : tag m t = 1 := by have := hT.kind; unfold tag; omega
    have h20 := hhd 0 (by decide)
    rw [BitVec.add_zero] at h20
    refine .done _ (.inr ⟨hpc', ⟨hH.zr, hH.tl, (keeps_reg hm' g_kp (by simp)).trans hH.r13,
      spill_of hm' hwf rfl (by rw [g_rg]; rfl) g_sl,
      base_walk hpre hB hm' hwf rfl g_ww (by decide) (by rw [wordsAvoid_cws]; decide) (keeps_reg hm' g_kp (by simp))⟩,
      hk1, hbig, (hm'.regs .rsp _ g_sp).trans (eval_ptr rfl 128), (hm'.regs .rbx _ g_bx).trans (eval_ptr rfl 192),
      (hm'.regs .rdi _ g_di).trans hv.c184, (hm'.regs .rsi _ g_si).trans h20,
      (hm'.regs .r12 _ g_12).trans (hv.t16.trans (toN _).symm), (hm'.regs .r9 _ g_9).trans hv.t24,
      (hm'.regs .r15 _ g_15).trans hv.t32⟩)

end

end

end X86.Pilot.LeavesHeadF

namespace X86.Pilot.LeavesHeadQ

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit

@[expose] public section

section
variable [XHostV]

/-- **A column term, `n < 8`**: `partial` of its words, to `CQ`. -/
theorem hStepQcW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LH k m t st) (hk0 : tag m t = 0)
    (hsmall : nN m < 8) : Eventually (wstep (Wt m)) (CQ k m t) st := by
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := hpre.terms hH.zr t hH.tl
  have hC := hT.colI (by omega)
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hT.tT
  have a2 := fbApart hpre hC.hT
  let R := [(FB m, 1024), (tA m t, 40), (hA m (tI m t), 16)]
  let E := Env.ofMachine st.data R (accV m t) (Host.addrOf (k + 216)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hT.tMap.of_kept hk, hT.tNw⟩, ⟨hC.hMap.of_kept hk, hC.hNw⟩, trivial⟩
    (by simp [E, R, a1, a2, hC.ht.symm])
  have hv : HV m t E := hv_of hpre hB hH.zr hT rfl rfl
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 2 o 8).eval E = word m.dmem (hA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl hC.hMap hC.hNw hC.hT ho
  have hm : Match E SHq st.data := by
    have h0 : Match E (init [1024, 40, 16] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.rbx.trans (eval_ptr rfl 192).symm, trivial⟩ trivial trivial trivial
    refine match_withAcc (((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_) fun r hr => hH.acc r hr
    · show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hv.c232, hH.r13, mul40, Env.base_eq (b := tA m t) (n := 40) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 1 8 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hv.c184, hv.t8, shl4, Env.base_eq (b := hA m (tI m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hcn : colsN m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  have hnn : nN m < 2 ^ 64 := by omega
  have eT0 := cT0 (E := E) hv.t0
  have eT1 := cT1 (E := E) hv.t0 hT.kind
  have eI := cUlt (E := E) hv.t8 hv.c152 (by unfold tI; exact (tw m t 8).isLt) hcn
  have eN7 := cN7 (E := E) hv.c176 hnn
  have hi := hC.lt
  have hk0' : (tw m t 0).toNat = 0 := hk0
  ok_split wQc_ok1 with q_sp q_di q_si q_dx q_cx q_8 q_12 q_14 q_bx q_15 q_kp q_sl q_ww q_rg
  refine walk_thenW hp wQc hwf (by walk_ret)
    (allWithin_box wQc wQc_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hH.pc hm
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eI] at h
    simp at h
    omega
  · -- `partial`.
    intro st1 ⟨hm1, hc, hpc1⟩
    have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl q_ww (by decide) (by rw [wordsAvoid_cws]; decide)
      (keeps_reg hm1 q_kp (by simp))
    have h20 := hhd 0 (by decide)
    rw [BitVec.add_zero] at h20
    obtain ⟨hP, hQ⟩ := partPre hpre hC hsmall hB1.cf.kept hB1.fr ((hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256))
      ((hm1.regs .rsi _ q_si).trans h20) ((hm1.regs .rdx _ q_dx).trans (hhd 8 (by decide)))
      ((hm1.regs .rcx _ q_cx).trans hv.c144) ((hm1.regs .r8 _ q_8).trans hv.c176)
      ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120))
    refine call_leafW hpc1 hpart hP (fun p h => h.elim
          (fun h => fbW hpre (o := 256) (n := 64) (by decide) ((hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256)) p h)
          (fun h => rspW hpre (r := 120) (z := 64) (n := 64) ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120))
            (by decide) (by decide) p h)) fun st2 hpc2 hsp2 hQ2 => .done _ ?_
    obtain ⟨hld, hfr, hsv⟩ := hQ st2.data hQ2
    have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 256) 64 p ∨ InRange (FB m + BitVec.ofNat 64 56) 64 p) →
        p.toNat < (FB m).toNat + 736 := fun p hp => hp.elim (fun h => by have := inF hpre (by decide) h; omega)
      (fun h => by have := inF hpre (by decide) h; omega)
    refine ⟨hpc2, ⟨hH.zr, hH.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 q_kp (by simp)).trans hH.r13),
      spill_keep hpre (spill_of hm1 hwf rfl (by rw [q_rg]; rfl) q_sl) hfr hX,
      base_call hpre hB1 hsv hfr (fun p hp => hp.elim (inF_fb hpre (by decide)) (inF_fb hpre (by decide)))
        fun q hq j hj hx => hx.elim (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)
          (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)⟩,
      hk0, rsp_back ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120)) hsp2,
      (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ q_12).trans (eval_ptr rfl 256)),
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ q_14).trans hv.t24),
      (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ q_bx).trans hv.t32),
      (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ q_15).trans hH.r14), hld⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eN7] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eN7] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eN7] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega

/-- **A product term, `n < 8`**: `partial` of its first column's words, to `P1`. -/
theorem hStepQpW {k : Nat} (hp : Placed code k) (hpart : SpecW (Labels.label partL) Partial.Pre Partial.Wt Partial.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LH k m t st) (hk1 : tag m t = 1)
    (hsmall : nN m < 8) : Eventually (wstep (Wt m)) (P1 k m t) st := by
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := hpre.terms hH.zr t hH.tl
  have hC := hT.colI (by omega)
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hT.tT
  have a2 := fbApart hpre hC.hT
  let R := [(FB m, 1024), (tA m t, 40), (hA m (tI m t), 16)]
  let E := Env.ofMachine st.data R (accV m t) (Host.addrOf (k + 161)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hT.tMap.of_kept hk, hT.tNw⟩, ⟨hC.hMap.of_kept hk, hC.hNw⟩, trivial⟩
    (by simp [E, R, a1, a2, hC.ht.symm])
  have hv : HV m t E := hv_of hpre hB hH.zr hT rfl rfl
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 2 o 8).eval E = word m.dmem (hA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl hC.hMap hC.hNw hC.hT ho
  have hm : Match E SHq st.data := by
    have h0 : Match E (init [1024, 40, 16] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.rbx.trans (eval_ptr rfl 192).symm, trivial⟩ trivial trivial trivial
    refine match_withAcc (((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_) fun r hr => hH.acc r hr
    · show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hv.c232, hH.r13, mul40, Env.base_eq (b := tA m t) (n := 40) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 1 8 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hv.c184, hv.t8, shl4, Env.base_eq (b := hA m (tI m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hcn : colsN m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  have hnn : nN m < 2 ^ 64 := by omega
  have eT0 := cT0 (E := E) hv.t0
  have eT1 := cT1 (E := E) hv.t0 hT.kind
  have eI := cUlt (E := E) hv.t8 hv.c152 (by unfold tI; exact (tw m t 8).isLt) hcn
  have eN7 := cN7 (E := E) hv.c176 hnn
  have hi := hC.lt
  have hk1' : (tw m t 0).toNat = 1 := hk1
  ok_split wQp_ok7 with q_sp q_di q_si q_dx q_cx q_8 q_12 q_14 q_15 q_bx q_kp q_224 q_sl q_ww q_rg
  have eJ := cUlt (E := E) hv.t16 hv.c152 (by unfold tJ; exact (tw m t 16).isLt) hcn
  have eN8 := cN8 (E := E) hv.c176 hnn
  refine walk_thenW hp wQp hwf (by walk_ret)
    (allWithin_box wQp wQp_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hH.pc hm
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eT1] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eI] at h
    simp at h
    omega
  · -- `partial` of the first column.
    intro st1 ⟨hm1, hc, hpc1⟩
    have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl q_ww (by decide) (by rw [wordsAvoid_cws]; decide)
      (keeps_reg hm1 q_kp (by simp))
    have h20 := hhd 0 (by decide)
    rw [BitVec.add_zero] at h20
    obtain ⟨hP, hQ⟩ := partPre hpre hC hsmall hB1.cf.kept hB1.fr ((hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256))
      ((hm1.regs .rsi _ q_si).trans h20) ((hm1.regs .rdx _ q_dx).trans (hhd 8 (by decide)))
      ((hm1.regs .rcx _ q_cx).trans hv.c144) ((hm1.regs .r8 _ q_8).trans hv.c176)
      ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120))
    have h224 : fwd m st1.data.dmem 224 = tw m t 24 := by
      unfold fwd
      rw [hm1.word hwf (r := 0) (o := 224) (sz := 1024) (by rw [q_rg]; rfl) rfl (by decide), q_224]
      exact hv.t24
    refine call_leafW hpc1 hpart hP (fun p h => h.elim
          (fun h => fbW hpre (o := 256) (n := 64) (by decide) ((hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256)) p h)
          (fun h => rspW hpre (r := 120) (z := 64) (n := 64) ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120))
            (by decide) (by decide) p h)) fun st2 hpc2 hsp2 hQ2 => .done _ ?_
    obtain ⟨hld, hfr, hsv⟩ := hQ st2.data hQ2
    have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 256) 64 p ∨ InRange (FB m + BitVec.ofNat 64 56) 64 p) →
        p.toNat < (FB m).toNat + 736 := fun p hp => hp.elim (fun h => by have := inF hpre (by decide) h; omega)
      (fun h => by have := inF hpre (by decide) h; omega)
    refine ⟨hpc2, ⟨hH.zr, hH.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 q_kp (by simp)).trans hH.r13),
      spill_keep hpre (spill_of hm1 hwf rfl (by rw [q_rg]; rfl) q_sl) hfr hX,
      base_call hpre hB1 hsv hfr (fun p hp => hp.elim (inF_fb hpre (by decide)) (inF_fb hpre (by decide)))
        fun q hq j hj hx => hx.elim (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)
          (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)⟩,
      hk1, hsmall, rsp_back ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120)) hsp2,
      (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ q_bx).trans (eval_ptr rfl 192)),
      (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ q_12).trans (hv.t16.trans (toN _).symm)),
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ q_14).trans hv.c176),
      (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ q_15).trans hv.t32), ?_, hld⟩
    unfold fwd at h224 ⊢
    have g := fbNw hpre
    unfold NoWrap at g
    have e1 := fb_add hpre (o := 224) (by decide)
    rw [hfr.word fun i hi hx => by
      rcases hx with h | h <;>
        (have := inF hpre (by decide) h; rw [toNat_add_ofNat _ _ (by omega), e1] at this; omega)]
    exact h224
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega

end

end

end X86.Pilot.LeavesHeadQ
