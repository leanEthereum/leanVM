module

public import X86.Pilot.StackOpenBasis423
public import X86.Pilot.StackOpenBasis427Terms
public import X86.Pilot.Memcpy

/-!
# `stack_open::open`'s basis: the new pattern written (`h427`, 427 to 442)

Walk `w427` (pattern `L`'s header, region 1): `{1, P, 1}`, `memcpy(header + 24, &frame 1264, 1024)`; walk `w438`: the
count `L + 1` to frame 344, RDI `c + 1`, R12 the patterns' pointer. The terms by `pat_new` (the model `tAt_none`),
`Fix353` from the base (`Fix353.moveF`).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksN X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Pattern `L` written, the count `L + 1`.** -/
theorem h427 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : H427 C K k := by
  intro m hpre lam phi c st a
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := nt_le hpre
  have hc := a.f.lt
  have hL' : patL m c ≤ c := patsTo_len_le (claimsOf m) c
  have ho := a.f.own
  obtain ⟨sb, hb, np⟩ := a.np
  have hpf := hb.pf
  have hnp : lenAt st.data.dmem (at' (at' (B m) 304) 24) = patL m c := a.terms.np
  have hroom : patL m c < capAt st.data.dmem (at' (at' (B m) 304) 24) := a.room
  have hcP : capAt st.data.dmem (at' (at' (B m) 304) 24) ≠ 0 := by omega
  obtain ⟨-, -, pM, pN, -, -⟩ := ho.pats.vec.own hcP
  have pN' := pN
  unfold NoWrap at pN'
  have hpb : 1048 * patL m c + 1048 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) * 1048 := by
    have := Nat.mul_le_mul_left 1048 (show patL m c + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega); omega
  have eV : (patV st.data.dmem (at' (B m) 304) (patL m c)).toNat =
      (ptrAt st.data.dmem (at' (at' (B m) 304) 24)).toNat + 1048 * patL m c := toNat_add_ofNat _ _ (by omega)
  have inV : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 1048 q →
      InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 q := fun q hq => inR_shift (o := 1048 * patL m c) hq hpb
  have vE : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 1048 q → (mE m).dmem.get? q = none :=
    fun q hq => (ho.pats.blk (inV q hq)).2.1
  have vB : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 1048 q → ¬InRange base size q :=
    fun q hq => (ho.pats.blk (inV q hq)).2.2
  obtain ⟨hM24, hN24⟩ := part_ok pM pN (Kept.refl _) (b := patV st.data.dmem (at' (B m) 304) (patL m c)) (n := 24)
    (by omega) (by omega)
  have aG1 := apart_G hpre (a := patV st.data.dmem (at' (B m) 304) (patL m c)) (n := 24) (by decide) fun q h hs => by
    have h1 := stack_mE hpre hs; rw [vE q (inR_mono h (by decide))] at h1; exact absurd h1 (by decide)
  unfold Apart at aG1
  let E := Env.ofMachine st.data [(G m, 5456), (patV st.data.dmem (at' (B m) 304) (patL m c), 24)] (fun _ => 0)
    (Host.addrOf (k + 438)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩, ⟨hM24, hN24⟩] [hG, h0, h8, eV, aG1]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have e1 : E.base 1 = patV st.data.dmem (at' (B m) 304) (patL m c) := Env.base_eq rfl
  have L368 : E.load 0 368 8 = ptrAt st.data.dmem (at' (at' (B m) 304) 24) := by
    rw [load_eq (r := 0) rfl (gM.of_kept hk) (by decide), show G m + BitVec.ofNat 64 368 = at' (B m) 336 from
      (aG hpre 336).symm, patP]
  have er13 : E.regs .r13 = BitVec.ofNat 64 (1048 * patL m c) := a.r13
  have eDst : BinOp.apply .add .W64 (24#64) (BinOp.apply .add .W64 (E.load 0 368 8) (E.regs .r13)) =
      at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 24 := by
    rw [L368, er13]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold patV at'
    exact BitVec.add_comm _ _
  have hm : Match E S427 st.data := by
    match_with using [S427] [hrsp] [hG, hal, h0, h8, hGa, eV]
    · simp only [Sym.eval]
      rw [eDst, e1]
      rfl
  walk_keep hp w427 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w427_ok with kp0 bx0 dx0 si0 di0 sp0 ra0 m10 m18 m116 ww0 rg0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have stkV : ∀ q, InStk K m q → ¬InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 1048 q := fun q hs h => by
    have := inStk_mE hpre hs; rw [vE q h] at this; exact absurd this (by decide)
  have hY1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32) ∨
        InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 24 q :=
    (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inl ⟨by omega, by omega⟩
      · simp only [E, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ((inRange_iff (by omega)).mpr ⟨by simpa using h1, by simpa using h2⟩)
  have svN : ∀ p ∈ svWs m, ∀ i < 8, (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat =
      (rspOf m).toNat - 5416 + p.1 + i ∧ 5368 ≤ p.1 ∧ InStk K m (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) :=
    fun p hp i hi => by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      have h1 : 5368 ≤ p.1 ∧ p.1 + 8 ≤ 5424 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have e := frame_nat' hpre (o := p.1) (by omega)
      refine ⟨?_, h1.1, stkR hpre (o := p.1) (n := 8) h1.2 (inR hi)⟩
      show (at' (B m) p.1 + BitVec.ofNat 64 i).toNat = _
      rw [toNat_add_ofNat _ _ (by omega), e]
  have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := fx.bd.cf.keep hY1 (fun p hp i hi hy => by
    obtain ⟨e2, o1, hs⟩ := svN p hp i hi
    rcases hy with hy | hy
    · omega
    · exact stkV _ hs (inR_mono hy (by decide))) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _; rw [reg_of hm1 sp0]; exact eval_ptr rfl 24
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
  -- `memcpy(header + 24, &frame 1264, 1024)`
  have hdst : Memcpy.dst st1.data = at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 24 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di0]
    simp only [Sym.eval]
    exact eDst
  have hsrc : Memcpy.src st1.data = at' (B m) 1264 := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si0]
    exact (eval_ptr rfl 1296).trans (aG hpre 1264).symm
  have hln : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = _; rw [reg_of hm1 dx0]; rfl
  have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 5464 := by
    unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
  have hkm1 := hk.trans hk1
  have e1264 := frame_nat' hpre (o := 1264) (by decide)
  obtain ⟨dM, dN⟩ := part_ok pM pN hk1 (b := at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 24) (n := 1024)
    (by rw [toNat_add_ofNat _ _ (by omega), eV]; omega) (by rw [toNat_add_ofNat _ _ (by omega), eV]; omega)
  obtain ⟨sM, sN, -⟩ := stackPartE hpre (b := at' (B m) 1264) (n := 1024) (by rw [e1264]; omega)
    (by rw [e1264]; omega)
  obtain ⟨zM, zN, -⟩ := stackPartE hpre (b := Memcpy.zone st1.data) (n := 48) (by rw [hz]; omega)
    (by rw [hz]; omega)
  have inD : ∀ q, InRange (at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 24) 1024 q →
      InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 1048 q := fun q hq => inR_shift (o := 24) hq (by decide)
  have zS : ∀ q, InRange (Memcpy.zone st1.data) 48 q → InStk K m q := fun q hq => by
    rw [inRange_iff zN, hz] at hq; exact ⟨by omega, by omega⟩
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, zM.of_kept hkm1, zN, ?_, ?_, by omega,
      hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩
    all_goals try rw [hdst]
    all_goals try rw [hsrc]
    all_goals try rw [hln]
    · exact dM
    · exact dN
    · exact sM.of_kept hkm1
    · exact sN
    · exact apart_nb (by decide) (by decide) fun q h1 h2 => stkV q (stkR hpre (by decide) h2) (inD q h1)
    · exact apart_nb (by decide) (by decide) fun q h1 h2 => stkV q (zS q h2) (inD q h1)
    · unfold Apart; rw [e1264, hz]; omega
  refine CallFrame.step hcf1 hpc1 hmc hP
    (X := fun q => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · intro p hp i hi hy
    obtain ⟨e2, o1, hs⟩ := svN p hp i hi
    rw [hdst, hln] at hy
    rcases hy with hy | hy
    · exact stkV _ hs (inD _ hy)
    · rw [inRange_iff (zN.mono (by decide)), hz] at hy; omega
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.1
  have hf2 := hq.2.2.1
  rw [hdst, hln] at hf2
  have hsp2' : st2.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := by
    show rspOf st2.data = _; rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have hkm2 := hkm1.trans hk2
  -- 438 to 442
  let E2 := Env.ofMachine st2.data [(G m, 5456)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM.of_kept hkm2, gN⟩] [hG, h0, h8]
  have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2'] [hG, hal, h0, h8, hGa]
  walk_keep hp w438 hwf2 hpc2 hm2 as st3 hm3 hc3 hpc3
  ok_split w438_ok with kp3 di3 r123 r143 sp3 m376 ww3 rg3
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
  have hf3 := soG hm3 hwf2 ww3 (g := G m) (sz := 5456) rfl rfl
  have hcf3 := cf_keepG hpre hcf2 hf3 (by decide) hm3.df hk3
  have hsp3 : rspOf st3.data = B m := by
    show st3.data.regs.get64 .rsp = _
    rw [reg_of hm3 sp3]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have hk13 : Kept st.data.dmem st3.data.dmem := hk1.trans (hk2.trans hk3)
  -- the step's writes
  have hY : SameOutside st.data.dmem st3.data.dmem fun q =>
      InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 1048 q ∨ InStk K m q :=
    ((hY1.trans hf2).trans hf3).mono fun q hx => by
      rcases hx with ((hx | hx) | hx | hx) | hx
      · exact .inr (stk_ofG hpre (lim := [(0, 24, 32)]) (by decide) q ⟨_, List.mem_singleton_self _, hx⟩)
      · exact .inl (inR_mono hx (by decide))
      · exact .inl (inD q hx)
      · exact .inr (zS q (inR_mono hx (by decide)))
      · exact .inr (stk_ofG hpre (lim := [(0, 376, 384)]) (by decide) q hx)
  have kR : ∀ o n, o + n ≤ 5424 → (o + n ≤ 344 ∨ 352 ≤ o) → ∀ q, InRange (at' (B m) o) n q →
      st3.data.dmem.get? q = st.data.dmem.get? q := fun o n h1 h2 q hq => by
    have hn0 : 0 < n := by unfold InRange at hq; omega
    have e := frame_nat' hpre (o := o) (by omega)
    have hs := stkR hpre h1 hq
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact ((hY1.trans hf2).trans hf3) q fun hx => by
      rcases hx with ((hx | hx) | hx | hx) | ⟨p, hp', h3, h4⟩
      · omega
      · exact stkV q hs (inR_mono hx (by decide))
      · exact stkV q hs (inD q hx)
      · rw [inRange_iff (zN.mono (by decide)), hz] at hx; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        dsimp only at h3 h4
        omega
  have kF : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 344 ∨ 352 ≤ o) →
      word st3.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h1 h2 => word_congr fun i hi => kR o 8 h1 h2 _ (inR hi)
  have hl : ∀ q, live st3.data.dmem q = live st.data.dmem q := GrowKit.live_of_same hY fun i hi hy => by
    rcases hy with hy | hy
    · exact vB _ hy (inRange_add base_nw hi)
    · exact inStk_base hpre hy (inRange_add base_nw hi)
  -- the header and `pi`
  have kV : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) (patL m c)) 24 q →
      st3.data.dmem.get? q = st1.data.dmem.get? q := fun q hq => (hf2.trans hf3) q fun hx => by
    have hq' := (inRange_iff (by omega)).mp hq
    rcases hx with (hx | hx) | hx
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega), eV]; omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · exact stkV q (zS q (inR_mono hx (by decide))) (inR_mono hq (by decide))
    · exact stkV q (stk_ofG hpre (lim := [(0, 376, 384)]) (by decide) q hx) (inR_mono hq (by decide))
  have hw1 : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (at' (patV st.data.dmem (at' (B m) 304) (patL m c)) o) =
      (loadSym w427.S0.mem 1 o 8).eval E := fun o ho' =>
    (word_in (a := patV st.data.dmem (at' (B m) 304) (patL m c)) (o := o) ho' kV).trans
      (hm1.word hwf (r := 1) (sz := 24) (by rw [rg0]; rfl) rfl (o := o) ho')
  have h0' : word st3.data.dmem (patV st.data.dmem (at' (B m) 304) (patL m c)) = 1#64 := by
    have := hw1 0 (by decide)
    rw [show at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 0 = patV st.data.dmem (at' (B m) 304) (patL m c)
      from BitVec.add_zero _, m10] at this
    exact this
  have h8' : word st3.data.dmem (at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 8) = reg st.data .r15 := by
    rw [hw1 8 (by decide), m18]; rfl
  have h16' : word st3.data.dmem (at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 16) = 1#64 := by
    rw [hw1 16 (by decide), m116]; rfl
  have hbm := hq.1
  rw [hdst, hsrc, hln] at hbm
  have hpi : esAt st3.data.dmem (at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 24) 64 = piOf m c := by
    rw [← a.pi]
    refine esAt_move fun o ho' => ?_
    rw [show word st3.data.dmem (at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 24 + BitVec.ofNat 64 o) =
        word st2.data.dmem (at' (patV st.data.dmem (at' (B m) 304) (patL m c)) 24 + BitVec.ofNat 64 o) from
      word_congr fun i hi => hf3 _ fun hx => stkV _ (stk_ofG hpre (lim := [(0, 376, 384)]) (by decide) _ hx)
        (inD _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inR (by omega)))]
    rw [word_of_bytesOf hbm (sM.of_kept hkm1) (dM.of_kept hk2) (by omega)]
    exact word_congr fun i hi => hY1 _ fun hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have hs := stkR hpre (o := 1264) (n := 1024) (by decide) (inR (o := o + i) (by omega))
      rcases hx with hx | hx
      · rw [toNat_add_ofNat _ _ (by omega), e1264] at hx; omega
      · exact stkV _ hs (inR_mono hx (by decide))
  -- the count
  have er14 : E2.regs .r14 = BitVec.ofNat 64 (patL m c) :=
    (hcs2 .r14 rfl).trans ((reg_all hm1 kp0 (q := .r14) (by simp)).trans a.r14)
  have hlen : lenAt st3.data.dmem (at' (at' (B m) 304) 24) = patL m c + 1 := by
    show (word st3.data.dmem (at' (at' (B m) 304) 24 + BitVec.ofNat 64 16)).toNat = _
    rw [show at' (at' (B m) 304) 24 + BitVec.ofNat 64 16 = G m + BitVec.ofNat 64 376 by
      rw [atAdd, at2]; exact aG hpre _]
    rw [hm3.word hwf2 (r := 0) (sz := 5456) (by rw [rg3]; rfl) rfl (o := 376) (by decide), m376]
    simp only [Sym.eval]
    rw [er14, addN, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨hT, hO, hPF⟩ := pat_new (S := InStk K m) (L := patL m c) a.terms ho hpf (hb.clOld hpre) rfl hnp
    (by omega) np (by omega) a.cw (fun q h => inStk_mE hpre h) hY (kR 304 40 (by decide) (by decide))
    (fun q hq => kR 352 32 (by decide) (by decide) q (by rw [at2] at hq; exact hq)) hlen hk13 hl h0' h8' h16' hpi
  -- `Fix353` from the base
  have hkb : ∀ o ∈ kbO, o + 8 ≤ 344 ∨ 352 ≤ o := by decide
  have kw : ∀ o, KeepB o → word st3.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho' => by
    have h1 := keepB_le ho'
    refine kF o (by omega) ?_
    rcases ho' with ho' | ho'
    · exact hkb o ho'
    · omega
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact kR 1128 24 (by decide) (by decide) q hq
    · exact kR 304 24 (by decide) (by decide) q hq
    · exact kR 352 24 (by decide) (by decide) q hq
  have f3 := Fix353.moveF hpre a.f hb (hY.mono fun q h => h.elim (fun h => .inr (hpf.pats q (inV q h)))
      fun h => .inl (.inl h)) (fun q _ h => hk13 q h) (fun q _ => hl q) hsp3 hcf3
    (Reg0Alloc.regInv_same fx.bd.ri hl hk13) kw (kF 8 (by decide) (by decide)) (kF 136 (by decide) (by decide))
    (kF 624 (by decide) (by decide)) kb hO hPF
  refine .done _ ⟨hpc3, f3, by rw [tAt_none a.ne]; exact hT, ?_, ?_, ?_⟩
  · show st3.data.regs.get64 .rdi = _
    rw [reg_of hm3 di3]
    exact (hcs2 .r12 rfl).trans ((reg_all hm1 kp0 (q := .r12) (by simp)).trans a.r12)
  · refine (reg_all hm3 kp3 (q := .rbp) (by simp)).trans ((hcs2 .rbp rfl).trans
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans (a.rbp.trans ?_)))
    unfold slotP; rw [kF 296 (by decide) (by decide)]
  · show st3.data.regs.get64 .r12 = _
    rw [reg_of hm3 r123]
    refine (hcs2 .rbx rfl).trans ?_
    show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx0]
    show E.load 0 368 8 = _
    rw [L368, patP, kF 336 (by decide) (by decide)]

end

end

end X86.Pilot.StackOpenBasis
