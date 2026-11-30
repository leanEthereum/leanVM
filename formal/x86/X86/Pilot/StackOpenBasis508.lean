module

public import X86.Pilot.StackOpenBasis519

/-!
# `stack_open::open`'s basis: a lane of claim `c`'s row (`h508`)

Walk `StackOpenWalksO.w508` from cut 508 (region 1 `gamma`'s lane `l` at RBP, region 2 `a[c + l n_terms]` at
`R13 - 8`): the bound check (`c + l n_terms < 64 n_terms`) refuted, `field::mul(lambda_c, gamma[l])` by its contract
(memory unchanged); walk `w519` stores the product at `R13 - 8` (`post519`), RBP `+ 16`, R13 `+ 16 n_terms`; the next
lane (cut 508) or, after lane 63, cut 525.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksO X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A lane**: `a[c + l n_terms] = lambda_c gamma[l]`. -/
theorem h508 {C : Callees} {K k : Nat} (hp : Placed code k) (hft : FieldMul.tableAddr.toNat % 16 = 0)
    (hfm : Spec (Labels.label X86.Code.F.Field_mul.sym) FieldMul.Pre FieldMul.Post) : H508 C K k := by
  intro m hpre lam phi c l st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  have hnt := nt_le hpre
  have hntB : ntOf m ≤ 65536 := by unfold ntOf; omega
  have hlt := a.lt
  have hll := a.ll
  obtain ⟨aIn, aM, aN, aNone, aAp, hidx, aNW⟩ := aE_blk a.tb hlt hll
  obtain ⟨gIn, gMl, gNl, gNone, gAp, gNW⟩ := gL_blk a.gO a.gLen hll
  have aN' := aN
  have gNl' := gNl
  unfold NoWrap at aN' gNl'
  have aGg := apart_G hpre (a := at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * l)) (n := 16) (by decide)
    fun q h hs => by have := stk_mE hpre hs; rw [gNone q h] at this; exact absurd this (by decide)
  have aGa := apart_G hpre (a := aE m st.data.dmem c l) (n := 16) (by decide)
    fun q h hs => by have := stk_mE hpre hs; rw [aNone q h] at this; exact absurd this (by decide)
  have aga : Apart (at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * l)) 16 (aE m st.data.dmem c l) 16 :=
    apart_nb (by decide) (by decide) fun q h1 h2 => a.gA q (gIn q h1) (aIn q h2)
  unfold Apart at aGg aGa aga
  let E := Env.ofMachine st.data [(G m, 5456), (at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * l), 16),
    (aE m st.data.dmem c l, 16)] (fun _ => 0) (Host.addrOf (k + 519)).toBitVec
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨gMl, gNl⟩, ⟨aM, aN⟩] [hG, h0, h8, gNl', aN', aGg, aGa, aga]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrbp : st.data.regs.get64 .rbp = at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * l) := a.rbp
  have hr13 : st.data.regs.get64 .r13 = aE m st.data.dmem c l + BitVec.ofNat 64 8 := by
    show reg st.data .r13 = _
    rw [a.r13]; simp only [aE, at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm : Match E S508 st.data := by
    match_with using [S508] [hrsp, hrbp, hr13] [hG, hal, h0, h8, hGa, gNl', aN']
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have L112 : E.load 0 112 8 = BitVec.ofNat 64 (ntOf m) := by
    rw [ld 112 (by decide), show G m + BitVec.ofNat 64 112 = at' (B m) 80 from (aG hpre 80).symm]; exact a.tb.w80
  have L56 : E.load 0 56 8 = BitVec.ofNat 64 (lenAt st.data.dmem (at' (B m) 560)) := by
    rw [ld 56 (by decide), show G m + BitVec.ofNat 64 56 = at' (B m) 24 from (aG hpre 24).symm]; exact a.rw.w24
  have e12 : BinOp.apply .add .W64 (E.load 0 112 8) (E.regs .r12) = BitVec.ofNat 64 (c + l * ntOf m) := by
    rw [L112, show E.regs .r12 = _ from a.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
    omega
  walk_keep hp w508 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    have hlenA : lenAt st.data.dmem (at' (B m) 560) = ntOf m * 2 ^ 6 := by
      have := congrArg List.length a.tb.aV
      simp only [vecE, esAt, aRows, List.length_map, List.length_range] at this
      exact this
    rw [e12, L56, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc1
    omega
  ok_split w508_ok with kp cx dx si di r12 r14 sp ra ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := soG' hm1 hwf ww rfl (by decide) rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hfS1 : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hf1.mono (stk_ofG hpre (by decide))
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact eval_ptr rfl 24
  -- `field::mul`'s precondition and operands
  have hro : RO K m FieldMul.tableAddr 16 := hpre.ro .ft trivial
  obtain ⟨-, rN, rS, -, -⟩ := hro
  have hSn := stack_nw' hpre
  have ftT := ft_at hpre fx.bd
  have hT1 : word128 st1.data.dmem FieldMul.tableAddr = gS := by
    rw [hfS1.word128 fun i hi h => notIn_of_apart rS rN hSn (inRange_add rN hi) (inStk_stack hpre h)]
    exact ftT.2
  have aGT := apart_G hpre (n := 16) (by decide) fun q h => notIn_of_apart rS rN hSn h
  unfold Apart at aGT
  have rN' := rN
  unfold NoWrap at rN'
  have hz1 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨zM, zN, -⟩ := stackPartE hpre (b := G m + BitVec.ofNat 64 24) (n := 8) (by rw [hz1]; omega)
    (by rw [hz1]; omega)
  have hP : FieldMul.Pre st1.data := by
    refine ⟨ftT.1.of_kept hk1, rN, hft, ?_, ?_, ?_⟩
    · rw [hsp1]; exact zM.of_kept (hk.trans hk1)
    · rw [hsp1]; exact zN
    · rw [hsp1]; unfold Apart; rw [hz1]; omega
  have hlen : lenAt st.data.dmem (at' (B m) 1128) = nPts m + (clN m + 1) := by
    have := congrArg List.length fx.lams
    simp only [vecE, esAt, lamsOf, powersE, List.length_map, List.length_range, claimsOf_len, ringOf_len] at this
    exact this
  have ha : FieldMul.a st1.data = lamC m lam c := by
    show pair (st1.data.regs.get64 .rsi) (st1.data.regs.get64 .rdi) = _
    rw [reg_of hm1 si, reg_of hm1 di]
    show pair (E.regs .r15) (E.load 0 40 8) = _
    rw [show E.regs .r15 = _ from a.r15, ld 40 (by decide),
      show G m + BitVec.ofNat 64 40 = at' (B m) 8 from (aG hpre 8).symm, a.rw.w8]
    unfold lamC
    rw [← fx.lams, vecE_getD (by omega)]
    rfl
  have hb : FieldMul.b st1.data = (gamC m c).getD l 0 := by
    show pair (st1.data.regs.get64 .rcx) (st1.data.regs.get64 .rdx) = _
    rw [reg_of hm1 cx, reg_of hm1 dx]
    show pair (E.load 1 8 8) (E.load 1 0 8) = _
    rw [load_eq (r := 1) rfl gMl (by decide), load_eq (r := 1) rfl gMl (by decide), ← a.gam,
      vecE_getD (by rw [a.gLen]; exact hll)]
    unfold eAt
    simp only [at']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_zero]
  have hprod : FieldMul.prod st1.data = aClaim (logN m) (lvOf m) (claimsOf m) (lamsOf m lam) (nPts m) c l := by
    unfold FieldMul.prod
    rw [hT1, ha, hb]
    rfl
  refine CallFrame.step hcf1 hpc1 hfm hP (X := fun _ => False)
    (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1], hq.2.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  have hd2 : st2.data.dmem = st1.data.dmem := hq.2.2.1
  have rax2 : st2.data.regs.get64 .rax = (FieldMul.prod st1.data).extractLsb' 0 64 := hq.1
  have rdx2 : st2.data.regs.get64 .rdx = (FieldMul.prod st1.data).extractLsb' 64 64 := hq.2.1
  -- walk `w519`
  have hk2m : Kept (mE m).dmem st2.data.dmem := by rw [hd2]; exact hk.trans hk1
  have aM2 : Mapped st2.data.dmem (aE m st.data.dmem c l) 16 := by rw [hd2]; exact aM.of_kept hk1
  let E2 := Env.ofMachine st2.data [(G m, 5456), (aE m st.data.dmem c l, 16)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM.of_kept hk2m, gN⟩, ⟨aM2, aN⟩] [hG, h0, h8, aN', aGa]
  have hrsp2 : st2.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := by
    show rspOf st2.data = _
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hr13' : st2.data.regs.get64 .r13 = aE m st.data.dmem c l + BitVec.ofNat 64 8 :=
    (hcs2 .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hr13)
  have hm2 : Match E2 S519 st2.data := by
    match_with using [S519] [hrsp2, hr13'] [hG, hal, h0, h8, hGa, aN']
  walk_keep hp w519 hwf2 hpc2 hm2 as st3 hm3 hc3 hpc3
  all_goals cnd hc3
  all_goals ok_split w519_ok with kp3 bp3 r133 sp3 m0 m8 ww3 rg3
  all_goals
    have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
    have hA : SameOutside st2.data.dmem st3.data.dmem (InRange (aE m st.data.dmem c l) 16) :=
      (hm3.sameOutside_within hwf2 ww3).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        simp only [E2, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact (inRange_iff aN).mpr ⟨by simpa using h1, by simpa using h2⟩
    have hS : SameOutside st.data.dmem st2.data.dmem (InStk K m) := by rw [hd2]; exact hfS1
    have hk1' : Kept st.data.dmem st2.data.dmem := by rw [hd2]; exact hk1
    have hfr : ∀ q, InRange (B m) 5424 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
      rw [hd2]
      refine hf1 q fun ⟨p, hp, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      rw [bG hpre, inRange_add_iff (by omega)] at hq
      dsimp only at h1 h2
      omega
    have hsp3 : rspOf st3.data = B m := by
      show st3.data.regs.get64 .rsp = _
      rw [reg_of hm3 sp3, bG hpre]; exact eval_ptr rfl 32
    have hcf3 : CallFrame (mE m) (B m) (svWs m) st3.data := hcf2.keep hA (fun p hp i hi hx => by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      have h1 : p.1 + 8 ≤ 5424 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have := inStk_mE hpre (stkR hpre (o := p.1) (n := 8) h1 (inR hi))
      rw [aNone _ hx] at this
      exact absurd this (by decide)) hm3.df hk3
    have hlo : word st3.data.dmem (aE m st.data.dmem c l) = (FieldMul.prod st1.data).extractLsb' 0 64 := by
      have := hm3.word hwf2 (r := 1) (sz := 16) (by rw [rg3]; rfl) rfl (o := 0) (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, m0] at this
      exact this.trans rax2
    have hhi : word st3.data.dmem (aE m st.data.dmem c l + BitVec.ofNat 64 8) =
        (FieldMul.prod st1.data).extractLsb' 64 64 := by
      have := hm3.word hwf2 (r := 1) (sz := 16) (by rw [rg3]; rfl) rfl (o := 8) (by decide)
      rw [m8] at this
      exact this.trans rdx2
    obtain ⟨M, gp, ap, r15w⟩ := post519 hpre a hS hk1' hfr hA hk3 hsp3 hcf3 hlo hhi
      ((FieldPowers.pair_split _).trans hprod)
    have erbp : E2.regs .rbp = at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * l) :=
      (hcs2 .rbp rfl).trans ((reg_all hm1 kp (q := .rbp) (by simp)).trans hrbp)
    have erbx : E2.regs .rbx = at' (ptrAt st.data.dmem (at' (B m) 688)) 1024 :=
      (hcs2 .rbx rfl).trans ((reg_all hm1 kp (q := .rbx) (by simp)).trans a.rbx)
    have eA : BinOp.apply .add .W64 (16#64) (E2.regs .rbp) =
        at' (ptrAt st.data.dmem (at' (B m) 688)) (16 * (l + 1)) := by
      rw [erbp]
      simp only [BinOp.apply, low_W64, ext_W64, at']
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * l + 16 = 16 * (l + 1) by omega]
  · -- the next lane
    have hl1 : l + 1 < 64 := by
      rcases Nat.lt_or_ge (l + 1) 64 with h | h
      · exact h
      · exfalso
        rw [eA, erbx, show 16 * (l + 1) = 1024 by omega] at hc3
        exact hc3 rfl
    refine .done _ (.inl ⟨hpc3, M.fx, M.tb, hlt, hl1, M.rw, ?_, M.gLen, M.gam, M.gO, M.w72, M.w40, ?_, ?_, ?_, ?_,
      M.base, M.gA⟩)
    · refine ((reg_all hm3 kp3 (q := .r15) (by simp)).trans ((hcs2 .r15 rfl).trans
        ((reg_all hm1 kp (q := .r15) (by simp)).trans a.r15))).trans r15w.symm
    · show st3.data.regs.get64 .rbp = _
      rw [reg_of hm3 bp3, gp]
      exact eA
    · exact (reg_all hm3 kp3 (q := .rbx) (by simp)).trans (erbx.trans (by rw [gp]))
    · refine (reg_all hm3 kp3 (q := .r12) (by simp)).trans ((hcs2 .r12 rfl).trans ?_)
      rw [reg_of hm1 r12]
      show BinOp.apply .add .W64 (E.load 0 112 8) (E.regs .r12) = _
      rw [L112, show E.regs .r12 = _ from a.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mul, Nat.one_mul, show Width.W64.bits = 64 from rfl]
      omega
    · show st3.data.regs.get64 .r13 = _
      rw [reg_of hm3 r133, ap]
      show E2.regs .r14 = _
      refine (hcs2 .r14 rfl).trans ?_
      rw [reg_of hm1 r14]
      show BinOp.apply .add .W64 (E.load 0 48 8) (E.regs .r13) = _
      rw [ld 48 (by decide), show G m + BitVec.ofNat 64 48 = at' (B m) 16 from (aG hpre 16).symm, a.rw.w16,
        show E.regs .r13 = _ from hr13]
      simp only [BinOp.apply, low_W64, ext_W64, aE, at']
      rw [BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      rw [Nat.add_mul, Nat.one_mul]
      omega
  · -- lane 63 done
    have hl1 : l + 1 = 64 := by
      rw [eA, erbx] at hc3
      have gw := gNW
      have hPl := (ptrAt st.data.dmem (at' (B m) 688)).isLt
      unfold NoWrap at gw
      generalize ptrAt st.data.dmem (at' (B m) 688) = P at hc3 gw hPl
      simp only [at', BitVec.toNat_add, BitVec.toNat_ofNat] at hc3
      omega
    have tb := M.tb
    rw [hl1] at tb
    exact .done _ (.inr ⟨hpc3, M.fx, tb, hlt, M.rw, M.gO, M.w72, M.w40, M.base, M.gA⟩)

end

end

end X86.Pilot.StackOpenBasis
