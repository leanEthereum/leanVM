module

public import X86.Pilot.StackOpenHead155Kit
public import X86.Pilot.StackOpenWalksJ

/-!
# `stack_open::open`'s head: a coefficient's product (`h195`)

Walk `StackOpenWalksJ.w195` (the accumulator and the coefficient's address saved at frames 8, 24, 16; the coefficient
read through R9, its own region) to `field::mul(c, base)`; then `w204` (the product at frames 40 and 80, EBP 0; the
no-squaring exit refuted by R13): `At209 w s j 0`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksJ X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **A coefficient's product.** -/
theorem h195 {C : Callees} {K k : Nat} (hp : Placed code k) (hft : FieldMul.tableAddr.toNat % 16 = 0)
    (hfm : Spec (Labels.label X86.Code.F.Field_mul.sym) FieldMul.Pre FieldMul.Post) : H195 C K k := by
  intro m hpre ch w s j st a
  have fx := a.fx
  have sg := a.sg
  have hs := sg.ls
  have hj := a.lj
  have hco := cOff_ge s
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨g0M, g0N, -⟩ := stackPartE hpre (b := G m) (n := 64) (by omega) (by omega)
  have eC := atG hpre (o := cOff s + 16 * j) (by omega)
  obtain ⟨g1M, g1N, -⟩ := stackPartE hpre (b := at' (B m) (cOff s + 16 * j)) (n := 16) (by rw [eC]; omega)
    (by rw [eC]; omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 64), (at' (B m) (cOff s + 16 * j), 16)] (fun _ => 0)
    (Host.addrOf (k + 204)).toBitVec
  have hwf : E.WF := by
    env_with [⟨g0M.of_kept hk, g0N⟩, ⟨g1M.of_kept hk, g1N⟩] [hG, h0, h8, eC, hco.1, hco.2, hj]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr9 : st.data.regs.get64 .r9 = at' (B m) (cOff s + 16 * j) := a.r9
  have hm : Match E S195 st.data := by
    match_with using [S195] [hrsp, hr9] [hG, hal, h0, h8, hGa, eC, hco.1, hco.2, hj]
  walk_keep hp w195 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w195_ok with kp cx dx si di sp ra m48 m40 m56 ww rg
  have hfa := soG' hm1 hwf ww rfl (by decide) rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 := cf_keepG hpre fx.bd.cf hfa (by decide) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact eval_ptr rfl 24
  -- the table and the coefficient
  have hro : RO K m FieldMul.tableAddr 16 := hpre.ro .ft trivial
  obtain ⟨-, rN, rS, -, -⟩ := hro
  have hSn := stack_nw' hpre
  have hfS1 : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hfa.mono (stk_ofG hpre (by decide))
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
  have hcoef : FieldMul.a st1.data = (csOf ch s).getD j 0 := by
    show pair (st1.data.regs.get64 .rsi) (st1.data.regs.get64 .rdi) = _
    rw [reg_of hm1 si, reg_of hm1 di, ← coef_at fx hs hj]
    show pair (E.load 1 8 8) (E.load 1 0 8) = _
    rw [load_eq (r := 1) rfl (g1M.of_kept hk) (by decide), load_eq (r := 1) rfl (g1M.of_kept hk) (by decide),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hbase : FieldMul.b st1.data = (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2 := by
    show pair (st1.data.regs.get64 .rcx) (st1.data.regs.get64 .rdx) = _
    rw [reg_of hm1 cx, reg_of hm1 dx]
    exact a.base
  have hprod : FieldMul.prod st1.data = mulE ((csOf ch s).getD j 0) (stSt (sqOf s) (csOf ch s) (baseOf ch w s)
    j).2 := by
    unfold FieldMul.prod mulE
    rw [hT1, hcoef, hbase]
  refine CallFrame.step hcf1 hpc1 hfm hP (X := fun _ => False)
    (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1], hq.2.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  have hd2 : st2.data.dmem = st1.data.dmem := hq.2.2.1
  -- walk `w204`
  obtain ⟨gM, gN, -⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk2 : Kept (mE m).dmem st2.data.dmem := by rw [hd2]; exact hk.trans hk1
  let E2 := Env.ofMachine st2.data [(G m, 5456)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM.of_kept hk2, gN⟩] [hG, h0, h8]
  have hrsp2 : st2.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := by
    show rspOf st2.data = _
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have e14 : st2.data.regs.get64 .r14 = st.data.regs.get64 .r14 :=
    (hcs2 .r14 rfl).trans (reg_all hm1 kp (q := .r14) (by simp))
  have ebx : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx :=
    (hcs2 .rbx rfl).trans (reg_all hm1 kp (q := .rbx) (by simp))
  have e13 : st2.data.regs.get64 .r13 = BitVec.ofNat 64 (sqOf s) :=
    (hcs2 .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans sg.r13)
  have hr14 : st2.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224 := e14.trans (fx.r14.trans (aG hpre 192))
  have hrbx : st2.data.regs.get64 .rbx = G m + BitVec.ofNat 64 720 := ebx.trans (fx.rbx.trans (aG hpre 688))
  have hm2 : Match E2 SF st2.data := by
    match_with using [SF] [hrsp2, hr14, hrbx] [hG, hal, h0, h8, hGa]
  walk_keep hp w204 hwf2 hpc2 hm2 as st3 hm3 hc3 hpc3
  all_goals cnd hc3
  · exfalso
    rw [show E2.regs .r13 = BitVec.ofNat 64 (sqOf s) from e13] at hc3
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    all_goals exact absurd hc3 (by decide)
  ok_split w204_ok with kp3 bx3 r143 sp3 bp3 m72 m112 ww3 rg3
  have hfa3 := soG hm3 hwf2 ww3 rfl rfl
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
  have hcf3 := cf_keepG hpre hcf2 hfa3 (by decide) hm3.df hk3
  have hfa2 : SameOutside st1.data.dmem st2.data.dmem (fun _ => False) := fun q _ => by rw [hd2]
  have hfT := (hfa.trans hfa2).trans hfa3
  have hYT : ∀ q : BitVec 64, ((∃ p ∈ [((0 : Nat), (24 : Nat), (64 : Nat))], (G m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + p.2.2) ∨ False) ∨ (∃ p ∈ [((0 : Nat), (72 : Nat), (80 : Nat)), (0, 112, 120)],
      (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) →
      (G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 64 ∨ (G m).toNat + 72 ≤ q.toNat ∧
        q.toNat < (G m).toNat + 80 ∨ (G m).toNat + 112 ≤ q.toNat ∧ q.toNat < (G m).toNat + 120 := by
    rintro q ((⟨p, hp, h1, h2⟩ | h) | ⟨p, hp, h1, h2⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact .inl ⟨h1, h2⟩
    · exact h.elim
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inr (.inr ⟨h1, h2⟩)
  have hfS : SameOutside st.data.dmem st3.data.dmem (InStk K m) := hfT.mono fun q h => by
    refine stk_ofG hpre (lim := [(0, 0, 5456)]) (by decide) q ⟨_, List.mem_singleton_self _, ?_⟩
    rcases hYT q h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by omega_only [h1], by omega_only [h2]⟩
  have hkT : Kept st.data.dmem st3.data.dmem := hk1.trans (by rw [← hd2]; exact hk3)
  have hsp3 : rspOf st3.data = B m := by
    show st3.data.regs.get64 .rsp = _
    rw [reg_of hm3 sp3]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have kw : ∀ o, (32 ≤ o ∧ o + 8 ≤ 40 ∨ 48 ≤ o ∧ o + 8 ≤ 80 ∨ 88 ≤ o ∧ o + 8 ≤ 5424) →
      word st3.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho =>
    word_keepY hfT (by rw [atG hpre (by omega_only [ho])]; omega_only [ho, hG, h8]) fun q hq => by
      rw [atG hpre (by omega_only [ho])]
      rcases hYT q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega_only [h1, h2, ho]
  have w3 : ∀ o, (o + 8 ≤ 40 ∨ 48 ≤ o ∧ o + 8 ≤ 80 ∨ 88 ≤ o ∧ o + 8 ≤ 5424) →
      word st3.data.dmem (at' (B m) o) = word st2.data.dmem (at' (B m) o) := fun o ho =>
    word_keepG hfa3 (atG hpre (by omega)) (by omega) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega)
  have wd1 : ∀ o, o + 8 ≤ 32 →
      word st1.data.dmem (at' (B m) o) = Sym.eval E (X86.Sym.loadSym w195.S0.mem 0 (32 + o) 8) :=
    fun o ho => by rw [aG hpre]; exact hm1.word hwf (r := 0) (sz := 64) (by rw [rg]; rfl) rfl (by omega)
  have wd3 : ∀ o, o + 8 ≤ 5424 →
      word st3.data.dmem (at' (B m) o) = Sym.eval E2 (X86.Sym.loadSym w204.S1.mem 0 (32 + o) 8) :=
    fun o ho => by rw [aG hpre]; exact hm3.word hwf2 (r := 0) (sz := 5456) (by rw [rg3]; rfl) rfl (by omega)
  refine .done _ ⟨hpc3, fx.move hpre hfS hkT hsp3 hcf3 (fun o ho => kw o (by unfold KeepO at ho; omega)) ?_ ?_,
    ⟨sg.lt, sg.ls, sg.desc.keepY hpre hfT fun q hq => by
      rcases hYT q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega_only [h1, h2],
      by rw [kw _ (by omega)]; exact sg.w48, by rw [kw _ (by omega)]; exact sg.w56,
      by rw [kw _ (by omega)]; exact sg.w72, ?_⟩, hj, by have := sqOf_le s; unfold sqOf; split <;> omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show st3.data.regs.get64 .rbx = st.data.regs.get64 .rbx
    rw [reg_of hm3 bx3, ← ebx, hrbx]
    exact eval_ptr rfl 720
  · show st3.data.regs.get64 .r14 = st.data.regs.get64 .r14
    rw [reg_of hm3 r143, ← e14, hr14]
    exact eval_ptr rfl 224
  · show st3.data.regs.get64 .r13 = _
    rw [reg_all hm3 kp3 (q := .r13) (by simp)]
    exact e13
  · show st3.data.regs.get64 .rbp = _
    rw [reg_of hm3 bp3]
    rfl
  · rw [w3 16 (by decide), hd2, wd1 16 (by decide), m48]
    exact hr9
  · rw [w3 8 (by decide), w3 24 (by decide), hd2, wd1 8 (by decide), wd1 24 (by decide), m40, m56]
    exact a.acc
  · rw [wd3 40 (by decide), wd3 80 (by decide), m72, m112, ← hprod]
    show pair (st2.data.regs.get64 .rdx) (st2.data.regs.get64 .rax) = _
    have e1 : st2.data.regs.get64 .rdx = _ := hq.2.1
    have e2 : st2.data.regs.get64 .rax = _ := hq.1
    rw [e1, e2]
    exact FieldPowers.pair_split _
  · show pair (st3.data.regs.get64 .r12) (st3.data.regs.get64 .r15) = _
    rw [reg_all hm3 kp3 (q := .r12) (by simp), reg_all hm3 kp3 (q := .r15) (by simp)]
    show pair (st2.data.regs.get64 .r12) (st2.data.regs.get64 .r15) = _
    rw [hcs2 .r12 rfl, hcs2 .r15 rfl, reg_all hm1 kp (q := .r12) (by simp), reg_all hm1 kp (q := .r15) (by simp)]
    exact a.base
  · rw [← a.out]
    refine esAt_congr fun o ho => ?_
    rw [atAdd]
    have := sg.lt
    exact kw _ (by omega)

end

end

end X86.Pilot.StackOpenHead
