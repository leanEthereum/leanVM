module

public import X86.Pilot.StackOpenHead209Defs
public import X86.Pilot.StackOpenWalksJ

/-!
# `stack_open::open`'s head: the squarings' loop test, a coefficient's end, a stage's end (`h238`, `h242`, `h256`)

Walks `StackOpenWalksJ.w238` (the square into R12:R15; EBP against R13), `w242` (the accumulator plus the product
into RDI:R8, R9 the next coefficient, against the stage's end at frame 56), `w256` (the stage's value the next base,
the flag at frame 72): none writes memory.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksJ X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The squarings' loop test.** -/
theorem h238 {C : Callees} {K k : Nat} (hp : Placed code k) : H238 C K k := by
  intro m hpre ch w s j i st a
  have fx := a.fx
  have sg := a.sg
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224 := fx.r14.trans (aG hpre 192)
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 720 := fx.rbx.trans (aG hpre 688)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp, hr14, hrbx] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5424 → E.load 0 (32 + o) 8 = word st.data.dmem (at' (B m) o) := fun o ho => by
    rw [aG hpre]; exact load_eq rfl (gM.of_kept hk) (by omega)
  walk_keep hp w238 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals
    ok_split w238_ok with kp bx r14 sp r12 r15 mm rg
    have hww : writesWithin w238.S0 [] = true := by simp only [writesWithin, mm, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp]
      exact (eval_ptr rfl 32).trans hrsp.symm
    have fx1 : Fix155 C K m ch st1 := fx.of_mem hd hsp hm1.df
      ((reg_of hm1 bx).trans ((eval_ptr rfl 720).trans hrbx.symm))
      ((reg_of hm1 r14).trans ((eval_ptr rfl 224).trans hr14.symm))
    have sg1 : St155 m w s st1 := sg.of_mem hd (reg_all hm1 kp (q := .r13) (by simp))
    have hb1 : pair (reg st1.data .r12) (reg st1.data .r15) =
        Nat.repeat sqE (i + 1) (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2 := by
      show pair (st1.data.regs.get64 .r12) (st1.data.regs.get64 .r15) = _
      rw [reg_of hm1 r12, reg_of hm1 r15]
      show pair (E.load 0 (32 + 200) 8) (E.load 0 (32 + 192) 8) = _
      rw [ld 200 (by decide), ld 192 (by decide)]
      exact a.sq
    have hli := a.li
    have hq8 := sqOf_le s
    rw [show E.regs .rbp = BitVec.ofNat 64 (i + 1) from a.rbp, show E.regs .r13 = BitVec.ofNat 64 (sqOf s) from sg.r13,
      cmp32 (by omega) (by omega)] at hc1
  · -- the next squaring
    have hne : i + 1 ≠ sqOf s := of_decide_eq_false hc1
    refine .done _ (.inl ⟨hpc1, fx1, sg1, a.lj, by omega, ?_, by rw [hd]; exact a.w16, by rw [hd]; exact a.acc,
      by rw [hd]; exact a.prod, hb1, by rw [hd]; exact a.out⟩)
    exact (reg_all hm1 kp (q := .rbp) (by simp)).trans a.rbp
  · -- the coefficient done
    have he : i + 1 = sqOf s := of_decide_eq_true hc1
    refine .done _ (.inr ⟨hpc1, fx1, sg1, a.lj, by rw [hd]; exact a.w16, by rw [hd]; exact a.acc,
      by rw [hd]; exact a.prod, ?_, by rw [hd]; exact a.out⟩)
    rw [stSt_succ _ _ _ (by rw [csOf_len fx.len]; exact a.lj), hb1, he]
    rfl

/-- **A coefficient's end.** -/
theorem h242 {C : Callees} {K k : Nat} (hp : Placed code k) : H242 C K k := by
  intro m hpre ch w s j st a
  have fx := a.fx
  have sg := a.sg
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224 := fx.r14.trans (aG hpre 192)
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 720 := fx.rbx.trans (aG hpre 688)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp, hr14, hrbx] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5424 → E.load 0 (32 + o) 8 = word st.data.dmem (at' (B m) o) := fun o ho => by
    rw [aG hpre]; exact load_eq rfl (gM.of_kept hk) (by omega)
  walk_keep hp w242 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals
    ok_split w242_ok with kp bx r14 sp cx di r8 r9 mm rg
    have hww : writesWithin w242.S0 [] = true := by simp only [writesWithin, mm, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp]
      exact (eval_ptr rfl 32).trans hrsp.symm
    have fx1 : Fix155 C K m ch st1 := fx.of_mem hd hsp hm1.df
      ((reg_of hm1 bx).trans ((eval_ptr rfl 720).trans hrbx.symm))
      ((reg_of hm1 r14).trans ((eval_ptr rfl 224).trans hr14.symm))
    have sg1 : St155 m w s st1 := sg.of_mem hd (reg_all hm1 kp (q := .r13) (by simp))
    have hj := a.lj
    have hs := sg.ls
    have hco := cOff_ge s
    have hl8 : j < (csOf ch s).length := by rw [csOf_len fx.len]; exact hj
    have hacc : pair (reg st1.data .rdi) (reg st1.data .r8) = (stSt (sqOf s) (csOf ch s) (baseOf ch w s) (j +
      1)).1 := by
      show pair (st1.data.regs.get64 .rdi) (st1.data.regs.get64 .r8) = _
      rw [reg_of hm1 di, reg_of hm1 r8]
      show pair (E.load 0 (32 + 8) 8 ^^^ E.load 0 (32 + 40) 8) (E.load 0 (32 + 24) 8 ^^^ E.load 0 (32 + 80) 8) = _
      rw [ld 8 (by decide), ld 40 (by decide), ld 24 (by decide), ld 80 (by decide), pairX, a.acc, a.prod,
        stSt_succ _ _ _ hl8]
      rfl
    have e9 := atG hpre (o := cOff s + 16 * j) (by omega)
    have h9 : (BinOp.apply .add .W64 16#64 (E.load 0 48 8)).toNat = (at' (B m) (cOff s + 16 * (j + 1))).toNat := by
      rw [show E.load 0 48 8 = _ from ld 16 (by decide), a.w16, add16 _ (by omega), e9,
        atG hpre (by omega)]
      omega
    rw [h9, show E.load 0 88 8 = _ from ld 56 (by decide), sg.w56, atG hpre (by omega),
      atG hpre (by omega)] at hc1
  · -- the stage done
    have hj7 : j + 1 = 8 := by omega
    refine .done _ (.inr ⟨hpc1, fx1, sg1, ?_, by rw [hd]; exact a.out⟩)
    rw [hacc, stage_stSt, csOf_len fx.len, ← hj7]
  · -- the next coefficient
    have hj7 : j + 1 < 8 := by omega
    refine .done _ (.inl ⟨hpc1, fx1, sg1, hj7, ?_, hacc, ?_, by rw [hd]; exact a.out⟩)
    · show st1.data.regs.get64 .r9 = _
      rw [reg_of hm1 r9]
      exact BitVec.eq_of_toNat_eq h9
    · show pair (st1.data.regs.get64 .r12) (st1.data.regs.get64 .r15) = _
      rw [reg_all hm1 kp (q := .r12) (by simp), reg_all hm1 kp (q := .r15) (by simp)]
      exact a.base

/-- **A stage's end.** -/
theorem h256 {C : Callees} {K k : Nat} (hp : Placed code k) : H256 C K k := by
  intro m hpre ch w s st a
  have fx := a.fx
  have sg := a.sg
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hr14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 224 := fx.r14.trans (aG hpre 192)
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 720 := fx.rbx.trans (aG hpre 688)
  have hm : Match E SF st.data := by match_with using [SF] [hrsp, hr14, hrbx] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5424 → E.load 0 (32 + o) 8 = word st.data.dmem (at' (B m) o) := fun o ho => by
    rw [aG hpre]; exact load_eq rfl (gM.of_kept hk) (by omega)
  walk_keep hp w256 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals
    ok_split w256_ok with kp ax bx dx si sp r12 r14 r15 mm rg
    have hww : writesWithin w256.S0 [] = true := by simp only [writesWithin, mm, List.all_nil]
    have hd : st1.data.dmem = st.data.dmem :=
      dmem_ext fun q => (hm1.sameOutside_within hwf hww) q fun ⟨p, hp, _⟩ => by simp at hp
    have hsp : rspOf st1.data = rspOf st.data := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp]
      exact (eval_ptr rfl 32).trans hrsp.symm
    have fx1 : Fix155 C K m ch st1 := fx.of_mem hd hsp hm1.df
      ((reg_of hm1 bx).trans ((eval_ptr rfl 720).trans hrbx.symm))
      ((reg_of hm1 r14).trans ((eval_ptr rfl 224).trans hr14.symm))
    have hs := sg.ls
    have e72 := atG hpre (o := 72) (by decide)
    obtain ⟨fM, -, -⟩ := stackPartE hpre (b := at' (B m) 72) (n := 8) (by rw [e72]; omega) (by rw [e72]; omega)
    have hbase : pair (reg st1.data .r12) (reg st1.data .r15) = stage (sqOf s) (csOf ch s) (baseOf ch w s) := by
      show pair (st1.data.regs.get64 .r12) (st1.data.regs.get64 .r15) = _
      rw [reg_of hm1 r12, reg_of hm1 r15]
      exact a.acc
    rw [show E.load 0 104 1 = wordN st.data.dmem (at' (B m) 72) 1 from
      (load_eqN rfl (gM.of_kept hk) (by decide)).trans (by rw [aG hpre 72]), flagW (fM.of_kept hk)] at hc1
    have hw72 := sg.w72
  · -- the image done
    have hs1 : s = 1 := by
      have := of_decide_eq_false hc1
      omega
    subst hs1
    refine .done _ (.inr ⟨hpc1, fx1, sg.lt, by rw [hd]; exact sg.w48, ?_, ?_, by rw [hd]; exact a.out⟩)
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 dx]
      exact (eval_ptr rfl 3368).trans (aG hpre 3336).symm
    · show pair (st1.data.regs.get64 .rdi) (st1.data.regs.get64 .r8) = _
      rw [reg_all hm1 kp (q := .rdi) (by simp), reg_all hm1 kp (q := .r8) (by simp), applyMap_stages]
      exact a.acc
  · -- the next stage
    have hs0 : s = 0 := by
      have := of_decide_eq_true hc1
      omega
    subst hs0
    refine .done _ (.inl ⟨rfl, hpc1, fx1, sg.lt, by decide, (reg_of hm1 ax).trans rfl, ?_, ?_,
      by rw [hd]; exact sg.desc, by rw [hd]; exact sg.w48, ?_, by rw [hd]; exact a.out⟩)
    · show (st1.data.regs.get64 .rsi).toNat % 2 = 1
      rw [reg_of hm1 si]
      exact merge1_odd _
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 dx]
      exact (eval_ptr rfl 3368).trans (aG hpre 3336).symm
    · rw [hbase, baseOf_one]

end

end

end X86.Pilot.StackOpenHead
