module

public import X86.Pilot.NC36RgB

/-!
# The claim blocks task keeping the registry's invariant: the backward scan

`NC36Model.back50` and `back53`, `RegInv` carried: memory kept, or slot `i` stored (`stored_lv`).
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.BasisEq (fresh_out inR_mono midN posN)
open X86.Pilot.FromSums (none_of_kept)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The backward scan's test**: count 0 stores the slot (then the next claim or the return), else the element. -/
theorem back50Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64}
    {c n : Nat} (st : MachineState) (hB : Bk k m i p c n 50 st)
    (hri : RegInv m.dmem → RegInv st.data.dmem) :
    Eventually (stepX) (fun st' => (H18 k m (i + 1) st' ∨ Ret m st' ∨ (0 < n ∧ Bk k m i p c n 53 st')) ∧
      (RegInv m.dmem → RegInv st'.data.dmem)) st := by
  have hC := hB.cur
  have hk := hC.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  obtain ⟨oM, oN, aRO⟩ := outS_ok hpre hk hC.si hC.ie
  have hGl := G_le hpre
  have hnG := hB.nG
  have hiL : i + 1 < 2 ^ 64 := by have := hC.ie; have := (reg m .rdx).isLt; unfold eOf at *; omega
  let E := Env.ofMachine st.data [(R 80 m, 88), (outE m i, 40)] (fun _ => 0) (Host.addrOf (k + 50)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨oM, oN⟩, trivial⟩ (List.pairwise_pair.mpr aRO)
  have h0 : Match E (init [88, 40] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hC.rg.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S50 st.data := h0.withAlias (by
    rw [outS_alias hC.rg.r12 hC.rg.r14, Env.base_eq (b := outE m i) (n := 40) rfl, BitVec.ofInt_ofNat,
      BitVec.add_zero])
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) =
      decide (n = 0) := by
    rw [show E.regs .rax = _ from hB.rax]
    exact negZ (by omega_only [hGl, hnG])
  have hx : CmpOp.apply .eq .W64 (E.regs .rdi) (E.regs .rbx) = decide (i + 1 = eOf m) := by
    rw [show E.regs .rdi = _ from hB.rdi, show E.regs .rbx = BitVec.ofNat 64 (eOf m) from hC.rg.rbx.trans (ofNatTo _),
      BasisEq.eqNat (b := eOf m) hiL (reg m .rdx).isLt]
  have hld0 : ∀ o, o + 8 ≤ 88 → E.load 0 o 8 = word st.data.dmem (R 80 m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl hFm ho
  have hall : n = 0 → lastE (gam m i) (G m) = 0 := fun h => lastE_zero fun j hj => hB.z j (by omega) hj
  refine walk_then hp w50 hwf ?_ hB.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w50_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
    o26 o27 o28 o29 o30 o31 o32 o33 o34 o35 o36
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · have hm1 : Match E w50.S0 st1.data := hl.1
    have hne : i + 1 ≠ eOf m := by
      have h : (!CmpOp.apply .eq .W64 (E.regs .rdi) (E.regs .rbx)) = true := hl.2.1.1
      rw [hx] at h
      simpa using h
    have hn0 : n = 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) =
        true := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 40) := by
      have h := hm1.sameOutside_range hwf o12 (r := 1) (sz := 40) (lo := 0) (hi := 40) rfl oN (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hW : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (outE m i + BitVec.ofNat 64 o) =
        (loadSym w50.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 40) (by rw [o13]; rfl) rfl ho
    have w0 : word st1.data.dmem (outE m i) = BitVec.ofNat 64 c := by
      have h := hW 0 (by decide)
      rw [BitVec.add_zero, o10] at h
      exact h.trans ((hld0 8 (by decide)).trans hC.w8)
    have hbs := stored hpre hC hf1 (hm1.kept hwf) hm1.df w0
      (by rw [hW 8 (by decide), o9]; exact (hld0 16 (by decide)).trans hC.w16)
      (by rw [hW 16 (by decide), o11]; exact (hld0 24 (by decide)).trans hC.w24)
      (by rw [hW 24 (by decide), o8]; exact hB.rcx)
      (by rw [hW 32 (by decide), o7, hall hn0]; rfl)
    refine .done _ (andR (fun r => Reg0Alloc.regInv_same (hri r) (stored_lv hpre hC hf1) (hm1.kept hwf)) <|
      .inl (toNext st1 hC hbs hl.2.2 hne ((hm1.regs .rsp _ o4).trans ((eval_ptr rfl 8).trans
      hC.rg.rsp.symm)) (fun r hr hr14 => ?_) ((hm1.regs .r14 _ o6).trans hB.rdi)))
    have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reg_all hm1 o1 (by simp)
    · exact reg_all hm1 o1 (by simp)
    · exact reg_all hm1 o1 (by simp)
    · exact reg_all hm1 o1 (by simp)
    · exact absurd rfl hr14
    · exact reg_all hm1 o1 (by simp)
  · have hm1 : Match E w50.S1 st1.data := hl.1
    have he : i + 1 = eOf m := by
      have h : (!CmpOp.apply .eq .W64 (E.regs .rdi) (E.regs .rbx)) = false := hl.2.1.1
      rw [hx] at h
      simpa using h
    have hn0 : n = 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) =
        true := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 40) := by
      have h := hm1.sameOutside_range hwf o30 (r := 1) (sz := 40) (lo := 0) (hi := 40) rfl oN (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hW : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (outE m i + BitVec.ofNat 64 o) =
        (loadSym w50.S1.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 40) (by rw [o31]; rfl) rfl ho
    have w0 : word st1.data.dmem (outE m i) = BitVec.ofNat 64 c := by
      have h := hW 0 (by decide)
      rw [BitVec.add_zero, o28] at h
      exact h.trans ((hld0 8 (by decide)).trans hC.w8)
    have hbs := stored hpre hC hf1 (hm1.kept hwf) hm1.df w0
      (by rw [hW 8 (by decide), o27]; exact (hld0 16 (by decide)).trans hC.w16)
      (by rw [hW 16 (by decide), o29]; exact (hld0 24 (by decide)).trans hC.w24)
      (by rw [hW 24 (by decide), o26]; exact hB.rcx)
      (by rw [hW 32 (by decide), o25, hall hn0]; rfl)
    exact .done _ (andR (fun r => Reg0Alloc.regInv_same (hri r) (stored_lv hpre hC hf1) (hm1.kept hwf)) <|
      .inr (.inl (toRet st1 hbs he
      (exit_ret (r := 0) rfl hFm (o := 80) (by decide) (hC.bs.cf.word_at (by simp [ws])) hl.2.2)
      (exit_rsp hm1 rfl o19 (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]))
      (popped hC.bs.cf hld0 (hm1.regs .rbx _ o16) (hm1.regs .rbp _ o18) (hm1.regs .r12 _ o21)
        (hm1.regs .r13 _ o22) (hm1.regs .r14 _ o23) (hm1.regs .r15 _ o24)))))
  · have hm1 : Match E w50.S2 st1.data := hl.1
    have hn0 : 0 < n := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rax) (E.regs .rax)) (BitVec.ofNat 64 0) =
        false := hl.2.1.1
      rw [hz] at h
      simp only [decide_eq_false_iff_not] at h
      omega
    exact .done _ (andR (riEq (hm1.dmem_eq hwf o35) hri) <|
      .inr (.inr ⟨hn0, hl.2.2, hC.same (hm1.dmem_eq hwf o35) hm1.df (hm1.calleeSaved o32)
      ((hm1.regs .rsp _ o34).trans ((eval_ptr rfl 8).trans hC.rg.rsp.symm)), hnG,
      (reg_all hm1 o33 (q := .rcx) (by simp)).trans hB.rcx, (reg_all hm1 o33 (q := .rdi) (by simp)).trans hB.rdi,
      (reg_all hm1 o33 (q := .rax) (by simp)).trans hB.rax, (reg_all hm1 o33 (q := .rdx) (by simp)).trans hB.rdx,
      (reg_all hm1 o33 (q := .rsi) (by simp)).trans hB.rsi, hB.z⟩))

/-- **The backward scan's element.** -/
theorem back53Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64}
    {c n : Nat} (st : MachineState) (hB : Bk k m i p c n 53 st) (hn0 : 0 < n)
    (hri : RegInv m.dmem → RegInv st.data.dmem) :
    Eventually (stepX) (fun st' => (H18 k m (i + 1) st' ∨ Ret m st' ∨ Bk k m i p c (n - 1) 50 st') ∧
      (RegInv m.dmem → RegInv st'.data.dmem)) st := by
  have hC := hB.cur
  have hk := hC.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  obtain ⟨oM, oN, aRO⟩ := outS_ok hpre hk hC.si hC.ie
  obtain ⟨oM0, -, -⟩ := outS_ok hpre (d := m.dmem) (fun _ h => h) hC.si hC.ie
  have hGl := G_le hpre
  have hnG := hB.nG
  have hcl := hC.cl
  have hBk := hC.blk
  have hpn := hBk.nw
  unfold NoWrap at hpn
  have hc0 : 0 < c * 16 := by omega
  have hiL : i + 1 < 2 ^ 64 := by have := hC.ie; have := (reg m .rdx).isLt; unfold eOf at *; omega
  have eM : Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * (n - 1))) 16 := hBk.map.shift (by omega)
  have eN : NoWrap (p + BitVec.ofNat 64 (16 * (n - 1))) 16 := NoWrap.shift hBk.nw (by omega) (by decide)
  have eP : (p + BitVec.ofNat 64 (16 * (n - 1))).toNat = p.toNat + 16 * (n - 1) := toNat_add_ofNat _ _ (by omega)
  have aRE : Apart (R 80 m) 88 (p + BitVec.ofNat 64 (16 * (n - 1))) 16 := by
    have a := AllocZeroed.fresh_apart hBk.fr hc0 (frame_ok hpre (d := m.dmem) fun _ h => h).1 (by decide) hFn
    unfold Apart at a ⊢
    rw [eP]
    omega
  have aEO : Apart (p + BitVec.ofNat 64 (16 * (n - 1))) 16 (outE m i) 40 := by
    have a := AllocZeroed.fresh_apart hBk.fr hc0 oM0 (by decide) oN
    unfold Apart at a ⊢
    rw [eP]
    omega
  let E := Env.ofMachine st.data [(R 80 m, 88), (p + BitVec.ofNat 64 (16 * (n - 1)), 16), (outE m i, 40)]
    (fun _ => 0) (Host.addrOf (k + 53)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨eM, eN⟩, ⟨oM, oN⟩, trivial⟩ (.cons (fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact aRE
    · exact aRO) (List.pairwise_pair.mpr aEO))
  have h0 : Match E (init [88, 16, 40] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hC.rg.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S53 st.data := by
    refine (h0.withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .rdx = _
      rw [Env.base_eq (b := p + BitVec.ofNat 64 (16 * (n - 1))) (n := 16) rfl, BitVec.ofInt_ofNat,
        ← add_ofNat_add, show 16 * (n - 1) + 16 = 16 * n by omega]
      exact hB.rdx
    · rw [outS_alias hC.rg.r12 hC.rg.r14, Env.base_eq (b := outE m i) (n := 40) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
  obtain ⟨t0, t1⟩ := hC.tbl (n - 1) (by omega)
  have hl0 : E.load 1 0 8 = (gam m i (n - 1)).1 := (load_eq (r := 1) rfl eM (by decide)).trans (by
    rw [BitVec.add_zero]
    exact t0)
  have hl8 : E.load 1 8 8 = (gam m i (n - 1)).2 := (load_eq (r := 1) rfl eM (by decide)).trans t1
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) =
      decide (gam m i (n - 1) = (0, 0)) := by rw [hl0, hl8]; exact orZ _
  have hx : CmpOp.apply .eq .W64 (E.regs .rdi) (E.regs .rbx) = decide (i + 1 = eOf m) := by
    rw [show E.regs .rdi = _ from hB.rdi, show E.regs .rbx = BitVec.ofNat 64 (eOf m) from hC.rg.rbx.trans (ofNatTo _),
      BasisEq.eqNat (b := eOf m) hiL (reg m .rdx).isLt]
  have hld0 : ∀ o, o + 8 ≤ 88 → E.load 0 o 8 = word st.data.dmem (R 80 m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl hFm ho
  have hlast : gam m i (n - 1) ≠ (0, 0) → lastE (gam m i) (G m) = n := fun h => by
    rw [lastE_skip hnG hB.z, lastE_hit' hn0 h]
  refine walk_then hp w53 hwf ?_ hB.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w53_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
    o26 o27 o28 o29 o30 o31 o32 o33 o34 o35 o36 o37 o38 o39 o40 o41 o42
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · have hm1 : Match E w53.S0 st1.data := hl.1
    have hzt : gam m i (n - 1) = (0, 0) := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) =
        true := hl.2.1.1
      rw [hz] at h
      simpa using h
    have h16 : 16 * n < 2 ^ 64 := by omega_only [hGl, hnG]
    refine .done _ (andR (riEq (hm1.dmem_eq hwf o8) hri) <|
      .inr (.inr ⟨hl.2.2, hC.same (hm1.dmem_eq hwf o8) hm1.df (hm1.calleeSaved o1)
      ((hm1.regs .rsp _ o6).trans ((eval_ptr rfl 8).trans hC.rg.rsp.symm)), by omega,
      (reg_all hm1 o2 (q := .rcx) (by simp)).trans hB.rcx, (reg_all hm1 o2 (q := .rdi) (by simp)).trans hB.rdi,
      ?_, ?_, ?_, fun j h1 h2 => ?_⟩))
    · refine (hm1.regs .rax _ o3).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rax) = _
      rw [show E.regs .rax = _ from hB.rax]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 16 * n = 16 * (n - 1) + 16 by omega, BitVec.ofNat_add, BitVec.neg_add, BitVec.add_comm,
        BitVec.sub_add_cancel]
    · refine (hm1.regs .rdx _ o4).trans ?_
      show BinOp.apply .add .W64 (E.regs .rdx) (BitVec.ofNat 64 18446744073709551600) = _
      rw [show E.regs .rdx = _ from hB.rdx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 16 * n = 16 * (n - 1) + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
        show BitVec.ofNat 64 16 + BitVec.ofNat 64 18446744073709551600 = 0#64 by decide, BitVec.add_zero]
    · refine (hm1.regs .rsi _ o5).trans ?_
      show BinOp.apply .add .W64 (E.regs .rsi) (BitVec.ofNat 64 18446744073709551615) = _
      rw [show E.regs .rsi = _ from hB.rsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      have e : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1) + BitVec.ofNat 64 1 := by
        rw [← BitVec.ofNat_add, Nat.sub_add_cancel hn0]
      rw [e, BitVec.add_assoc, show BitVec.ofNat 64 1 + BitVec.ofNat 64 18446744073709551615 = 0#64 by decide,
        BitVec.add_zero]
    · rcases Nat.lt_or_ge j n with h | h
      · rw [show j = n - 1 by omega]
        exact hzt
      · exact hB.z j h h2
  · have hm1 : Match E w53.S1 st1.data := hl.1
    have hne : i + 1 ≠ eOf m := by
      have h : (!CmpOp.apply .eq .W64 (E.regs .rdi) (E.regs .rbx)) = true := hl.2.1.1
      rw [hx] at h
      simpa using h
    have hnz : gam m i (n - 1) ≠ (0, 0) := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) =
        false := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 40) := by
      have h := hm1.sameOutside_range hwf o22 (r := 2) (sz := 40) (lo := 0) (hi := 40) rfl oN (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hW : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (outE m i + BitVec.ofNat 64 o) =
        (loadSym w53.S1.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 40) (by rw [o23]; rfl) rfl ho
    have w0 : word st1.data.dmem (outE m i) = BitVec.ofNat 64 c := by
      have h := hW 0 (by decide)
      rw [BitVec.add_zero, o20] at h
      exact h.trans ((hld0 8 (by decide)).trans hC.w8)
    have hbs := stored hpre hC hf1 (hm1.kept hwf) hm1.df w0
      (by rw [hW 8 (by decide), o19]; exact (hld0 16 (by decide)).trans hC.w16)
      (by rw [hW 16 (by decide), o21]; exact (hld0 24 (by decide)).trans hC.w24)
      (by rw [hW 24 (by decide), o18]; exact hB.rcx)
      (by rw [hW 32 (by decide), o17, hlast hnz]; exact hB.rsi)
    refine .done _ (andR (fun r => Reg0Alloc.regInv_same (hri r) (stored_lv hpre hC hf1) (hm1.kept hwf)) <|
      .inl (toNext st1 hC hbs hl.2.2 hne ((hm1.regs .rsp _ o14).trans ((eval_ptr rfl 8).trans
      hC.rg.rsp.symm)) (fun r hr hr14 => ?_) ((hm1.regs .r14 _ o16).trans hB.rdi)))
    have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reg_all hm1 o10 (by simp)
    · exact reg_all hm1 o10 (by simp)
    · exact reg_all hm1 o10 (by simp)
    · exact reg_all hm1 o10 (by simp)
    · exact absurd rfl hr14
    · exact reg_all hm1 o10 (by simp)
  · have hm1 : Match E w53.S2 st1.data := hl.1
    have he : i + 1 = eOf m := by
      have h : (!CmpOp.apply .eq .W64 (E.regs .rdi) (E.regs .rbx)) = false := hl.2.1.1
      rw [hx] at h
      simpa using h
    have hnz : gam m i (n - 1) ≠ (0, 0) := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) =
        false := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 40) := by
      have h := hm1.sameOutside_range hwf o41 (r := 2) (sz := 40) (lo := 0) (hi := 40) rfl oN (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hW : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (outE m i + BitVec.ofNat 64 o) =
        (loadSym w53.S2.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 40) (by rw [o42]; rfl) rfl ho
    have w0 : word st1.data.dmem (outE m i) = BitVec.ofNat 64 c := by
      have h := hW 0 (by decide)
      rw [BitVec.add_zero, o39] at h
      exact h.trans ((hld0 8 (by decide)).trans hC.w8)
    have hbs := stored hpre hC hf1 (hm1.kept hwf) hm1.df w0
      (by rw [hW 8 (by decide), o38]; exact (hld0 16 (by decide)).trans hC.w16)
      (by rw [hW 16 (by decide), o40]; exact (hld0 24 (by decide)).trans hC.w24)
      (by rw [hW 24 (by decide), o37]; exact hB.rcx)
      (by rw [hW 32 (by decide), o36, hlast hnz]; exact hB.rsi)
    exact .done _ (andR (fun r => Reg0Alloc.regInv_same (hri r) (stored_lv hpre hC hf1) (hm1.kept hwf)) <|
      .inr (.inl (toRet st1 hbs he
      (exit_ret (r := 0) rfl hFm (o := 80) (by decide) (hC.bs.cf.word_at (by simp [ws])) hl.2.2)
      (exit_rsp hm1 rfl o30 (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]))
      (popped hC.bs.cf hld0 (hm1.regs .rbx _ o26) (hm1.regs .rbp _ o29) (hm1.regs .r12 _ o32)
        (hm1.regs .r13 _ o33) (hm1.regs .r14 _ o34) (hm1.regs .r15 _ o35)))))

end

end

end X86.Pilot.NC36Model
