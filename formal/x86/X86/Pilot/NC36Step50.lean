module

public import X86.Pilot.NC36Back50

/-!
# The claim blocks task: `w50`, the backward scan's test
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The backward scan's test**: count 0 stores the slot (then the next claim or the return), else the element. -/
theorem back50 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64}
    {c n : Nat} (st : MachineState) (hB : Bk k m i p c n 50 st) :
    Eventually (stepX) (fun st' => H18 k m (i + 1) st' ∨ Ret m st' ∨ (0 < n ∧ Bk k m i p c n 53 st')) st := by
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
    refine .done _ (.inl (toNext st1 hC hbs hl.2.2 hne ((hm1.regs .rsp _ o4).trans ((eval_ptr rfl 8).trans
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
    exact .done _ (.inr (.inl (toRet st1 hbs he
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
    exact .done _ (.inr (.inr ⟨hn0, hl.2.2, hC.same (hm1.dmem_eq hwf o35) hm1.df (hm1.calleeSaved o32)
      ((hm1.regs .rsp _ o34).trans ((eval_ptr rfl 8).trans hC.rg.rsp.symm)), hnG,
      (reg_all hm1 o33 (q := .rcx) (by simp)).trans hB.rcx, (reg_all hm1 o33 (q := .rdi) (by simp)).trans hB.rdi,
      (reg_all hm1 o33 (q := .rax) (by simp)).trans hB.rax, (reg_all hm1 o33 (q := .rdx) (by simp)).trans hB.rdx,
      (reg_all hm1 o33 (q := .rsi) (by simp)).trans hB.rsi, hB.z⟩))

end

end

end X86.Pilot.NC36Model
