module

public import X86.Pilot.ProjLoopKit
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: a task's part

`w106`: the rows' bounds checks (never failing: the task's sequence is below `n_sequences`), the part's length `row`;
an empty row goes to the next task or, after the last, moves the rows to the result (the frees' head); else the
inner loop at element 0 (`step106`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Pilot.DispatchKit (apart_of_notIn)

@[expose] public section

theorem ultV {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eqV {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  rw [eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem incV (t : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

section
variable [AllocModel] [XHost]

/-- Part `t`'s `Vec` in the array: data memory, not wrapping, apart from the frame and the result. -/
theorem arrT {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {p : BitVec 64} {d0 d : DataMem}
    (hP : Parts X m d0 p) (hk : Kept d0 d) {t : Nat} (ht : t < tot m) :
    Mapped d (p + BitVec.ofNat 64 (24 * t)) 24 ∧ NoWrap (p + BitVec.ofNat 64 (24 * t)) 24 ∧
      Apart (B m) 168 (p + BitVec.ofNat 64 (24 * t)) 24 ∧ Apart (p + BitVec.ofNat 64 (24 * t)) 24 (resP m) 24 := by
  obtain ⟨b0m, -, -, -, -⟩ := reg0 h
  obtain ⟨-, hF, -⟩ := hP.arr (by omega)
  have pnw := hF.1
  unfold NoWrap at pnw
  have e1 : (p + BitVec.ofNat 64 (24 * t)).toNat = p.toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
  have h0 : ∀ i < 24, m.dmem.get? (p + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 i) = none := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hF.2.1 _ (by omega)
  refine ⟨(hF.2.2.1.shift (by omega)).of_kept hk, by unfold NoWrap; omega,
    (apart_ns (by decide) (by decide) h0 b0m).symm, apart_ns (by decide) (by decide) h0 h.rMap⟩

/-- **A task's part**: the next task, the inner loop, or the frees. -/
theorem step106 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {p c q : BitVec 64}
    {d0 : DataMem} (hP : Parts X m d0 p) (hR : RowsB m p c q d0) {t : Nat} {st : MachineState}
    (hA : A106 k X m p c q d0 t st) :
    Eventually stepX (fun st' => H99 k X m p c q d0 (t + 1) st' ∨ I122 k X m p c q d0 t 0 st' ∨
      F144 D k X m p c q d0 0 st') st := by
  obtain ⟨b0m, b0n, b0g, b0r, -⟩ := reg0 h
  have b0m' := b0m.of_kept hA.lm.cf.kept
  have rM := h.rMap.of_kept hA.lm.cf.kept
  have ht := hA.lt
  obtain ⟨aM, aN, a01, a12⟩ := arrT h hP hA.lm.kept ht
  let E := Env.ofMachine st.data [(B m, 168), (p + BitVec.ofNat 64 (24 * t), 24), (resP m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m', b0n⟩, ⟨aM, aN⟩, ⟨rM, h.rNw⟩, trivial⟩
    (List.pairwise_cons.2 ⟨fun y hy => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact a01
      · exact b0r, List.pairwise_pair.2 a12⟩)
  have hl : ∀ w ∈ ws5 m c q, E.load 0 w.1 8 = w.2 := fun w hw =>
    (load_eq (r := 0) rfl b0m' (ws5_le w hw).2).trans (hA.lm.cf.words w hw)
  have hm : Match E S106 st.data := by
    have h0 : Match E (init [168, 24, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.lm.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlias (x := .reg .r8) (r := 1) (o := 0) ?_).withAlias (x := .load 0 16 8) (r := 2) (o := 0) ?_
    · rw [Env.base_eq (b := p + BitVec.ofNat 64 (24 * t)) (n := 24) rfl]
      exact hA.lr.r8.trans (by simp)
    · rw [Env.base_eq (b := resP m) (n := 24) rfl, evLoad]
      exact (hl (16, resP m) mem16).trans (by simp)
  have hlen : E.load 1 16 8 = rowW m := by
    refine (load_eq (r := 1) rfl aM (by decide)).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (lm_word hP hR hA.lm ht (o := 16) (by decide)).trans (hP.each t ht).len
  have hptr : E.load 1 8 8 = pptr d0 p t := by
    refine (load_eq (r := 1) rfl aM (by decide)).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact lm_word hP hR hA.lm ht (o := 8) (by decide)
  have rC := h.rowC
  have sr := seq_row ht
  have hax : E.regs .rax = BitVec.ofNat 64 (t / nR m) := hA.rax
  have hbp : E.regs .rbp = BitVec.ofNat 64 (row m) := hA.lr.rbp.trans (rowW_eq m)
  have hdi : E.regs .rdi = BitVec.ofNat 64 (nSeq m * row m) := hA.lr.rdi
  have hmul : BinOp.apply .mul .W64 (E.regs .rax) (E.regs .rbp) = BitVec.ofNat 64 (t / nR m * row m) := by
    rw [hax, hbp]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_mul]
  have hsub : BinOp.apply .sub .W64 (E.regs .rdi) (BinOp.apply .mul .W64 (E.regs .rax) (E.regs .rbp)) =
      BitVec.ofNat 64 (nSeq m * row m - t / nR m * row m) := by
    rw [hmul, hdi]
    exact subN (by omega) (by omega)
  have r64 : nSeq m * row m < 2 ^ 64 := by omega_only [rC]
  have pnw : p.toNat + 24 * tot m ≤ 2 ^ 64 := (hP.arr (by omega)).2.1.1
  have h8 : E.regs .r8 = p + BitVec.ofNat 64 (24 * t) := hA.lr.r8
  have h12 : E.regs .r12 = p + BitVec.ofNat 64 (24 * tot m) := hA.lr.r12
  have hbp' : E.regs .rbp = rowW m := hA.lr.rbp
  have nx : (CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (E.regs .r8)) (E.regs .r12)) =
      decide (t + 1 = tot m) := by rw [h8, h12, eq24 pnw ht]
  ok_split w106_ok with a_cs a_k a_ax a_dx a_sp a_mem a_rg b_cs b_k b_ax b_dx b_sp b_mem b_rg c_cs c_k c_ax c_cx
    c_dx c_sp c_8 c_mem c_rg d_k d_ax d_bx d_cx d_dx d_sp d_8 d_l8 d_l0 d_l16 d_ww d_rg e_cs e_k e_ax e_dx e_sp e_9
    e_10 e_mem e_rg
  refine walk_then hp w106 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
  · -- The first bounds check: never fails.
    exfalso
    rw [hmul, hdi, ultV r64 (by omega), decide_eq_true_eq] at hc1
    omega
  · -- The second: never fails.
    exfalso
    obtain ⟨c1, -⟩ := hc1
    rw [hsub, hbp, ultV (by omega) (by omega), eqV (by omega) (by omega)] at c1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    omega
  · -- An empty row: the next task.
    obtain ⟨c1, c2, -⟩ := hc1
    rw [nx] at c1
    simp only [hbp', hlen, ite_self, andZ] at c2
    rw [rowW_eq, eqV (by omega) (by decide)] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    simp only [decide_eq_true_eq] at c2
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf c_mem
    refine .done _ (.inl ⟨hpc1, ⟨(reg_of hm1 c_sp).trans (eval_ptr rfl 8),
      ⟨by rw [hd]; exact hA.lm.cf.words, hm1.df.trans hA.lm.cf.df, by rw [hd]; exact hA.lm.cf.kept⟩,
      by rw [hd]; exact hA.lm.same, by rw [hd]; exact hA.lm.kept⟩,
      ⟨(reg_of hm1 c_cx).trans (by simp only [Sym.eval]; rw [show E.regs .rcx = _ from hA.lr.rcx, incV]),
        (reg_of hm1 c_8).trans (by simp only [Sym.eval]; rw [h8, nxt24]),
        (reg_cs hm1 c_cs rfl).trans hA.lr.r12, (reg_all hm1 c_k (by simp)).trans hA.lr.rsi,
        (reg_all hm1 c_k (by simp)).trans hA.lr.rdi, (reg_cs hm1 c_cs rfl).trans hA.lr.rbp,
        (reg_cs hm1 c_cs rfl).trans hA.lr.r14, (reg_cs hm1 c_cs rfl).trans hA.lr.r15⟩,
      fun qq _ w hw => absurd hw (by omega), by omega⟩)
  · -- An empty row after the last task: the result, to the frees.
    obtain ⟨c1, c2, -⟩ := hc1
    rw [nx] at c1
    simp only [hbp', hlen, ite_self, andZ] at c2
    rw [rowW_eq, eqV (by omega) (by decide)] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    simp only [decide_eq_true_eq] at c2
    have hww : SameOutside st.data.dmem st1.data.dmem (InRange (resP m + BitVec.ofNat 64 0) (24 - 0)) :=
      hm1.sameOutside_range hwf d_ww (r := 2) (sz := 24) (lo := 0) (hi := 24) rfl h.rNw (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hww
    have hW := words_walk hm1 hwf (r := 2) (sz' := 24) (by rw [d_rg]; rfl) rfl s106_ok
    refine .done _ (.inr (.inr ⟨hpc1, ⟨(reg_of hm1 d_sp).trans (eval_ptr rfl 8),
      CallFrame.walk hA.lm.cf hm1 hwf d_ww (r := 0) (sz := 168) rfl rfl fun w hw hne b sz hb => ?_,
      (hA.lm.same.trans hww).mono fun a ha => ha.elim .inl fun h' => .inr (.inl h'),
      fun a ha _ => hm1.kept hwf a (hA.lm.kept a ha),
      fun a _ => (live_eq hww (fun i hi hx => not_inRange_of_apart h.rG.symm base_nw h.rNw hi hx) a).trans
        (lm_live hR hA.lm a), fun qq _ w hw => absurd hw (by omega), ?_, ?_, ?_⟩, by omega,
      (reg_of hm1 d_bx).trans (by
        simp only [Sym.eval]
        rw [show E.regs .r15 = p from hA.lr.r15]
        simp [BinOp.apply, low_W64, ext_W64]),
      (reg_all hm1 d_k (by simp)).trans hA.lr.r14, (reg_all hm1 d_k (by simp)).trans hA.lr.r15⟩))
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
      subst hw
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      first | exact b0r.symm | (rw [← hb.1]; exact b0r.symm)
    · have := wAt (o := 0) (s := .load 0 56 8) hW (by simp [resS])
      rw [BitVec.add_zero, evLoad] at this
      exact this.trans (hl (56, c) mem56)
    · exact ((wAt (o := 8) (s := .load 0 64 8) hW (by simp [resS])).trans (evLoad _ _ _ _)).trans
        (hl (64, q) mem64)
    · exact ((wAt (o := 16) (s := .load 0 72 8) hW (by simp [resS])).trans (evLoad _ _ _ _)).trans
        (hl (72, BitVec.ofNat 64 (nSeq m * row m)) mem72)
  · -- The inner loop at element 0.
    obtain ⟨c1, -⟩ := hc1
    simp only [hbp', hlen, ite_self, andZ] at c1
    rw [rowW_eq, eqV (by omega) (by decide)] at c1
    simp only [decide_eq_false_iff_not] at c1
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf e_mem
    refine .done _ (.inr (.inl ⟨hpc1, ⟨(reg_of hm1 e_sp).trans (eval_ptr rfl 8),
      ⟨by rw [hd]; exact hA.lm.cf.words, hm1.df.trans hA.lm.cf.df, by rw [hd]; exact hA.lm.cf.kept⟩,
      by rw [hd]; exact hA.lm.same, by rw [hd]; exact hA.lm.kept⟩,
      ⟨(reg_all hm1 e_k (by simp)).trans hA.lr.rcx, (reg_all hm1 e_k (by simp)).trans hA.lr.r8,
        (reg_cs hm1 e_cs rfl).trans hA.lr.r12, (reg_all hm1 e_k (by simp)).trans hA.lr.rsi,
        (reg_all hm1 e_k (by simp)).trans hA.lr.rdi, (reg_cs hm1 e_cs rfl).trans hA.lr.rbp,
        (reg_cs hm1 e_cs rfl).trans hA.lr.r14, (reg_cs hm1 e_cs rfl).trans hA.lr.r15⟩,
      by rw [hd]; exact hA.rows, ht, by omega,
      (reg_of hm1 e_ax).trans (by simp only [Sym.eval]; rw [hmul, show E.regs .rsi = q from hA.lr.rsi, shl4]),
      reg_of hm1 e_10,
      (reg_of hm1 e_9).trans (by
        simp only [Sym.eval]
        rw [hptr]
        simp [BinOp.apply, low_W64, ext_W64, BitVec.add_comm]),
      (reg_of hm1 e_dx).trans (by simp only [Sym.eval, hbp', hlen, ite_self]; rw [rowW_eq, Nat.sub_zero])⟩))
end

end

end X86.Pilot.Proj
