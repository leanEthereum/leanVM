module

public import X86.Pilot.ProjLoop
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: after `from_elem`

`w92`: no tasks, the rows' `Vec` moved to the result, to the last free (`C160`); else the loop's head at task 0, the
rows zero (`step92`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in inN)

@[expose] public section

theorem evLoad [Labels] (E : Env) (r off n : Nat) : (Sym.load r off n).eval E = E.load r off n := by
  simp only [Sym.eval]

/-- Word `w < 2 row` of sequence `qq` as element and half. -/
theorem wsplit {m : MachineData} {qq w : Nat} (hw : w < 2 * row m) :
    16 * (qq * row m) + 8 * w = 16 * (qq * row m + w / 2) + 8 * (w % 2) ∧ w / 2 < row m := by
  omega

theorem mem16 {m : MachineData} {c q : BitVec 64} : (16, resP m) ∈ ws5 m c q := by simp [ws5, ws4, ws3, ws2, ws1]
theorem mem56 {m : MachineData} {c q : BitVec 64} : (56, c) ∈ ws5 m c q := by simp [ws5]
theorem mem64 {m : MachineData} {c q : BitVec 64} : (64, q) ∈ ws5 m c q := by simp [ws5]
theorem mem72 {m : MachineData} {c q : BitVec 64} : (72, BitVec.ofNat 64 (nSeq m * row m)) ∈ ws5 m c q := by
  simp [ws5]

section
variable [AllocModel] [XHost]


/-- **After `from_elem`.** -/
theorem step92 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {p c q : BitVec 64}
    {st : MachineState} (hA : A92 D k X m p c q st) :
    Eventually stepX (fun st' => H99 k X m p c q st.data.dmem 0 st' ∨ C160 D k X m p c q st.data.dmem st') st := by
  obtain ⟨b0m, b0n, b0g, b0r, -⟩ := reg0 h
  have hk := hA.fx.cf.kept
  have b0m' := b0m.of_kept hk
  have rM := h.rMap.of_kept hk
  let E := Env.ofMachine st.data [(B m, 168), (resP m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m', b0n⟩, ⟨rM, h.rNw⟩, trivial⟩ (List.pairwise_pair.2 b0r)
  have hl : ∀ w ∈ ws5 m c q, E.load 0 w.1 8 = w.2 := fun w hw =>
    (load_eq (r := 0) rfl b0m' (ws5_le w hw).2).trans (hA.fx.cf.words w hw)
  have hm : Match E S92 st.data := by
    have h0 : Match E (init [168, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.fx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .load 0 16 8) (r := 1) (o := 0) (by
      rw [Env.base_eq (b := resP m) (n := 24) rfl]
      exact (hl (16, resP m) mem16).trans (by simp))
  have tC := h.totC
  have t64 : tot m < 2 ^ 64 := by omega_only [tC]
  have rC := h.rowC
  ok_split w92_ok with a_cs a_k a_ax a_cx a_sp a_8 a_0 a_16 a_ww a_rg b_k b_cx b_si b_di b_sp b_8 b_12 b_mem b_rg
  walk_open hp w92 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- No tasks: the result, to the last free.
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r14) (E.regs .r14)) (BitVec.ofNat 64 0) =
      true := hc1.1
    rw [andZ, eqN, decide_eq_true_eq] at c1
    have t0 : tot m = 0 := by
      have := c1
      rw [show E.regs .r14 = _ from hA.r14, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt t64] at this
      omega
    have hww : SameOutside st.data.dmem st1.data.dmem (InRange (resP m + BitVec.ofNat 64 0) (24 - 0)) :=
      hm1.sameOutside_range hwf a_ww (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl h.rNw (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hww
    have hW := words_walk hm1 hwf (r := 1) (sz' := 24) (by rw [a_rg]; rfl) rfl s92_ok
    have ns0 : nSeq m = 0 := by
      have := nR_pos m
      unfold tot at t0
      rcases Nat.mul_eq_zero.mp t0 with e | e <;> omega
    refine .done _ (.inr ⟨hpc1, ⟨(reg_of hm1 a_sp).trans (eval_ptr rfl 8),
      CallFrame.walk hA.fx.cf hm1 hwf a_ww (r := 0) (sz := 168) rfl rfl fun w hw hne b sz hb => ?_,
      hww.mono fun a ha => .inr (.inl ha), fun a ha _ => hm1.kept hwf a ha,
      fun a _ => live_eq hww (fun i hi hx => not_inRange_of_apart h.rG.symm base_nw h.rNw hi hx) a,
      fun qq hq => absurd hq (by rw [ns0]; exact Nat.not_lt_zero _), ?_, ?_, ?_⟩,
      (reg_cs hm1 a_cs rfl).trans hA.r15⟩)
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
  · -- The loop's head at task 0.
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .r14) (E.regs .r14)) (BitVec.ofNat 64 0) =
      false := hc1.1
    rw [andZ, eqN, decide_eq_false_iff_not] at c1
    have t1 : 0 < tot m := by
      refine Nat.pos_of_ne_zero fun e => c1 ?_
      rw [show E.regs .r14 = _ from hA.r14, e]
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf b_mem
    refine .done _ (.inl ⟨hpc1, ⟨(reg_of hm1 b_sp).trans (eval_ptr rfl 8),
      ⟨by rw [hd]; exact hA.fx.cf.words, hm1.df.trans hA.fx.cf.df, by rw [hd]; exact hk⟩,
      by rw [hd]; exact fun _ _ => rfl, by rw [hd]; exact fun _ h => h⟩,
      ⟨reg_of hm1 b_cx,
        (reg_of hm1 b_8).trans (by simp only [Sym.eval]; rw [show E.regs .r15 = p from hA.r15]; simp), ?_,
        (reg_of hm1 b_si).trans ((evLoad _ _ _ _).trans (hl (64, q) mem64)),
        (reg_of hm1 b_di).trans ((evLoad _ _ _ _).trans (hl (72, BitVec.ofNat 64 (nSeq m * row m)) mem72)),
        (reg_all hm1 b_k (by simp)).trans hA.rbp, (reg_all hm1 b_k (by simp)).trans hA.r14,
        (reg_all hm1 b_k (by simp)).trans hA.r15⟩, fun qq hq w hw => ?_, t1⟩)
    · refine (reg_of hm1 b_12).trans ?_
      simp only [Sym.eval]
      rw [show E.regs .r15 = p from hA.r15, show E.regs .r12 = _ from hA.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [hd, accP_zero]
      obtain ⟨e, hlt⟩ := wsplit (qq := qq) hw
      rw [e]
      have hz := hA.zero (qq * row m + w / 2) (by
        have : qq * row m + row m ≤ nSeq m * row m := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hq
        omega)
      rcases Nat.mod_two_eq_zero_or_one w with e2 | e2
      · rw [e2, Nat.mul_zero, Nat.add_zero]
        exact hz.1
      · rw [e2]
        exact hz.2

end

end

end X86.Pilot.Proj
