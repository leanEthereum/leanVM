module

public import X86.Pilot.FoldReduceLoop

/-!
# `fold_reduce`: a turn of the combine loop

`wL` from the head at slot `j`: the tag set or clear, back to the head at `j + 1` or, after the last slot, `free`.
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce

@[expose] public section

theorem orS_eval [Labels] (E : Env) : orS.eval E = E.regs .r15 ||| E.load 0 0 8 := by
  simp only [orS, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem nxS_eval [Labels] (E : Env) : nxS.eval E = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rax) := by
  simp only [nxS, Sym.eval]

section
variable [AllocModel] [XHost]

/-- **A turn**: back to the head at `j + 1`, or `free` and `At47`. -/
theorem turn {D k j : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost)
    {m : MachineData} (h : Pre D m) {p : BitVec 64} {st : MachineState} (hH : Head D k m p j st) :
    Eventually stepX (fun st' ↦ At47 D k m st' ∨ Head D k m p (j + 1) st') st := by
  have hN := nums h
  have nb128 := hN.nb128
  have hlt := hH.lt
  obtain ⟨b0m, b0n, -, -⟩ := reg0 h
  have hown := hH.own
  have pnw := hown.1
  have pnw' := pnw
  unfold NoWrap at pnw'
  have hk := hH.cf.kept
  have am : Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * j)) 16 := hown.2.2.1.shift (by omega)
  have an : NoWrap (p + BitVec.ofNat 64 (16 * j)) 16 := pnw.shift (by omega) (by decide)
  have hap : Apart (p + BitVec.ofNat 64 (16 * j)) 16 (B0 m) 120 :=
    apart_of_notIn (by decide) (by decide) fun q hq hk' ↦ RustAlloc.not_fresh hown (mapped_in b0m hk')
      (hq.widen (by omega) pnw (by decide))
  let E := Env.ofMachine st.data [(p + BitVec.ofNat 64 (16 * j), 16), (B0 m, 120)] (fun _ ↦ 0)
    (Host.addrOf (k + 47)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨am, an⟩, ⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_pair.2 hap)
  have hm : Match E S36 st.data := by
    have h0 : Match E (init [16, 120] [(.rsp, .ptr 1 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .reg .rax) (r := 0) (o := 0) (by
      show st.data.regs.get64 .rax = _
      rw [Env.base_eq (b := p + BitVec.ofNat 64 (16 * j)) (n := 16) rfl]
      exact hH.rax.trans (by simp))
  have l0 : E.load 0 0 8 = word st.data.dmem (p + BitVec.ofNat 64 (16 * j)) := by
    rw [load_eq (r := 0) rfl am (by decide), BitVec.add_zero]
  have l8 : E.load 0 8 8 = word st.data.dmem (p + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) :=
    load_eq (r := 0) rfl am (by decide)
  have hor : orS.eval E = reg st.data .r15 ||| word st.data.dmem (p + BitVec.ofNat 64 (16 * j)) := by
    rw [orS_eval, l0]
    rfl
  have hnx : nxS.eval E = p + BitVec.ofNat 64 (16 * (j + 1)) :=
    (nxS_eval E).trans ((congrArg (BinOp.apply .add .W64 (BitVec.ofNat 64 16)) hH.rax).trans (nxt_eq p j))
  have stp := enc_step hH.acc (hH.sl j hlt)
  rw [← accE_succ] at stp
  -- The loop test: another slot unless `j + 1 = blocks`.
  have hend : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rax))
      (reg st.data .rbx) = decide (j + 1 = nb m) := by
    rw [hH.rax, hH.rbx, nxt_eq]
    by_cases hj : j + 1 = nb m
    · rw [hj]
      simp only [CmpOp.apply, low_W64, beq_self_eq_true, decide_true]
    · have hne := ne_of_lt' (p := p) (a := 16 * (j + 1)) (b := 16 * nb m) (by omega) (by omega) (by omega)
      simp only [CmpOp.apply, low_W64, hj, decide_false]
      exact beq_false_of_ne hne
  have hbit := bit_of hH.acc
  have rest : ∀ st1 : MachineState, st1.data.dmem = st.data.dmem → st1.data.df = st.data.df →
      (∀ b, b < nb m → Res m p b st1.data.dmem) ∧ CallFrame m (B0 m) (wsA m) st1.data ∧
        Fresh m.dmem st1.data.dmem p (16 * nb m) ∧ live st1.data.dmem p = some (16 * nb m) ∧
        (∀ q, q ≠ p → live st1.data.dmem q = live m.dmem q) ∧ SameOutside m.dmem st1.data.dmem (Fr D m) :=
    fun st1 hd hdf ↦ ⟨fun b hb ↦ hd ▸ hH.sl b hb, ⟨fun w hw ↦ hd ▸ hH.cf.words w hw, hdf.trans hH.cf.df, hd ▸ hk⟩,
      hd ▸ hown, hd ▸ hH.lvp, fun q hq ↦ hd ▸ hH.lv q hq, hd ▸ hH.f⟩
  have hww : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → writesWithin S [(1, 0, 8)] = true →
      SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 8) := fun hm1 hw1 ↦ by
    have := hm1.sameOutside_range hwf hw1 (r := 1) (sz := 120) (lo := 0) (hi := 8) rfl (b0n.mono (by decide))
      (by decide)
    rwa [BitVec.add_zero, Nat.sub_zero] at this
  have hcfw : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → writesWithin S [(1, 0, 8)] = true →
      CallFrame m (B0 m) (wsA m) st1.data := fun hm1 hw1 ↦
    hH.cf.walk hm1 hwf hw1 (r := 1) (sz := 120) rfl rfl fun q hq hne ↦ by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      exact absurd rfl hne
  ok_split wL_ok with a_ax a_15 a_sp a_k a_mem b_di b_15 b_sp b_k b_ww c_ax c_15 c_12 c_sp c_k c_mem d_di d_15 d_12
    d_sp d_k d_ww
  refine walk_then hp wL hwf
    (by simp only [AllOf, Stop.RetOk, and_true, true_and, and_self] <;> rfl) hH.pc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ .done _ (.inr ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ .done _ (.inr ?_), fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- The tag set, another slot.
    have c1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rax))
      (reg st.data .rbx))) = true := hc.1
    have c2 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = true := hc.2.1
    rw [hend] at c1
    rw [hbit] at c2
    have hj : j + 1 ≠ nb m := fun e ↦ by simp [e] at c1
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rest st1 (Match.dmem_eq hm1 hwf a_mem) hm1.df
    exact ⟨hpc1, by omega, (hm1.regs .rsp _ a_sp).trans (eval_ptr rfl 8), (hm1.regs .rax _ a_ax).trans hnx,
      (keepR hm1 a_k (by simp)).trans hH.rbx, (keepR hm1 a_k (by simp)).trans hH.r14,
      by rw [show reg st1.data .r15 = _ from (hm1.regs .r15 _ a_15).trans hor,
        show reg st1.data .r12 = _ from keepR hm1 a_k (by simp)]; exact stp.1 c2,
      r1, r2, hH.p0, r3, r4, r5, r6, (keepR hm1 a_k (by simp)).trans hH.cs.1,
      (keepR hm1 wL_r13.1 (by simp)).trans hH.cs.2⟩
  · -- The tag set, the last slot: `free`.
    have c1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rax))
      (reg st.data .rbx))) = false := hc.1
    have c2 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = true := hc.2.1
    rw [hend] at c1
    rw [hbit] at c2
    have hj : j + 1 = nb m := by simpa using c1
    have hacc : Enc (resE m) (reg st1.data .r15) (reg st1.data .r12) := by
      rw [show reg st1.data .r15 = _ from (hm1.regs .r15 _ b_15).trans hor,
        show reg st1.data .r12 = _ from keepR hm1 b_k (by simp)]
      show Enc (accE m (nb m)) _ _
      rw [← hj]
      exact stp.1 c2
    exact Eventually.mono (freeStep hfree h hH (hww hm1 b_ww) (hm1.kept hwf) hpc1
      ((hm1.regs .rsp _ b_sp).trans (ptr0 rfl)) ((hm1.regs .rdi _ b_di).trans hH.r14) hacc (hcfw hm1 b_ww)
      ⟨(keepR hm1 b_k (by simp)).trans hH.cs.1, (keepR hm1 wL_r13.2.1 (by simp)).trans hH.cs.2⟩)
      fun _ h' ↦ .inl h'
  · -- The tag clear, another slot.
    have c1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rax))
      (reg st.data .rbx))) = true := hc.1
    have c2 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = false := hc.2.1
    rw [hend] at c1
    rw [hbit] at c2
    have hj : j + 1 ≠ nb m := fun e ↦ by simp [e] at c1
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rest st1 (Match.dmem_eq hm1 hwf c_mem) hm1.df
    exact ⟨hpc1, by omega, (hm1.regs .rsp _ c_sp).trans (eval_ptr rfl 8), (hm1.regs .rax _ c_ax).trans hnx,
      (keepR hm1 c_k (by simp)).trans hH.rbx, (keepR hm1 c_k (by simp)).trans hH.r14,
      by rw [show reg st1.data .r15 = _ from (hm1.regs .r15 _ c_15).trans hor,
        show reg st1.data .r12 = _ from (hm1.regs .r12 _ c_12).trans l8]; exact stp.2 c2,
      r1, r2, hH.p0, r3, r4, r5, r6, (keepR hm1 c_k (by simp)).trans hH.cs.1,
      (keepR hm1 wL_r13.2.2.1 (by simp)).trans hH.cs.2⟩
  · -- The tag clear, the last slot: `free`.
    have c1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rax))
      (reg st.data .rbx))) = false := hc.1
    have c2 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = false := hc.2.1
    rw [hend] at c1
    rw [hbit] at c2
    have hj : j + 1 = nb m := by simpa using c1
    have hacc : Enc (resE m) (reg st1.data .r15) (reg st1.data .r12) := by
      rw [show reg st1.data .r15 = _ from (hm1.regs .r15 _ d_15).trans hor,
        show reg st1.data .r12 = _ from (hm1.regs .r12 _ d_12).trans l8]
      show Enc (accE m (nb m)) _ _
      rw [← hj]
      exact stp.2 c2
    exact Eventually.mono (freeStep hfree h hH (hww hm1 d_ww) (hm1.kept hwf) hpc1
      ((hm1.regs .rsp _ d_sp).trans (ptr0 rfl)) ((hm1.regs .rdi _ d_di).trans hH.r14) hacc (hcfw hm1 d_ww)
      ⟨(keepR hm1 d_k (by simp)).trans hH.cs.1, (keepR hm1 wL_r13.2.2.2 (by simp)).trans hH.cs.2⟩)
      fun _ h' ↦ .inl h'

end

end

end X86.Pilot.FoldReduce
