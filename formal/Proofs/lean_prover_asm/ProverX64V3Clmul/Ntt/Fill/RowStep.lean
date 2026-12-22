module

public import ProverX64V3Clmul.Ntt.Fill.MemStep

/-!
# `Stage::fill`: a row of each loop

`row_step`: from the head of the loop with padding at row `i` (`.LStageFill_10`, `Head`), the
machine runs the row's path (`rowPath p`, its tests the padding tests) and `b11`, writing the row:
back at the head at row `i + 1`, or at `.LStageFill_45` after the last row (`Done`).
`rowU_step`: the same for the loop without padding (`.LStageFill_44`, `HeadU`, the block `b49`).
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

namespace Run

@[expose] public section

/-- **At `.LStageFill_45`, after the rows**: RSP the frame, the rows written. -/
structure Done (R : Run) (d : MachineData) : Prop where
  rsp : reg d .rsp = R.F
  mem : R.MemInv R.rows d.dmem
  df : d.df = R.m0.df

end

variable {R : Run}

public section

theorem rows_lt : R.rows < 2 ^ 64 := by
  have := (reg R.m0 .rdx).isLt
  unfold rows len
  omega

theorem eval_eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact hab this

theorem add_one_ofNat (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem rowAddr_succ (i : Nat) : R.rowAddr i + BitVec.ofInt 64 992 = R.rowAddr (i + 1) + 480#64 := by
  unfold rowAddr
  rw [show BitVec.ofInt 64 992 = BitVec.ofNat 64 992 from rfl, show (480#64) = BitVec.ofNat 64 480 from rfl,
    addr_add, addr_add, show 512 * i + 992 = 512 * (i + 1) + 480 by omega]

variable [Host] {k : Nat} (hp : Placed code k) (h : R.Pre)
include hp h

/-- **A row of the loop with padding.** -/
theorem row_step (h1 : 1 ≤ R.p) {i : Nat} (hi : i < R.rows) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hd : R.Head i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + b12Offset) ∧ i + 1 < R.rows ∧ R.Head (i + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + b50Offset) ∧ R.Done st'.data)) st := by
  obtain ⟨S, c, hpa, hrun, hct, S', x, htail, hok⟩ := row_facts h1 p_le
  obtain ⟨⟨js, jf⟩, hpa', hjf⟩ := Option.map_eq_some_iff.mp hpa
  simp only at hjf
  subst hjf
  obtain ⟨cs, hx, hcx⟩ := execPath_of_part hrun
  have hc : c = condsB cs := (Exit.cond.inj hcx).1
  subst hc
  have hwf : (R.env i st.data).WF := wf_env h hi hd.mem.kept
  have hcs := condsB_eval (condTest_eval (fun j hj ↦ laneCond_eval h hd hj) hct)
  have hhead := pathAt_headD hpa'
  refine path_then hwf _ _ (linked_pathAt hp _ hpa') hx hcs (match_headS h hd) ?_ fun st1 hm1 hpc1 ↦ ?_
  · rw [hpc]
    cases js with
    | nil => cases hhead
    | cons j js => cases hhead; rfl
  simp only [tailOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hx2, hrax⟩, hrsi⟩, hrsp⟩, hkeep⟩, hrow⟩, hwr⟩ := hok
  subst hx2
  refine exec_at (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) htail hwf (fun l hl ↦ by cases hl) hpc1 hm1
    fun st2 hm2 hpc2 ↦ .done _ ?_
  have hkept : ∀ r ∈ keepP, reg st2.data r = reg st.data r := fun r hr ↦ hm2.regs r _ (hkeep r hr)
  have hsame := same_row hm2 hwf hwr
  have hmem := memInv_step h hi hm2 hwf hrow hwr hd.mem
  have hdf : st2.data.df = R.m0.df := hm2.df.trans hd.df
  have hF : reg st2.data .rsp = R.F := by
    rw [show reg st2.data .rsp = _ from hm2.regs .rsp _ hrsp]
    show (R.env i st.data).base 0 + BitVec.ofInt 64 0 = R.F
    rw [Env.base_ofMachine_eq, region_getElem? (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hC : (SBool.cmp .eq .W64 (.reg .rbp) (.bin .add .W64 (.reg .rax) (.lit 1))).eval (R.env i st.data) =
      decide (R.rows = i + 1) := by
    simp only [SBool.eval, Sym.eval]
    rw [show (R.env i st.data).regs .rbp = _ from hd.rbp, show (R.env i st.data).regs .rax = _ from hd.rax,
      add_one_ofNat, eval_eq_ofNat rows_lt (by have := rows_lt (R := R); omega)]
  simp only [PcOk, hC] at hpc2
  by_cases hlast : R.rows = i + 1
  · refine .inr ⟨?_, hF, hlast ▸ hmem, hdf⟩
    rw [hpc2]
    simp only [hlast, decide_true, ↓reduceIte]
    exact hp.label label_45_at
  · refine .inl ⟨?_, by omega, ?_⟩
    · rw [hpc2]
      simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc, b11_next]
    · refine ⟨?_, ?_, hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, frame_kept h hi hsame (by decide) hd.logStep,
        fun k' hk' hk8 ↦ ?_, hmem, hdf⟩
      · rw [show reg st2.data .rax = _ from hm2.regs .rax _ hrax]
        simp only [Sym.eval]
        rw [show (R.env i st.data).regs .rax = _ from hd.rax, add_one_ofNat]
      · rw [hkept .rbp (by simp [keepP]), hd.rbp]
      · rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ hrsi]
        show (R.env i st.data).base 1 + BitVec.ofInt 64 992 = _
        rw [Env.base_ofMachine_eq, region_getElem? (by decide)]
        exact rowAddr_succ i
      · rw [hkept .r10 (by simp [keepP]), hd.r10]
      · rw [hkept .rdx (by simp [keepP]), hd.rdx]
      · rw [hkept .r11 (by simp [keepP]), hd.r11]
      · rw [hkept .rcx (by simp [keepP]), hd.rcx]
      · rw [hkept .r15 (by simp [keepP]), hd.r15]
      · rw [hkept .r9 (by simp [keepP]), hd.r9]
      · have hl := hd.lanes k' hk' hk8
        match k', hk8 with
        | 0, _ => exact frame_kept h hi hsame (by decide) hl
        | 1, _ => exact frame_kept h hi hsame (by decide) hl
        | 2, _ => exact frame_kept h hi hsame (by decide) hl
        | 3, _ => exact frame_kept h hi hsame (by decide) hl
        | 4, _ => exact (hkept .rbx (by simp [keepP])).trans hl
        | 5, _ => exact (hkept .r14 (by simp [keepP])).trans hl
        | 6, _ => exact (hkept .r12 (by simp [keepP])).trans hl
        | 7, _ => exact (hkept .rdi (by simp [keepP])).trans hl

/-- **A row of the loop without padding.** -/
theorem rowU_step (hp0 : R.p = 0) {i : Nat} (hi : i < R.rows) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b49Offset)) (hd : R.HeadU i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + b49Offset) ∧ i + 1 < R.rows ∧ R.HeadU (i + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + b50Offset) ∧ R.Done st'.data)) st := by
  have hok := rowU_ok
  simp only [rowUOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hx2, hrcx⟩, hrsi⟩, hrsp⟩, hkeep⟩, hrow⟩, hwr⟩ := hok
  rw [← hp0] at hrow
  have hwf : (R.env i st.data).WF := wf_env h hi hd.mem.kept
  refine exec_at (b49_in_code.trans hp.1 (List.cons_ne_nil _ _)) rowU.run hwf
    (fun l hl ↦ by rw [hx2] at hl; cases hl) hpc (match_head0S h hp0 hd) fun st2 hm2 hpc2 ↦ .done _ ?_
  have hkept : ∀ r ∈ keepU, reg st2.data r = reg st.data r := fun r hr ↦ hm2.regs r _ (hkeep r hr)
  have hsame := same_row hm2 hwf hwr
  have hmem := memInv_step h hi hm2 hwf hrow hwr hd.mem
  have hdf : st2.data.df = R.m0.df := hm2.df.trans hd.df
  have hF : reg st2.data .rsp = R.F := by
    rw [show reg st2.data .rsp = _ from hm2.regs .rsp _ hrsp]
    show (R.env i st.data).base 0 + BitVec.ofInt 64 0 = R.F
    rw [Env.base_ofMachine_eq, region_getElem? (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hC : (SBool.not (.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval
      (R.env i st.data) = !decide (R.rows = i + 1) := by
    simp only [SBool.eval, Sym.eval]
    rw [show (R.env i st.data).regs .r8 = _ from hd.r8, show (R.env i st.data).regs .rcx = _ from hd.rcx,
      add_one_ofNat, eval_eq_ofNat rows_lt (by have := rows_lt (R := R); omega)]
  rw [hx2] at hpc2
  simp only [PcOk, hC] at hpc2
  by_cases hlast : R.rows = i + 1
  · refine .inr ⟨?_, hF, hlast ▸ hmem, hdf⟩
    rw [hpc2]
    simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_assoc, b49_next]
  · refine .inl ⟨?_, by omega, ?_⟩
    · rw [hpc2]
      simp only [hlast, decide_false, Bool.not_false, ↓reduceIte]
      exact hp.label label_44_at
    · refine ⟨?_, ?_, hF, ?_, frame_kept h hi hsame (by decide) hd.logStep, fun k' hk8 ↦ ?_, hmem, hdf⟩
      · rw [show reg st2.data .rcx = _ from hm2.regs .rcx _ hrcx]
        simp only [Sym.eval]
        rw [show (R.env i st.data).regs .rcx = _ from hd.rcx, add_one_ofNat]
      · rw [hkept .r8 (by simp [keepU]), hd.r8]
      · rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ hrsi]
        show (R.env i st.data).base 1 + BitVec.ofInt 64 992 = _
        rw [Env.base_ofMachine_eq, region_getElem? (by decide)]
        exact rowAddr_succ i
      · refine (hkept _ ?_).trans (hd.lanes k' hk8)
        match k', hk8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [keepU, regU]

end

end Run

end ProverX64V3Clmul.Ntt.Fill
