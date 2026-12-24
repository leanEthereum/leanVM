module

public import ProverX64V3Clmul.Ntt.Replicate.Task

/-!
# `replicate`'s task loop: to the return

- `tail_then`: `b4`, the next task's head, or after the last task the epilogue (`Fin`);
- `loop`: from a task's head, the tasks to the epilogue (`Sym.loop`, measure `hi - t`);
- `epilogue`: `b13` pops the pushed registers and returns, meeting `ReplPost`.
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0 ProverAsm.Runtime

namespace Run

variable {R : Run}

public section

variable [Host] (h : R.Pre) {k : Nat} (hp : Placed code k)
include h hp

omit [Host] h hp in
theorem hi_lt : R.hi < 2 ^ 64 := (reg R.m0 .rdx).isLt

omit h in
/-- **The loop's tail**: the next task's head, or the epilogue after the last. -/
theorem tail_then {t : Nat} {st : MachineState} (hn : R.Next t st.data) (hpc : st.pc = Host.addrOf (k + b4Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + b5Offset) ∧ t + 1 < R.hi ∧
      R.Head (t + 1) st'.data) ∨ (st'.pc = Host.addrOf (k + b13Offset) ∧ R.Fin st'.data)) st := by
  have hwf := Env.wf_nil st.data
  have hm : Match (Env.ofMachine st.data []) (init []) st.data :=
    match_ofMachine (regions := []) trivial trivial trivial trivial trivial
  refine exec_at (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) tail.run hwf
    (fun l hl ↦ by rw [tail_exit] at hl; cases hl) hpc hm fun st2 hm2 hpc2 ↦ .done _ ?_
  obtain ⟨hk, hmem⟩ := tail_keeps
  simp only [List.all_eq_true, beq_iff_eq] at hk
  have hkr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15, .rsp], reg st2.data r = reg st.data r :=
    fun r hr ↦ hm2.regs r _ (hk r hr)
  have hd2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq hwf hmem
  have hhi := hi_lt (R := R)
  have htl := hn.lt_hi
  have hr14 : reg st2.data .r14 = BitVec.ofNat 64 (t + 1) := (hm2.regs .r14 _ tail_r14).trans (by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r14 = _ from hn.r14, BitVec.ofNat_add])
  have hc : (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r14) (.lit 1))).eval
      (Env.ofMachine st.data []) = decide (R.hi = t + 1) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rbx = _ from hn.rbx, show st.data.regs.get64 .r14 = _ from hn.r14,
      show BinOp.apply .add .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) by
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add],
      eq_ofNat hhi (by omega)]
  rw [tail_exit] at hpc2
  simp only [PcOk, hc] at hpc2
  by_cases hlast : R.hi = t + 1
  · refine .inr ⟨?_, ?_, ?_, ?_, hm2.df.trans hn.df⟩
    · rw [hpc2]
      simp only [hlast, decide_true, ↓reduceIte]
      rw [hp.label label_10_at, label10]
    · rw [hkr .rsp (by simp)]; exact hn.rsp
    · rw [hd2]; exact hn.pushed
    · rw [hd2, hlast]; exact hn.mem
  · refine .inl ⟨?_, by omega, ⟨by have := hn.lo_le; omega, by omega, hr14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hm2.df.trans hn.df⟩⟩
    · rw [hpc2]
      simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc, b4_next]
    · rw [hkr .rbx (by simp)]; exact hn.rbx
    · rw [hkr .r15 (by simp)]; exact hn.r15
    · rw [hkr .r12 (by simp)]; exact hn.r12
    · rw [hkr .r13 (by simp)]; exact hn.r13
    · rw [hkr .rbp (by simp)]; exact hn.rbp
    · rw [hkr .rsp (by simp)]; exact hn.rsp
    · rw [hd2]; exact hn.pushed
    · rw [hd2]; exact hn.mem

/-- **The task loop**, from task `t`'s head to the epilogue. -/
theorem loop (hmc : MemcpySpec R.S) {t : Nat} {st : MachineState} (hd : R.Head t st.data)
    (hpc : st.pc = Host.addrOf (k + b5Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b13Offset) ∧ R.Fin st'.data) st :=
  Sym.loop (fun n s ↦ ∃ t, n = R.hi - t ∧ s.pc = Host.addrOf (k + b5Offset) ∧ R.Head t s.data)
    (fun _ s ⟨t, hn, hpc, hd⟩ ↦ (task_step h hp hmc hd hpc).bind fun s1 ⟨hpc1, hn1⟩ ↦
      (tail_then hp hn1 hpc1).mono fun s2 hs2 ↦ by
        rcases hs2 with ⟨hpc2, hlt, hd2⟩ | hfin
        · exact .inr ⟨_, by have := hd.lt_hi; omega, t + 1, rfl, hpc2, hd2⟩
        · exact .inl hfin)
    ⟨t, rfl, hpc, hd⟩

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
