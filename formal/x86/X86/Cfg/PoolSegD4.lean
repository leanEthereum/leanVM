module

public import X86.Cfg.PoolSegD3

/-!
# The dispatcher's segments: the inline test, the claim, the spin

`seg_dEntry` (after `NUM_THREADS`' load, 15: the inline test, to the inline task, `n = 0`'s clear, or the lock),
`seg_dClaim` (after the claim's `xadd`, 143, to the task's call or the wait for the workers), `seg_dSpin` (after
`running`'s spin load, 163, `pause`, to the next spin or the check).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem wD143_ok : (writesWithin wD143.S0 (limD []) && wD143.S0.reg .rsp == some (.ptr 0 8) &&
    wD143.S0.reg .rax == some (.lit 4096) &&
    writesWithin wD143.S1 (limD []) && wD143.S1.reg .rsp == some (.ptr 0 8) &&
    keepsR wD143.S1 [.rbx, .r13, .r14, .r15, .rsi] && wD143.S1.reg .r12 == some (.lit 1) &&
    wD143.S1.reg .rdi == some (.reg .r13) &&
    wD143.S1.reg .rdx == some (.bin .add .W64 (.reg .rsi) (.reg .rax)) &&
    writesWithin wD143.S2 (limD []) && wD143.S2.reg .rsp == some (.ptr 0 8) &&
    keepsR wD143.S2 [.rbx, .r13, .r14, .r15, .rsi] && wD143.S2.reg .r12 == some (.lit 1) &&
    wD143.S2.reg .rdi == some (.reg .r13) &&
    wD143.S2.reg .rdx == some (.reg .r14)) = true := by decide +kernel

theorem wD163_ok : (writesWithin wD163.S0 (limD []) && wD163.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD163.S0 [.rax]) = true := by decide +kernel

theorem wD166_ok : (writesWithin wD166.S0 (limD []) && wD166.S0.reg .rsp == some (.ptr 0 8) &&
    wD166.S0.reg .rax == some (.bin .sub .W32 (.reg .rax) (.lit 1))) = true := by decide +kernel

theorem dcode120 : code.drop 120 = .instr (.regular .W64 .W64 (.call (.reg (.low .rbx .W64)))) :: code.drop 121 :=
  by rfl

theorem dcode165 : code.drop 165 = .instr (.regular .W64 .W64 .pause) :: code.drop 166 := by rfl

/-- The inline test's branch condition (`setb`, `setb`, `orb`, `je`). -/
theorem inl_eval [Labels] {env : Sym.Env} {n T : Nat} (hn : n < 2 ^ 64) (hT : T < 2 ^ 64)
    (hdi : env.regs .rdi = BitVec.ofNat 64 n) (h15 : env.regs .r15 = BitVec.ofNat 64 T) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite (.cmp .ult .W64 (.reg .rdi) (.lit 2))
      (.lit 1) (.lit 0))) (.bin .merge .W8 (.reg .rax) (.ite (.cmp .ult .W64 (.reg .r15) (.lit 2)) (.lit 1)
      (.lit 0)))) (.lit 0)).eval env = decide (¬ n < 2 ∧ ¬ T < 2) := by
  simp only [SBool.eval, Sym.eval, hdi, h15, X86.Auto.cmp_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hT]
  rw [X86.Auto.setcc_or_zeroP]
  simp only [decide_eq_true_eq, show (2 : Nat) % 2 ^ 64 = 2 from rfl]

/-- `testq %r14, %r14`'s zero flag. -/
theorem r14z_eval [Labels] {env : Sym.Env} {n : Nat} (hn : n < 2 ^ 64) (h14 : env.regs .r14 = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval env = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, h14, X86.Auto.and_self64, X86.Auto.cmp_eq]
  by_cases h : n = 0
  · subst h; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
    exact h (by simpa using this)

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

theorem seg_dEntry (s : MachineState) (hpc : s.pc = dA c.toEnv 15) (hB : DBase c 0 1 s)
    (hbx : rq s .rbx = c.F.fn.toBitVec) (h13 : rq s .r13 = c.F.data) (h14 : rq s .r14 = BitVec.ofNat 64 c.F.n)
    (hdi : rq s .rdi = BitVec.ofNat 64 c.F.n) (h15 : rq s .r15 = BitVec.ofNat 64 c.T)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if c.T ≤ 1 ∨ c.F.n ≤ 1 then .inlineTask else .lockAcq)
      (if c.T ≤ 1 ∨ c.F.n ≤ 1 then (if c.F.n = 0 then 197 else 26) else 31), dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hnT := hc.nT
  have hT32 := hc.T32
  have hn : c.F.n < 2 ^ 64 := by omega
  have hT : c.T < 2 ^ 64 := by omega
  ok_split wD15_ok with hw0 hrsp0 hk0 hcx0 hax0 hw1 hrsp1 hw2 hrsp2 hk2 hdi2 hsi2 hdx2
  have hwf := dEnv_wf h hmap 0
  refine ev_lstep (dsegP h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD15 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_,
      fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩)
  · simp only [CondsOk, AllOf, and_true, inl_eval (env := dEnv c s 0) hn hT hdi h15, decide_eq_true_eq] at hcs
    have hc' : ¬ (c.T ≤ 1 ∨ c.F.n ≤ 1) := by omega
    simp only [hc', ite_false]
    have hf := dframe h hm hwf (by decide) hw0
    refine ⟨hpc', DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp0, ⟨?_, ?_, ?_, ?_⟩,
      rq_lit hm hcx0, rq_lit hm hax0⟩
    · rw [rq_keep hm hk0 (by simp)]; exact hbx
    · rw [rq_keep hm hk0 (by simp)]; exact h13
    · rw [rq_keep hm hk0 (by simp)]; exact h14
    · rw [rq_keep hm hk0 (by simp)]; exact h15
  · simp only [CondsOk, AllOf, and_true, inl_eval (env := dEnv c s 0) hn hT hdi h15,
      r14z_eval (env := dEnv c s 0) hn h14, decide_eq_true_eq, decide_eq_false_iff_not] at hcs
    obtain ⟨hn0, -⟩ := hcs
    have hc' : c.T ≤ 1 ∨ c.F.n ≤ 1 := by omega
    simp only [hc', ite_true]
    simp only [hn0, ite_true]
    have hf := dframe h hm hwf (by decide) hw1
    exact .done _ ⟨by simpa [hn0] using DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp1,
      .inl ⟨hn0, hpc'⟩⟩
  · simp only [CondsOk, AllOf, and_true, inl_eval (env := dEnv c s 0) hn hT hdi h15,
      r14z_eval (env := dEnv c s 0) hn h14, decide_eq_false_iff_not] at hcs
    obtain ⟨hn0, hi⟩ := hcs
    have hc' : c.T ≤ 1 ∨ c.F.n ≤ 1 := by omega
    simp only [hc', ite_true]
    simp only [hn0, ite_false]
    have hf := dframe h hm hwf (by decide) hw2
    have hB' := DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp2
    obtain ⟨m1, pc1⟩ := st'
    simp only [Stop.Ok] at hpc'
    subst hpc'
    refine .step _ _ (dcallR hc hp dcode26 (by omega) hB' fun i hi ↦ hm.kept hwf _ (hmap i hi)) ?_
    rintro _ rfl
    refine .done _ ⟨by simpa [hn0] using DBase.push h hc.winIT hB' (c.kd + 26), .inr ⟨by omega, ?_, pushedR_ret _ _,
      ?_, ?_, ?_⟩⟩
    · show Int64.ofBitVec (m1.regs.get64 .rbx) = _
      rw [show m1.regs.get64 .rbx = c.F.fn.toBitVec from (rq_keep hm hk2 (by simp)).trans hbx]
      exact Int64.ofBitVec_toBitVec _
    · exact (pushedR_reg _ _ (by decide)).trans ((rq_reg hm hdi2).trans h13)
    · exact (pushedR_reg _ _ (by decide)).trans (rq_lit hm hsi2)
    · exact (pushedR_reg _ _ (by decide)).trans ((rq_reg hm hdx2).trans h14)

end

end

end X86.Conc.Rel
