module

public import X86.Cfg.PoolSegW13

/-!
# The workers' segments: the counter, first load

`wCtr43`: from the first load of `counter` in the pickup (directive 44), where `rbp` is `T`: the shift, the division.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wW44_ok0 : (keepsR wW44.S0 [.rsp, .rbx, .r15] && wW44.S0.mem == []) = true := by decide +kernel

theorem wW44_ok1 : (keepsR wW44.S1 [.rsp, .rbx, .r15, .r12, .r13, .r14] && wW44.S1.mem == [] &&
    wW44.S1.reg .rbp == some (.bin .shl .W64 (.reg .rbp) (.lit 2)) &&
    wW44.S1.reg .rcx == some (.bin .sub .W64 (.reg .r13) (.reg .rax)) &&
    wW44.S1.reg .rax == some (.un .trunc .W32 (.bin .sub .W64 (.reg .r13) (.reg .rax))) &&
    wW44.S1.reg .rdx == some (.lit 0)) = true := by decide +kernel

theorem wW44_ok2 : (keepsR wW44.S2 [.rsp, .rbx, .r15, .r12, .r13, .r14] && wW44.S2.mem == [] &&
    wW44.S2.reg .rbp == some (.bin .shl .W64 (.reg .rbp) (.lit 2)) &&
    wW44.S2.reg .rcx == some (.bin .sub .W64 (.reg .r13) (.reg .rax)) &&
    wW44.S2.reg .rax == some (.bin .sub .W64 (.reg .r13) (.reg .rax)) &&
    wW44.S2.reg .rdx == some (.lit 0)) = true := by decide +kernel

theorem shl4 {T : Nat} (h : T ≤ 2 ^ 32) :
    BitVec.ofNat 64 T * BitVec.ofNat 64 (2 ^ (2 % 64)) = BitVec.ofNat 64 (4 * T) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show 2 ^ (2 % 64) % 2 ^ 64 = 4 by decide +kernel,
    Nat.mod_eq_of_lt (show T < 2 ^ 64 by omega)]
  omega

variable [XHost]

theorem wCtr43 {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (hT0 : 0 < c.T) {d : WkD} {seen ctr : Nat}
    (hctr : ctr < 2 ^ 64) {s : MachineState} (hpc : s.pc = wA c.toEnv 44) (hB : WBase d seen 0 s)
    (hD : wDrain c false s) (hax : rq s .rax = BitVec.ofNat 64 ctr) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) (wGoal c d seen
      (if c.F.n ≤ ctr then .fin else .claim (batch (c.F.n - ctr) (4 * c.T)))
      (if c.F.n ≤ ctr then 94 else 76)) s := by
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  have hn64 := hc.nT
  have hT32 := hc.T32
  have hr13 : rq s .r13 = BitVec.ofNat 64 c.F.n := hD.2.2.1
  have hbp : s.data.regs.get64 .rbp = BitVec.ofNat 64 c.T := hD.2.2.2
  ok_split wW44_ok0 with hk0 hm0
  ok_split wW44_ok1 with hk1 hm1 hbp1 hcx1 hax1 hdx1
  ok_split wW44_ok2 with hk2 hm2 hbp2 hcx2 hax2 hdx2
  refine wsegP (reg := false) hs hp hpc nofun nofun hB.rsp hB.fs (L := []) (by simp) 0 wW44
    ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_,
      fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult] at hcs
    have hnle : c.F.n ≤ ctr := by
      simp only [rq] at hax hr13
      rw [hax, hr13] at hcs
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt (by omega : c.F.n < 2 ^ 64),
        Bool.not_eq_true', decide_eq_false_iff_not] at hcs
      omega
    simp only [hnle, ite_true]
    exact ⟨hpc', WBase.leaf0 hB hm hfs (by simp [keepsR] at hk0 ⊢; simp_all) hm0⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult,
      X86.Auto.cmp_eq, beq_iff_eq] at hcs
    obtain ⟨hc3, -, hc1⟩ := hcs
    simp only [rq] at hax hr13
    have hlt : ctr < c.F.n := by
      rw [hax, hr13] at hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt (by omega : c.F.n < 2 ^ 64),
        Bool.not_eq_false', decide_eq_true_eq] at hc1
      exact hc1
    have hnle : ¬ c.F.n ≤ ctr := by omega
    simp only [hnle, ite_false]
    have hn32 : c.F.n - ctr < 2 ^ 32 ∧ 4 * c.T < 2 ^ 32 := by
      rw [hax, hr13, hbp] at hc3
      simp only [X86.Auto.ap_sub, ap_or64, X86.Auto.ap_shl, shl4 hT32, sub_ofNat hlt (by omega)] at hc3
      have h3 := congrArg BitVec.toNat hc3
      rw [ap_shr32, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h3
      exact or_lt _ _ (by simpa using h3)
    have hB1 := WBase.leaf0 hB hm hfs (by simp [keepsR] at hk1 ⊢; simp_all) hm1
    have hcx := hm.regs .rcx _ hcx1
    have hax2 := hm.regs .rax _ hax1
    have hbq := hm.regs .rbp _ hbp1
    simp only [Sym.eval, wEnv, Env.ofMachine, X86.Auto.ap_sub, trunc32, hax, hr13, sub_ofNat hlt (by omega)] at hcx hax2
    simp only [Sym.eval, wEnv, Env.ofMachine, X86.Auto.ap_shl, hbp, shl4 hT32] at hbq
    refine wDiv32 hc hp hpc' hB1 ⟨(rqw_keep hm hk1 (by simp)).trans hD.1, (rqw_keep hm hk1 (by simp)).trans hD.2.1,
      (rqw_keep hm hk1 (by simp)).trans hD.2.2.1, hbq⟩ (by omega) hn32.1
      hn32.2 hcx ?_ (rqw_lit hm hdx1)
    show st'.data.regs.get64 .rax = _
    have : (c.F.n - ctr) % 2 ^ 64 % 2 ^ 32 = c.F.n - ctr := by omega
    rw [hax2, BitVec.toNat_ofNat, this]
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult,
      X86.Auto.cmp_eq] at hcs
    obtain ⟨-, -, hc1⟩ := hcs
    simp only [rq] at hax hr13
    have hlt : ctr < c.F.n := by
      rw [hax, hr13] at hc1
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr, Nat.mod_eq_of_lt (by omega : c.F.n < 2 ^ 64),
        Bool.not_eq_false', decide_eq_true_eq] at hc1
      exact hc1
    have hnle : ¬ c.F.n ≤ ctr := by omega
    simp only [hnle, ite_false]
    have hB1 := WBase.leaf0 hB hm hfs (by simp [keepsR] at hk2 ⊢; simp_all) hm2
    have hcx := hm.regs .rcx _ hcx2
    have hax2 := hm.regs .rax _ hax2
    have hbq := hm.regs .rbp _ hbp2
    simp only [Sym.eval, wEnv, Env.ofMachine, X86.Auto.ap_sub, hax, hr13, sub_ofNat hlt (by omega)] at hcx hax2
    simp only [Sym.eval, wEnv, Env.ofMachine, X86.Auto.ap_shl, hbp, shl4 hT32] at hbq
    exact wDiv64 hc hp hpc' hB1 ⟨(rqw_keep hm hk2 (by simp)).trans hD.1, (rqw_keep hm hk2 (by simp)).trans hD.2.1,
      (rqw_keep hm hk2 (by simp)).trans hD.2.2.1, hbq⟩ (by omega) (by omega) hcx hax2 (rqw_lit hm hdx2)
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_eq] at hcs
    obtain ⟨h4, -⟩ := hcs
    exfalso
    simp only [hbp, X86.Auto.ap_shl, shl4 hT32] at h4
    simp only [Bool.not_eq_false', BinOp.apply, low, ext, BitVec.and_self, beq_iff_eq] at h4
    have := congrArg BitVec.toNat h4
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, Nat.zero_mod] at this
    omega

end

end X86.Conc.Rel
