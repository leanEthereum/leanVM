module

public import X86.Cfg.PoolSegW6

/-!
# The workers' segments: the claim

`seg_wClaim` (after the claim's `xadd`, to the task's entry or `fin`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wW77_ok0 : (keepsR wW77.S0 [.rsp, .rbx, .r15] && wW77.S0.mem == []) = true := by decide +kernel

theorem wW77_ok1 : (keepsR wW77.S1 [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp, .rsi] && wW77.S1.mem == [] &&
    wW77.S1.reg .rdi == some (.reg .r14) &&
    wW77.S1.reg .rdx == some (.bin .add .W64 (.reg .rsi) (.reg .rax))) = true := by decide +kernel

theorem wW77_ok2 : (keepsR wW77.S2 [.rsp, .rbx, .r15, .r12, .r13, .r14, .rbp, .rsi] && wW77.S2.mem == [] &&
    wW77.S2.reg .rdi == some (.reg .r14) && wW77.S2.reg .rdx == some (.reg .r13)) = true := by decide +kernel

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

variable [Host]

theorem seg_wClaim {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk) (ctr b : Nat)
    (s : MachineState) (_ : wFr c.toEnv d s) (hpc : s.pc = wA c.toEnv 77) (hW : WBase d (seenOf pub w) 0 s)
    (hD : wDrain c true s) (hsi : rq s .rsi = BitVec.ofNat 64 ctr) (hax : rq s .rax = BitVec.ofNat 64 b)
    (hb : 1 ≤ b) (hcb : ctr + b < 2 ^ 64) (hmap : Mapped s.data.dmem (d.sp - 80#64) 8)
    (_hnw : NoWrap (d.sp - 80#64) 8) (hit : ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs)) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if c.F.n ≤ ctr then .fin else .task ctr (min (ctr + b) c.F.n))
      (if c.F.n ≤ ctr then 94 else 54), wW c.toEnv d, wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  have hn64 := hc.nT
  ok_split wW77_ok0 with hk0 hm0
  ok_split wW77_ok1 with hk1 hm1 hdi1 hdx1
  ok_split wW77_ok2 with hk2 hm2 hdi2 hdx2
  have hr13 : rq s .r13 = BitVec.ofNat 64 c.F.n := hD.2.2.1
  refine ev_lstep (wsegP (reg := false) hs hp hpc nofun nofun hW.rsp hW.fs (L := []) (by simp) 0 wW77
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_,
      fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ ?_, trivial⟩)
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult] at hcs
    have hnle : c.F.n ≤ ctr := by
      simp only [rq] at hsi hr13
      rw [hsi, hr13] at hcs
      simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at hcs
      omega
    simp only [hnle, ite_true]
    exact ⟨hpc', WBase.leaf0 hW hm hfs (by simp [keepsR] at hk0 ⊢; simp_all) hm0⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult] at hcs
    have hB := WBase.leaf0 hW hm hfs (by simp [keepsR] at hk1 ⊢; simp_all) hm1
    simp only [rq] at hsi hr13 hax
    have hc1 := hcs.1
    have hc2 := hcs.2
    simp only [add64, hsi, hax, hr13, BitVec.toNat_ofNat, BitVec.toNat_add, decide_eq_true_eq] at hc1
    simp only [hsi, hr13, BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq] at hc2
    have hd : st'.data.dmem = s.data.dmem := Match.dmem_eq hm
      (wEnv_wf (reg := false) (fun h ↦ nomatch h) (fun h ↦ nomatch h) 0) (by assumption)
    obtain ⟨m1, pc1⟩ := st'
    simp only [Stop.Ok] at hpc'
    have hnle : ¬ c.F.n ≤ ctr := by omega
    have hmin : min (ctr + b) c.F.n = ctr + b := by omega
    simp only [hnle, ite_false, hmin]
    have hdx := hm.regs .rdx _ hdx1
    simp only [Sym.eval, wEnv, Env.ofMachine, add64, hsi, hax] at hdx
    refine wTask hc hp hpc' hB ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ (hd ▸ hmap) hit
    · exact (rqw_keep hm hk1 (by simp)).trans hD.1
    · exact (rqw_keep hm hk1 (by simp)).trans hD.2.1
    · exact (rqw_keep hm hk1 (by simp)).trans hD.2.2.1
    · exact (rqw_keep hm hk1 (by simp)).trans hD.2.2.2
    · exact (rqw_reg hm hdi1).trans hD.2.1
    · exact (rqw_keep hm hk1 (by simp)).trans hsi
    · simp only [rq] at hdx ⊢
      rw [hdx, BitVec.ofNat_add]
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult] at hcs
    have hB := WBase.leaf0 hW hm hfs (by simp [keepsR] at hk2 ⊢; simp_all) hm2
    simp only [rq] at hsi hr13 hax
    have hc1 := hcs.1
    have hc2 := hcs.2
    simp only [add64, hsi, hax, hr13, BitVec.toNat_ofNat, BitVec.toNat_add, decide_eq_false_iff_not]
      at hc1
    simp only [hsi, hr13, BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq] at hc2
    have hd : st'.data.dmem = s.data.dmem := Match.dmem_eq hm
      (wEnv_wf (reg := false) (fun h ↦ nomatch h) (fun h ↦ nomatch h) 0) (by assumption)
    obtain ⟨m1, pc1⟩ := st'
    simp only [Stop.Ok] at hpc'
    have hnle : ¬ c.F.n ≤ ctr := by omega
    have hmin : min (ctr + b) c.F.n = c.F.n := by omega
    simp only [hnle, ite_false, hmin]
    refine wTask hc hp hpc' hB ⟨?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ (hd ▸ hmap) hit
    · exact (rqw_keep hm hk2 (by simp)).trans hD.1
    · exact (rqw_keep hm hk2 (by simp)).trans hD.2.1
    · exact (rqw_keep hm hk2 (by simp)).trans hD.2.2.1
    · exact (rqw_keep hm hk2 (by simp)).trans hD.2.2.2
    · exact (rqw_reg hm hdi2).trans hD.2.1
    · exact (rqw_keep hm hk2 (by simp)).trans hsi
    · exact (rqw_reg hm hdx2).trans hD.2.2.1

end

end X86.Conc.Rel
