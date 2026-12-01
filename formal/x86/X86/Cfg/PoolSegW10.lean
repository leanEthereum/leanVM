module

public import X86.Cfg.PoolSegW9
public import X86.Cfg.PoolRelWkCtr

/-!
# The workers' segments: the batch after a 64-bit division

`wPost64`: from `divq`'s successor (directive 68) to the claim's `xadd` (76).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

variable [XHost]

theorem wPost64 {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) {d : WkD} {seen rem : Nat} {s : MachineState}
    (hpc : s.pc = wA c.toEnv 68) (hB : WBase d seen 0 s) (hD : wDrain c true s) (hf : 0 < 4 * c.T)
    (hr : rem < 2 ^ 64) (hcx : rq s .rcx = BitVec.ofNat 64 rem)
    (hax : rq s .rax = BitVec.ofNat 64 (rem / (4 * c.T))) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d))
      (wGoal c d seen (.claim (batch rem (4 * c.T))) 76) s := by
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  have hT : 4 * c.T < 2 ^ 64 := by have := hc.T32; omega
  ok_split wW68_ok0 with hk0 hm0 hax0 hsi0
  ok_split wW68_ok1 with hk1 hm1 hax1 hsi1
  have hD' := hD
  simp only [wDrain, ite_true] at hD'
  refine wsegP (reg := false) hs hp hpc nofun nofun hB.rsp hB.fs (L := []) (by simp) 0 wW68
    ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult] at hcs
    have hq : rem / (4 * c.T) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr
    have hlt : rem / (4 * c.T) < 4096 := by
      have h := hax
      simp only [rq] at h hcs
      rw [h] at hcs
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using hcs
    have hv := cmovaE_val hT hr (.reg .rax) (BitVec.ofNat 64 (rem / (4 * c.T))) (wEnv d false s 0) hD'.2.2.2 hcx
      hB.r15 hax
    have hr15 := (hm.regs .rax _ hax0).trans hv
    refine ⟨hpc', WBase.leaf0 hB hm hfs (by simp [keepsR] at hk0 ⊢; simp_all) hm0,
      ⟨(rqw_keep hm hk0 (by simp)).trans hD'.1, (rqw_keep hm hk0 (by simp)).trans hD'.2.1,
        (rqw_keep hm hk0 (by simp)).trans hD'.2.2.1, (rqw_keep hm hk0 (by simp)).trans hD'.2.2.2⟩, ?_, ?_⟩
    all_goals
      first
        | (refine (hm.regs .rsi _ hsi0).trans (hv.trans ?_))
        | (refine hr15.trans ?_)
    all_goals
      unfold batch
      by_cases h : 4 * c.T > rem <;> simp [h, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, wEnv, Env.ofMachine, X86.Auto.cmp_ult] at hcs
    have hq : rem / (4 * c.T) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hr
    have hlt : 4096 ≤ rem / (4 * c.T) := by
      have h := hax
      simp only [rq] at h hcs
      rw [h] at hcs
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using hcs
    have hv := cmovaE_val hT hr (.lit 4096) (BitVec.ofNat 64 4096) (wEnv d false s 0) hD'.2.2.2 hcx hB.r15 rfl
    have hr15 := (hm.regs .rax _ hax1).trans hv
    refine ⟨hpc', WBase.leaf0 hB hm hfs (by simp [keepsR] at hk1 ⊢; simp_all) hm1,
      ⟨(rqw_keep hm hk1 (by simp)).trans hD'.1, (rqw_keep hm hk1 (by simp)).trans hD'.2.1,
        (rqw_keep hm hk1 (by simp)).trans hD'.2.2.1, (rqw_keep hm hk1 (by simp)).trans hD'.2.2.2⟩, ?_, ?_⟩
    all_goals
      first
        | (refine (hm.regs .rsi _ hsi1).trans (hv.trans ?_))
        | (refine hr15.trans ?_)
    all_goals
      unfold batch
      by_cases h : 4 * c.T > rem <;> simp [h, Nat.min_eq_right hlt]

end

end X86.Conc.Rel
