module

public import X86.Cfg.PoolSegDWalks

/-!
# The dispatcher's segments: the spawn loop's calls and the lock

`seg_dCreate` (after `pthread_create`, to the attr's destroy), `seg_dSetStarted` (after `started`'s store, to the
first job store), `seg_dLockAcq` (after the lock's `cmpxchg`, to `started`'s load).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem wD65_ok : (writesWithin wD65.S0 (limD [(0, 8)]) && wD65.S0.reg .rsp == some (.ptr 0 0) &&
    keepsR wD65.S0 [.rbx, .r12, .r13, .r14, .r15] && wD65.S0.reg .rdi == some (.reg .r12) &&
    wD65.S0.reg .rbp == some (.lit 0)) = true := by decide +kernel

theorem wD87_ok : (writesWithin wD87.S0 (limD []) && wD87.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD87.S0 [.r14, .r15] && wD87.S0.reg .rbx == some (.load 0 24 8) &&
    wD87.S0.reg .r13 == some (.load 0 16 8)) = true := by decide +kernel

theorem wD32_ok : (writesWithin wD32.S1 (limD []) && wD32.S1.reg .rsp == some (.ptr 0 8) &&
    keepsR wD32.S1 [.rbx, .r13, .r14, .r15]) = true := by decide +kernel

variable [Host]

theorem seg_dCreate {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd) (k : Nat) (s : MachineState)
    (hpc : s.pc = dA c.toEnv 65) (hB : DBase c 0 1 s) (hsp : dSpawn c (k + 1) s) (hax : rq s .rax = 0#64)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (.spawn k) 67, dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD65_ok with hw hrsp hk hdi hbp
  refine dseg h hp hpc hmap hB.rsp0 (L := [(.rax, 0)]) (by simpa using hax) (dA c.toEnv 68).toBitVec wD65
    ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc', hret⟩ hfs ↦ .done _ ?_, trivial⟩
  have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
  refine .inr (.inl ⟨rfl, ⟨hpc', hret⟩, DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inr rfl) hrsp,
    dSpawn.leaf h hsp hm hk hf (by decide), ?_, rq_lit hm hbp⟩)
  rw [rq_reg hm hdi]
  exact hsp.2.1

theorem seg_dSetStarted {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd) (s : MachineState)
    (hpc : s.pc = dA c.toEnv 87) (hB : DBase c 0 1 s) (hsp : dSpawn c 0 s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .publish 90, dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD87_ok with hw hrsp hk hbx h13
  refine dseg h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD87 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
  refine ⟨DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp, ⟨?_, ?_, ?_, ?_⟩,
    .inr (.inl ⟨by decide, hpc'⟩)⟩
  · rw [rq_load hmap hm hbx (by omega), ← dB_fr h (o := 16) (by omega)]
    exact word_of_mq hsp.2.2.2.2.1
  · rw [rq_load hmap hm h13 (by omega), ← dB_fr h (o := 8) (by omega)]
    exact word_of_mq hsp.2.2.2.1
  · rw [rq_keep hm hk (by simp)]; exact hsp.2.2.2.2.2.1
  · rw [rq_keep hm hk (by simp)]; exact hsp.2.2.2.2.2.2

theorem seg_dLockAcq {c : Ctx} (hc : CtxOk c) (hT : 0 < c.T) (hp : Placed code c.kd) (st : Bool)
    (s : MachineState) (hpc : s.pc = dA c.toEnv 32) (hB : DBase c 0 1 s) (hj : dJob c false s)
    (hzf : s.data.status.zf = true) (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if st then .publish else .spawn (c.T - 1)) 34, dW c,
      fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD32_ok with hw hrsp hk
  refine dseg h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD32 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcs, _⟩ _ ↦ ?_, fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  · simp [CondsOk, AllOf, SBool.eval, dEnv, Env.ofMachine, hzf] at hcs
  · have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
    have hB' := DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp
    have hj' := dJob.leaf hj hm hk
    cases st
    · exact .inl ⟨rfl, by omega, hpc', hB', hj'⟩
    · exact ⟨hB', hj', .inl ⟨rfl, hpc'⟩⟩

end

end X86.Conc.Rel
