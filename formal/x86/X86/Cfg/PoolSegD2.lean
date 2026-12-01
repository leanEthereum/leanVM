module

public import X86.Cfg.PoolSegDWalks
public import X86.Cfg.PoolSegHand

/-!
# The dispatcher's segments: the publication, the wake, the wait for the workers, the release

`seg_dPubStore`, `seg_dWakeCheck`, `seg_dWake`, `seg_dCheck`, `seg_dWait`, `seg_dPanic`.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Conc.SitesW X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem wD107_ok : (writesWithin wD107.S0 (limD []) && wD107.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD107.S0 [.rbx, .r13, .r14, .r15]) = true := by decide +kernel

theorem wD177_ok : (writesWithin wD177.S0 (limD []) && wD177.S0.reg .rsp == some (.ptr 0 8)) = true := by
  decide +kernel

theorem wD183_ok : (writesWithin wD183.S0 (limD []) && wD183.S0.reg .rsp == some (.ptr 0 8) &&
    wD183.S0.reg .rax == some (.lit 0) && wD183.S0.reg .rbx == some (.lit 0)) = true := by decide +kernel

theorem wD95_ok : (writesWithin wD95.S0 (limD []) && wD95.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD95.S0 [.rbx, .r13, .r14, .r15] &&
    wD95.S0.reg .rax == some (.un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 18446744073709551615)))) = true := by
  decide +kernel

theorem wD99_ok : (writesWithin wD99.S0 (limD []) && wD99.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD99.S0 [.rbx, .r13, .r14, .r15] &&
    writesWithin wD99.S1 (limD [(0, 8)]) && wD99.S1.reg .rsp == some (.ptr 0 0) &&
    keepsR wD99.S1 [.rbx, .r13, .r14, .r15] && wD99.S1.reg .rdi == some (.lit 202) &&
    wD99.S1.reg .rsi == some (.un .trunc .W32 (.bin .add .W64 (.label poolL) (.lit 52))) &&
    wD99.S1.reg .rdx == some (.lit 129) && wD99.S1.reg .rcx == some (.lit 2147483647)) = true := by
  decide +kernel

theorem wD179_ok : (writesWithin wD179.S0 (limD [(0, 8)]) && wD179.S0.reg .rsp == some (.ptr 0 0) &&
    keepsR wD179.S0 [.rcx] && wD179.S0.reg .rdi == some (.lit 202) &&
    wD179.S0.reg .rsi == some (.un .trunc .W32 (.bin .add .W64 (.label poolL) (.lit 60))) &&
    wD179.S0.reg .rdx == some (.lit 128) && wD179.S0.reg .r8 == some (.lit 0) &&
    writesWithin wD179.S1 (limD []) && wD179.S1.reg .rsp == some (.ptr 0 8) &&
    wD179.S1.reg .rbx == some (.lit 0)) = true := by decide +kernel

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

theorem seg_dWake (s : MachineState) (hpc : s.pc = dA c.toEnv 107) (hB : DBase c 0 1 s) (hj : dJob c false s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .observe 108, dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD107_ok with hw hrsp hk
  refine dseg h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD107 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
  exact ⟨DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp, .inl ⟨rfl, hpc', dJob.leaf hj hm hk⟩⟩

theorem seg_dWait (s : MachineState) (hpc : s.pc = dA c.toEnv 177) (hB : DBase c 0 1 s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .checkR 178, dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD177_ok with hw hrsp
  refine dseg h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD177 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
  exact ⟨hpc', DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp⟩

theorem seg_dPanic (s : MachineState) (hpc : s.pc = dA c.toEnv 183) (hB : DBase c 0 1 s) (hbx : rq s .rbx = 0#64)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .release 184, dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD183_ok with hw hrsp hax hbx'
  refine dseg h hp hpc hmap hB.rsp0 (L := [(.rbx, 0)]) (by simpa using hbx) 0 wD183 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
  exact ⟨DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp,
    .inr ⟨rfl, hpc', rq_lit hm hax, rq_lit hm hbx'⟩⟩

theorem seg_dPubStore (hT : 0 < c.T) (q q' : Nat) (hq : (q = 90 ∧ q' = 91) ∨ (q = 91 ∧ q' = 92) ∨
      (q = 92 ∧ q' = 93) ∨ (q = 93 ∧ q' = 94) ∨ (q = 94 ∧ q' = 96) ∨ (q = 96 ∧ q' = 97))
    (s : MachineState) (hpc : s.pc = dA c.toEnv (q + 1)) (hB : DBase c 0 1 s) (hj : dJob c false s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .publish q', dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hT32 := hc.T32
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .done _ ⟨hB, hj, .inr (.inl ⟨by decide, hpc⟩)⟩
  · exact .done _ ⟨hB, hj, .inr (.inl ⟨by decide, hpc⟩)⟩
  · exact .done _ ⟨hB, hj, .inr (.inl ⟨by decide, hpc⟩)⟩
  · exact .done _ ⟨hB, hj, .inr (.inl ⟨by decide, hpc⟩)⟩
  · ok_split wD95_ok with hw hrsp hk hax
    refine dseg h hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD95 ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
    have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
    refine ⟨DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp, dJob.leaf hj hm hk,
      .inr (.inr ⟨rfl, hpc', ?_⟩)⟩
    refine (hm.regs .rax _ hax).trans ?_
    show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (rq s .r15) (BitVec.ofNat 64 18446744073709551615)) = _
    rw [hj.2.2.2]
    simp only [Bool.false_eq_true, ite_false]
    exact lea_dec32 hT hT32
  · exact .done _ ⟨hB, hj, .inr (.inl ⟨by decide, hpc⟩)⟩

theorem seg_dWakeCheck (hi : SegImg) (sl : Nat) (hsl : sl < 2 ^ 32) (s : MachineState)
    (hpc : s.pc = dA c.toEnv 99) (hB : DBase c 0 1 s) (hj : dJob c false s) (hax : rq s .rax = BitVec.ofNat 64 sl)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if sl = 0 then .observe else .wakeP)
      (if sl = 0 then 108 else 106), dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD99_ok with hw hrsp hk hw1 hrsp1 hk1 hdi hsi hdx hcx
  refine dseg h hp hpc hmap hB.rsp0 (L := []) (by simp) (dA c.toEnv 107).toBitVec wD99 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc', hret⟩ hfs ↦ .done _ ?_, trivial⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp_and32_zero, dEnv, Env.ofMachine] at hcs
    have hax' : (s.data.regs.get64 .rax).toNat = sl := by
      rw [show s.data.regs.get64 .rax = BitVec.ofNat 64 sl from hax, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    rw [hax'] at hcs
    have hs0 : sl = 0 := by simpa [Nat.mod_eq_of_lt hsl] using hcs
    have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
    simp only [hs0, ite_true]
    exact ⟨DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp, .inl ⟨rfl, hpc', dJob.leaf hj hm hk⟩⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp_and32_zero, dEnv, Env.ofMachine] at hcs
    have hax' : (s.data.regs.get64 .rax).toNat = sl := by
      rw [show s.data.regs.get64 .rax = BitVec.ofNat 64 sl from hax, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    rw [hax'] at hcs
    have hs0 : sl ≠ 0 := by simpa [Nat.mod_eq_of_lt hsl] using hcs
    have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw1
    simp only [hs0, ite_false]
    refine ⟨⟨hpc', hret⟩, DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inr rfl) hrsp1, dJob.leaf hj hm hk1,
      rq_lit hm hdi, (hm.regs .rsi _ hsi).trans (pool_imm52 hi _), rq_lit hm hdx, rq_lit hm hcx,
      nofun⟩

theorem seg_dCheck (hi : SegImg) (rn : Nat) (hrn : rn < 2 ^ 32) (s : MachineState) (hpc : s.pc = dA c.toEnv 179)
    (hB : DBase c 0 1 s) (hcx : rq s .rcx = BitVec.ofNat 64 rn) (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c (if rn = 0 then .release else .waitR rn)
      (if rn = 0 then 182 else 176), dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  ok_split wD179_ok with hw hrsp hk hdi hsi hdx hr8 hw1 hrsp1 hbx
  refine dseg h hp hpc hmap hB.rsp0 (L := []) (by simp) (dA c.toEnv 177).toBitVec wD179 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc', hret⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp_and32_zero, dEnv, Env.ofMachine] at hcs
    have hcx' : (s.data.regs.get64 .rcx).toNat = rn := by
      rw [show s.data.regs.get64 .rcx = BitVec.ofNat 64 rn from hcx, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    rw [hcx'] at hcs
    have hs0 : rn ≠ 0 := by simpa [Nat.mod_eq_of_lt hrn] using hcs
    have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw
    simp only [hs0, ite_false]
    exact ⟨⟨hpc', hret⟩, DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inr rfl) hrsp, rq_lit hm hdi,
      (hm.regs .rsi _ hsi).trans (pool_imm60 hi _), rq_lit hm hdx, (rq_keep hm hk (by simp)).trans hcx,
      fun _ ↦ rq_lit hm hr8⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, Sym.eval, cmp_and32_zero, dEnv, Env.ofMachine] at hcs
    have hcx' : (s.data.regs.get64 .rcx).toNat = rn := by
      rw [show s.data.regs.get64 .rcx = BitVec.ofNat 64 rn from hcx, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    rw [hcx'] at hcs
    have hs0 : rn = 0 := by simpa [Nat.mod_eq_of_lt hrn] using hcs
    have hf := dframe h hm (dEnv_wf h hmap _) (by decide) hw1
    simp only [hs0, ite_true]
    exact ⟨DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp1, .inl ⟨rfl, hpc', rq_lit hm hbx⟩⟩

end

end

end X86.Conc.Rel
