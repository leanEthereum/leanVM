module

public import X86.Cfg.PoolSegDHand

/-!
# The dispatcher's segments: the inline path and the return

`seg_dInline0` (198 to the return), `seg_dInlineEnd` (the inline task's return, 27, to `dispatch`'s), `seg_dUnlock`
(after the unlock, 185, to the return), `seg_dEntry` (after `NUM_THREADS`' load, 15, to the inline task or the lock).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem wD27_ok : (writesWithin wD27.S0 (limD []) && wD27.S0.reg .rsp == some (.ptr 0 8)) = true := by
  decide +kernel

theorem wD185_ok : (writesWithin wD185.S0 (limD []) && wD185.S0.reg .rsp == some (.ptr 0 8)) = true := by
  decide +kernel

theorem wD15_ok : (writesWithin wD15.S0 (limD []) && wD15.S0.reg .rsp == some (.ptr 0 8) &&
    keepsR wD15.S0 [.rbx, .r13, .r14, .r15] && wD15.S0.reg .rcx == some (.lit 1) &&
    wD15.S0.reg .rax == some (.lit 0) &&
    writesWithin wD15.S1 (limD []) && wD15.S1.reg .rsp == some (.ptr 0 8) &&
    writesWithin wD15.S2 (limD []) && wD15.S2.reg .rsp == some (.ptr 0 8) &&
    keepsR wD15.S2 [.rbx, .r13, .r14] && wD15.S2.reg .rdi == some (.reg .r13) &&
    wD15.S2.reg .rsi == some (.lit 0) && wD15.S2.reg .rdx == some (.reg .r14)) = true := by decide +kernel

theorem dcode26 : code.drop 26 = .instr (.regular .W64 .W64 (.call (.reg (.low .rbx .W64)))) :: code.drop 27 := by
  rfl

variable [Host]

section
variable {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kd)
include hc hp

theorem seg_dInline0 (q' : Nat) (s : MachineState) (hpc : s.pc = dA c.toEnv 198) (hB : DBase c 0 0 s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done q', dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  exact ev_lstep (d198P hc hp q' s hpc hB hmap)

/-- A walk's leaf at 197, `IN_TASK` set: on to the return. -/
theorem leaf197 {s st' : MachineState} {ret : BitVec 64} {S' : SState} (q' : Nat) (hB : DBase c 0 1 s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152)
    (hm : letI : XHost := xhOf ‹_›; Match (dEnv c s ret) S' st'.data)
    (hpc' : st'.pc = Host.addrOf (c.kd + 197)) (hfs : st'.data.regs.fsBase = s.data.regs.fsBase)
    (hw : writesWithin S' (limD []) = true) (hrsp : S'.reg .rsp = some (.ptr 0 8)) :
    letI : XHost := xhOf ‹_›
    Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) (dGoal c .done q') st' := by
  letI : XHost := xhOf ‹_›
  have h := dFr_of hc
  have hwf := dEnv_wf h hmap ret
  have hf := dframe h hm hwf (by decide) hw
  have hB' := DBase.leaf h hc.winIT hB hm hf (by decide) hfs (.inl rfl) hrsp
  obtain ⟨m1, pc1⟩ := st'
  dsimp only at hpc'
  subst hpc'
  exact d197P hc hp q' m1 hB' fun i hi ↦ hm.kept hwf _ (hmap i hi)

theorem seg_dInlineEnd (q' : Nat) (s : MachineState) (hpc : s.pc = dA c.toEnv 27) (hB : DBase c 0 1 s)
    (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done q', dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  ok_split wD27_ok with hw hrsp
  exact ev_lstep (dsegP (dFr_of hc) hp hpc hmap hB.rsp0 (L := []) (by simp) 0 wD27 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ leaf197 hc hp q' hB hmap hm hpc' hfs hw hrsp, trivial⟩)

theorem seg_dUnlock (s : MachineState) (hpc : s.pc = dA c.toEnv 185) (hB : DBase c 0 1 s) (hax : rq s .rax = 1#64)
    (hbx : rq s .rbx = 0#64) (hmap : Mapped s.data.dmem (dFrame c - 8#64) 152) :
    Eventually (lstep c.toEnv) Run.at ⟨s, dGoal c .done 0, dW c, fun _ ↦ True⟩ := by
  letI : XHost := xhOf ‹_›
  ok_split wD185_ok with hw hrsp
  have hL : ∀ p ∈ [((.rax : Reg64), 1), (.rbx, 0)], rq s p.1 = BitVec.ofNat 64 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hax
    · exact hbx
  exact ev_lstep (dsegP (dFr_of hc) hp hpc hmap hB.rsp0 hL 0 wD185 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc'⟩ hfs ↦ leaf197 hc hp 0 hB hmap hm hpc' hfs hw hrsp, trivial⟩)

end

end

end X86.Conc.Rel
