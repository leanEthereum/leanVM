/-
  Rv64mc.Proof.WalkT.VerifyExecutionT

  `verify_execution` (214) is a tail call of `walk` (42), so it has `walk`'s total contract `WalkT.specT`
  (`total`): none of it reads `t1`, which the call writes. `tail_totalS` is `MemsetT.tail_total` for any `Stop`
  that does not read `t1` either (`walk`'s is `AbortStop`).

  ## Main results

  * `tail_totalS`, `total`
-/

import Rv64mc.Proof.WalkT.Base
import Rv64mc.Proof.Runtime.MemsetT
import Rv64mc.Gen.Tmpl.Verifier.VerifyExecution

namespace Rv64mc.Proof.WalkT.VerifyExecutionT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Runtime

variable {env : Env}

/-- **A tail call has its callee's total contract**, for a contract and a `Stop` that do not read `t1`. -/
theorem tail_totalS {p : Lprog (Op Reg) Reg} {i need : Nat} {fd : Lfundef (Op Reg) Reg}
    (hp : p[i]? = some fd) {s : Site} {c : Callee} (hb : fd.body = tailBody s c) (hc : c.WF p) (hs : s.WF c)
    {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsT env p c.idx need Pre Post Out (Stop := Stop))
    (hpre : ∀ regs m, Pre regs m → Pre (updReg regs .x6 s.hi) m)
    (hpost : ∀ regs m r' m', Post (updReg regs .x6 s.hi) m r' m' → Post regs m r' m')
    (hout : ∀ regs m a, Out (updReg regs .x6 s.hi) m a → Out regs m a)
    (hst : ∀ regs m r' m', Stop (updReg regs .x6 s.hi) m r' m' → Stop regs m r' m') :
    HoldsT env p i need Pre Post Out (Stop := Stop) := by
  intro Q ret top rest regs m ⟨⟨⟨hra, hsp⟩, hstk, hst', hnx, hP, hal⟩, hwin⟩ hstop hk
  obtain ⟨name, addr, depth, body⟩ := fd
  simp only at hb
  subst hb
  tsteps hp
  refine Total.tail_contract hp rfl h.contract (callee_site hc hs (by tnorm)) (by tnorm; exact hsp)
    (WinOk.of_ne hp rfl nofun) ⟨⟨⟨by tnorm; exact hra, by tnorm; exact hsp⟩, hstk, hst', hnx, hpre _ _ hP, hal⟩, hwin⟩
    (fun fr st r' m' h => hstop fr st r' m' (hst _ _ _ _ h)) fun r' m' ⟨⟨hr, hf, hs', hq⟩, hcode⟩ =>
      hk _ _ ⟨⟨?_, ⟨hf.1, hf.2.1, ?_⟩, hs', hpost _ _ _ _ hq⟩, hcode⟩
  · simpa [AbiRegs, updReg_apply] using hr
  · exact fun a ha => hf.2.2 a fun hw => ha (hw.imp_right (·.imp_right (·.imp_right (hout _ _ _))))

/-- **`verify_execution` is total**, with `walk`'s contract. -/
theorem total (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.VerifyExecution.Link)
    (hp : p[i]? = some (Gen.Verifier.VerifyExecution.tmpl L)) (hL : L.WF p) {need : Nat}
    (hwalk : specT env p L.walk.idx need) : specT env p i need :=
  tail_totalS hp rfl hL.walk hL.s0 hwalk (fun _ _ h => ⟨h.wS, h.aS, h.hS, h.bc, h.wI, h.oI, h.pT, h.pO, h.pM⟩)
    (fun _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ _ h => h)

end Rv64mc.Proof.WalkT.VerifyExecutionT

/-- info: 'Rv64mc.Proof.WalkT.VerifyExecutionT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.VerifyExecutionT.total
