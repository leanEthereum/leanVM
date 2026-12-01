/-
  Rv64mcFaithful.ProofF.RingSwitch.Dup0

  `ring_switch`'s first challenge step (label 62, index 124): `duplex`, the challenge into the buffer, the pending
  challenge taken where the transcript has one, to label 77 (index 154) or label 93 (index 186). The other fifteen
  steps (`samples(16)` inlined, unrolled) have this shape at other offsets. The side goals (the windows, `noCodeAt`,
  `Static`, the callee's `WindowsH`, the continuations' frame) are `TacticH/SymTH.lean`'s (`rv_symTH`, `rv_frameTH`,
  `rv_staticTH`).

  ## Main results

  * `dup0`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Step
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

set_option rv_sym.heap true in
/-- **The first challenge step.** -/
theorem dup0 (env : EnvH) (Tr : Word → MachineState → Prop) (hTL : TrLocal env Tr)
    (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needX : Nat} (hnX : 656 + needX ≤ need) (hdx : DuplexH env Tr p L.duplex.idx needX)
    {live own : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hpre : HoldsTH.pre env need (fun regs m => RsPre env Tr own regs m ∧ HeapPre env.alloc live own τ m) ret top
      regs m)
    (h77 : ∀ R M, RegsS L top regs R (R .x26) ∧ Kept env Tr live own ret top regs m M ∧
      HeapS env live own τ (R .x26) M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩)
    (h93 : ∀ R M, RegsS L top regs R (R .x26) ∧ Kept env Tr live own ret top regs m M ∧
      HeapS env live own τ (R .x26) M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 186, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RegsS L top regs R (R .x26) ∧ Kept env Tr live own ret top regs m M ∧
      HeapS env live own τ (R .x26) M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hK, hH⟩
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, -⟩, hal⟩, hW⟩ := hpre
  subst hra hsp
  have hlim : env.stackLimit.toNat + 656 ≤ (regs .x2).toNat := by have := hW.stackLimit_ge; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨h14, h15, h16⟩, -, -⟩ := id hP
  simp only [trSize] at h15
  obtain ⟨-, -, hst', hc, hT⟩ := id hK
  obtain ⟨-, -, -, -, -, -, hPb, hPt, hP8⟩ := id hH
  rv_introT hR
  rv_symTH hp stop [130] with [hL, hlim] using [hdx]
  have hc1 : m1.code = m.code := hret1_17.trans hc
  have hF1 : FrameW (StackW env (regs .x2 + 18446744073709550960#64) (TrOut (regs .x14))) M m1 := hret1_14
  have hT1 := hret1_16
  clear hret1_14 hret1_16 hret1_17
  have hTa : env.stackLimit.toNat ≤ (regs .x14).toNat := by omega
  have hstep : ∀ X : MachineState, FrameW (fun a => ((regs .x14).toNat ≤ a.toNat ∧ a.toNat < (regs .x14).toNat + 24) ∨
      ((R .x26).toNat ≤ a.toNat ∧ a.toNat < (R .x26).toNat + 256)) m1 X → X.code = m.code → env.Static X →
      Kept env Tr live own (regs .x1) (regs .x2) regs m X ∧ HeapS env live own τ (R .x26) X := fun X hX hcX hsX =>
    step_keep hlim h14 hK hH ((hF1.mono fun a h => .inl h).trans hX fun a h => by
      rcases h with h | h
      · exact .inl (.inr ⟨h.1, by simp only [trSize]; omega⟩)
      · exact .inr h) hcX hsX
      (tr_keep hTL hT1 hX fun a h => by
        have := hW.heap_ge; have := env.layout; have := env.stat_le_stack
        rcases h with h | h
        · exact ⟨.inl h.2, above_input (.inl (by omega))⟩
        · exact ⟨.inl (by omega), above_input (.inr (.inl ⟨by omega, by omega⟩))⟩)
  rv_symTH hp stop [154, 186] with [hL, hlim]
  · exact h77 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hstep _ (by rv_frameTH) (by rv_closeTH)
      (by rv_staticTH)⟩
  · exact h93 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hstep _ (by rv_frameTH) (by rv_closeTH)
      (by rv_staticTH)⟩

end Rv64mc.ProofF.RingSwitch

/-- info: 'Rv64mc.ProofF.RingSwitch.dup0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.dup0
