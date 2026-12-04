/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Exit

  **`sumcheck`'s epilogue** (part 7, labels 513 to 527, pc 1026 to the return): from `RetS` (the frame and
  `SumcheckC`'s heap post in memory), the thirteen saves restored, `sp += 0x150`, the return into the contract's
  continuation.

  ## Main definitions

  * `Cont`: the caller's continuation at `SumcheckC`'s post

  ## Main results

  * `Ctx.at_eq`, `exit_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Keep
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)

/-- **The caller's continuation** at `SumcheckC`'s post, over the entry's registers and memory. -/
abbrev Cont (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env (fun regs m _ m' => HeapPost X.env.alloc X.live [] X.τ
      (allocP (GenF.Layouts.E.byteSize * (regs .x16).toNat))
      (Spec X.env X.t X.bs X.claim X.eqs X.live regs m m') m') (HeapW X.env X.live [] Out) (X.regs .x1) X.top
      X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- A frame slot as the executor writes it: `top` plus `2 ^ 64 - 0x150 + o`. -/
theorem Ctx.at_eq (X : Ctx) (o : Nat) : X.at_ o = X.top + (0xfffffffffffffeb0#64 + BitVec.ofNat 64 o) := by
  simp only [Ctx.at_, Ctx.sp, BitVec.add_assoc]

set_option rv_sym.heap true in
/-- **The epilogue** (labels 513 to 527): the thirteen saves restored, `sp += 0x150`, the return. -/
theorem exit_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) {X : Ctx}
    {need : Nat} (O : X.Ok need) {Q : State rvIsa → Prop} {rest : List Frame} (hk : Cont X p Q rest)
    {R : Reg → Word} {M : MachineState} (hR : RetS X R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1026, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  have hx := Fr.x16 hR.1
  obtain ⟨⟨-, -, hx2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩, hP⟩ := hR
  have hW := O.win.after hcd
  have hroom : X.env.stackLimit.toNat + 0x150 ≤ X.top.toNat := by
    have := O.room; have := O.need_ge; simp only [GenF.Needs.Verifier.Transcript.Sumcheck] at *; omega
  have hal := O.align
  simp only [Ctx.at_eq, BitVec.reduceAdd] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  unfold Cont at hk
  have hx2' : R .x2 = X.top + 0xfffffffffffffeb0#64 := hx2
  clear hx2
  rv_introT hx2'
  rv_symTH hp
  · exact ⟨rfl, by rw [Tactic.rf_get_x8]; exact s2, by rw [Tactic.rf_get_x9]; exact s3,
      by rw [Tactic.rf_get_x18]; exact s4, by rw [Tactic.rf_get_x19]; exact s5, by rw [Tactic.rf_get_x20]; exact s6,
      by rw [Tactic.rf_get_x21]; exact s7, by rw [Tactic.rf_get_x22]; exact s8, by rw [Tactic.rf_get_x23]; exact s9,
      by rw [Tactic.rf_get_x24]; exact s10, by rw [Tactic.rf_get_x25]; exact s11,
      by rw [Tactic.rf_get_x26]; exact s12, by rw [Tactic.rf_get_x27]; exact s13⟩
  · exact fun _ h => h
  · show HeapPost _ _ _ _ _ _ _
    rw [hx]
    exact hP

end Rv64mc.ProofF.Transcript.Sumcheck
