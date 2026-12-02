/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Exit

  `keccak_f`'s epilogue (labels 375 to 389): the callee-saved registers restored from their slots, the frame popped,
  the return with the contract's postcondition (`WordsAt` of `Model.keccakFRust`).

  ## Main results

  * `exit_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Cut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.ProofF.RingSwitch (slotOffs slotVals)
open Rv64mc.Proof.Hash.KeccakF (length_stAt)

set_option rv_sym.heap true in
/-- **The epilogue** (labels 375 to 389): the callee-saved registers restored from their slots, the frame popped,
the return with the permutation's lanes in the state. -/
theorem exit_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) (hws : ws.length = 25)
    (hk : ∀ r' m', HoldsTH.post env (Spec.Hash.KeccakF.Post ws) (fun regs _ a => StackW env (regs .x2) (stateW regs) a)
      ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (h2top : regs .x2 = top)
    {R : Reg → Word} {M : MachineState} (hE : ExitIn env ret top regs m ws R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 750, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hS, hF, hst, hcode⟩, h2, hl⟩ := hE
  obtain ⟨-, hfit, htop⟩ := C.sep
  simp only [Saved, slotOffs, slotVals] at hS
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, -⟩ := hS
  have hR : R .x2 = top + 0xfffffffffffffd80#64 := h2
  rv_introT hR
  have hl25 : (Model.keccakFRust ws).length = 25 := length_stAt hws 0
  rv_symTH hp stop []
  · unfold AbiRegs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rv_mem; first | with_reducible rfl | with_reducible assumption)
  · intro a ha; rw [h2top]; exact ha
  · unfold Spec.Hash.KeccakF.Post WordsAt
    refine ⟨by rw [hl25]; omega, fun j hj => ?_⟩
    rw [hl25] at hj
    rw [← List.getD_eq_getElem _ 0, ← hl j hj]

end Rv64mc.ProofF.Hash.KeccakF
