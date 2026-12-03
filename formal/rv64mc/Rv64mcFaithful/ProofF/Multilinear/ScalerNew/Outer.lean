/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Outer

  **A limb's head** (labels 48 to 56): the limb's locals stored (`sp + 0x20` to `sp + 0x40`), to label 57 with
  table `11 t` next.

  ## Main results

  * `outer48`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 48 to 56.** -/
theorem outer48 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t : Nat}
    (h2r : regs .x2 = top)
    (hk : ∀ R' M', I57 env top live τ regs m0 P r t 0 R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I48 env top live τ regs m0 P r t R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  have hI' := hI
  obtain ⟨ht, hB, hS, h10, h15, h19, h18, h12, h8, h20, hT⟩ := hI'
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hSt : env.Static M := hS.2.2.2.2.2.2.2.1
  have hWM : WindowsH env top M := hW.after hS.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, l00, l18, l10, l08, -⟩ := id hS
  generalize hA5 : R .x15 = A5 at h15
  have hR := And.intro hS.1 (And.intro h10 (And.intro hA5 (And.intro h19 (And.intro h18 (And.intro h12 h8)))))
  have hP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have e11 : (BitVec.ofNat 64 (11264 * t) + 11264#64) = BitVec.ofNat 64 (11264 * (t + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hR
  rv_symTH hp
  simp only [l18]
  refine hk _ _ ⟨ht, by omega, hB,
    hS.keep hB hW (by omega) h2r (W := LocW top P) ?_ (fun _ h => h) ?_ ?_ rfl ?_ ?_ ?_ ?_,
    ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rv_frameTH
  · simp only [MachineState.code_setMem]
  · rv_staticTH
  all_goals try simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  all_goals try with_reducible assumption
  · rw [Tactic.rf_get_x14, BitVec.toNat_add, hP, BitVec.toNat_ofNat]; omega
  · rw [Tactic.rf_get_x15, h15]; omega
  · rw [BitVec.toNat_add, hP, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [show 64 * (11 * t + 0) = 704 * t by ring]
    refine hT.frame (W := fun a => top.toNat - 208 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ?_ fun a h => by omega
    rv_frameTH

end Rv64mc.ProofF.Multilinear.ScalerNew
