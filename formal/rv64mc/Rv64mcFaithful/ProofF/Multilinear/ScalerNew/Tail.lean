/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Tail

  **A table's tail** (labels 240 to 264): the next power `x^6 p` (`tx1'`), then the next table (label 57), or after
  a limb's eleventh table the monomial times `y` (`ty`) and the next limb (label 48), or after the last table label
  265.

  ## Main results

  * `tail240`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eZero eAdd timesX ltimesX)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 240 to 264.** -/
theorem tail240 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ P : Nat} {r : Limbs} {t j : Nat}
    (hk57 : ∀ R' M', I57 env top live τ regs m0 P r t (j + 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R', M'⟩)
    (hk48 : ∀ R' M', I48 env top live τ regs m0 P r (t + 1) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R', M'⟩)
    (hk265 : ∀ R' M', I265 env top live τ regs m0 P r R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R', M'⟩)
    (R : Reg → Word) (M : MachineState) (hI : I240 env top live τ regs m0 P r t j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 480, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hW := F.win
  have hI' := hI
  obtain ⟨ht, hj, hB, hS, h14, h15, h10, h11, h24, h22, h12, l40, l38, l30, l28, l20, hT⟩ := hI'
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hSt : env.Static M := hS.2.2.2.2.2.2.2.1
  have hWM : WindowsH env top M := hW.after hS.2.2.2.2.2.2.2.2.1
  generalize hA : R .x14 = A at h14
  generalize hA5 : R .x15 = A5 at h15
  have hR := And.intro hS.1 (And.intro hA (And.intro hA5 (And.intro h10 (And.intro h11 (And.intro h24
    (And.intro h22 h12))))))
  rv_introT hR
  have e1024 : (A + 1024#64).toNat = A.toNat + 1024 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have e1024' : (A5 + 1024#64).toNat = A5.toNat + 1024 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have p6 : pw r t (6 * j + 5) = ltimesX (pw r t (6 * j + 4)) := pw_succ r t (6 * j + 4)
  have p7 : pw r t (6 * (j + 1)) = ltimesX (ltimesX (pw r t (6 * j + 4))) := by
    rw [show 6 * (j + 1) = 6 * j + 4 + 1 + 1 by ring, pw_succ, pw_succ]
  have hy : pw r (t + 1) 0 = Rv64mc.Model.ltimesY (pw r t 0) := Function.iterate_succ_apply' ..
  obtain ⟨-, -, -, l18, l10, l08, -⟩ := id hS
  have hS2 := hS.2
  have hjt : ∀ (c : Word), A + 1024#64 = c → (c.toNat = P + 11264 * (t + 1)) → j = 10 := fun c hc hc' => by
    have := congrArg BitVec.toNat hc
    rw [e1024, hc'] at this; omega
  rv_symTH hp stop [114, 96, 530]
  · -- the next table
    have hj1 : j + 1 < 11 := by
      by_contra hc'
      exact hc (BitVec.eq_of_toNat_eq (by rw [e1024, l40]; omega))
    refine hk57 _ _ ⟨ht, hj1, hB, ⟨rfl, hS2⟩, by rw [Tactic.rf_get_x14, e1024]; omega,
      by rw [Tactic.rf_get_x15, e1024']; omega, ?_, ?_, rfl, l40, l38, l30, l28, l20,
      by rw [show 64 * (11 * t + (j + 1)) = 64 * (11 * t + j) + 64 by ring]; exact hT⟩
    · rw [Tactic.rf_get_x19, p6, p7]; exact tx1' _
    · rw [Tactic.rf_get_x18, p6, p7]; exact tx1' _
  · -- the next limb
    obtain rfl := hjt _ hc_1 l40
    have ht0 : t = 0 := by
      by_contra ht'
      refine hc ?_
      rw [l20, l10, show t = 1 by omega]
    subst ht0
    refine hk48 _ _ ⟨by omega, hB, ⟨rfl, hS2⟩, by rw [Tactic.rf_get_x10]; exact l20, ?_,
      by rw [Tactic.rf_get_x19, hy]; exact l38, ?_, rfl, by rw [Tactic.rf_get_x8]; exact l08,
      by rw [Tactic.rf_get_x20]; exact l10, hT⟩
    · rw [Tactic.rf_get_x15, BitVec.toNat_add, l08, l28]; simp only [BitVec.toNat_ofNat]; omega
    · rw [Tactic.rf_get_x18, hy, ty, l38, l30]; rfl
  · -- the tables filled
    obtain rfl := hjt _ hc_1 l40
    have ht1 : t = 1 := by
      by_contra ht'
      have := congrArg BitVec.toNat hc
      rw [l20, l10, show t = 0 by omega] at this
      simp at this
    subst ht1
    exact hk265 _ _ ⟨hB, ⟨rfl, hS2⟩, hT⟩

end Rv64mc.ProofF.Multilinear.ScalerNew
