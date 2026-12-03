/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Inner

  **The inner loop's body** (labels 52 to 57): the size at index `j` read; if it is the pass's size `s`, its offset
  stored and the cursor moved (`step_hit`), otherwise nothing (`step_skip`); on to label 47 (`I47`). The bounds check
  at label 54 never fails, the index being below `n`.

  ## Main results

  * `step52`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Proof.Multilinear.StackOffsetsW (stF stIn init big stIn_succ stIn_len wordsAt_set)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 52 to 57**: the step at index `j` of the pass over `s`, to label 47. -/
theorem step52 (F : Fx env p i L needM top m0) {regs : Reg → Word} {τ : Nat} {ws : List Word} {P s k : Nat}
    (h2r : regs .x2 = top) (hAr : Ar env live regs m0 ws)
    (h47 : ∀ R M, I47 env top live τ regs m0 ws P s k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState) (hI : I52 env top live τ regs m0 ws P s k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hlt := hAr.lt
  have hsm := hAr.small
  have hx12 := hAr.x12
  obtain ⟨hB, hS, hs, h14, h15, h12, h11, j, hjk, h10, h5, h16, h17, hZ, h13⟩ := hI
  have hS' := hS
  obtain ⟨h2, h8, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩ := hS'
  obtain ⟨hB0, hB1, hB2, -⟩ := id hB
  have hWM : WindowsH env top M := hW.after hcode
  have hjn : j < ws.length := by omega
  obtain ⟨wj, aj⟩ := hAr.win j hjn
  have hv := St.sz hS hAr hjn
  have hA8 := le_alignSize (8 * ws.length)
  have e17 : (BitVec.ofNat 64 (P + 8 * j)).toNat = P + 8 * j := by rw [BitVec.toNat_ofNat]; omega
  have hbig := big_lt ws
  have hP8 : P + 8 * j + 8 ≤ env.alloc.top := by omega
  have w17 : inWindow (BitVec.ofNat 64 (P + 8 * j)) 8 = true := inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
  have a17 : (BitVec.ofNat 64 (P + 8 * j)).toNat % 8 = 0 := by rw [e17]; omega
  have es : (BitVec.ofNat 64 s).toNat = s := by rw [BitVec.toNat_ofNat]; omega
  have hR := And.intro h5 (And.intro h14 (And.intro h10 (And.intro h8 (And.intro h17 (And.intro h13 h15)))))
  rv_introT hR
  rv_symTH hp stop [94, 260] with [hL]
  all_goals try with_reducible assumption
  · -- another size: nothing placed
    rw [hv] at hc
    have hne : ws[j].toNat ≠ s := fun h => hc (BitVec.eq_of_toNat_eq (by rw [es, h]))
    have e : stIn ws s (j + 1) = stIn ws s j := by rw [stIn_succ, step_skip ws hjn hne]
    refine h47 _ _ ⟨hB, ⟨h2, rfl, h9, h19, h20, h18, hsv, hkeep, hF, hSt, hcode, hH⟩, hs, rfl, rfl, h12, h11,
      j, hjk, rfl,
      rfl, h16, rfl, by rw [e]; exact hZ, by rw [e]; rfl⟩
  · -- the bounds check never fails
    exact absurd (BitVec.le_def.1 hc) (by rw [hx12, BitVec.toNat_ofNat]; omega)
  · -- the size `s`: its offset placed
    rw [hv] at hc_1
    have heq : ws[j].toNat = s := by rw [hc_1, es]
    have e : stIn ws s (j + 1) = ((stIn ws s j).1.set j (stIn ws s j).2, (stIn ws s j).2 + 1#64 <<< (s % 64)) := by
      rw [stIn_succ, step_hit ws hjn heq]
    have hBr : Bk env live P (alignSize (8 * (regs .x12).toNat)) := by rw [hx12]; exact hB
    have hFr : FrameW (LocW env top P (alignSize (8 * (regs .x12).toNat))) M
        (M.setMem (BitVec.ofNat 64 (P + 8 * j)) (stIn ws s j).2) :=
      (FrameW.refl _ M).setMem (.inr ⟨by omega, by rw [e17, hx12]; omega⟩)
    have hSt1 : env.Static (M.setMem (BitVec.ofNat 64 (P + 8 * j)) (stIn ws s j).2) := by rv_staticTH
    have hS1 := St.keep (R' := Tactic.rf (R Reg.x0) (R Reg.x1) (R Reg.x2) (R Reg.x3) (R Reg.x4)
        (regs Reg.x11 + BitVec.ofNat 64 (8 * j)) (M.getMem (regs Reg.x11 + BitVec.ofNat 64 (8 * j))) (R Reg.x7)
        (regs Reg.x12) (R Reg.x9) (BitVec.ofNat 64 j) (R Reg.x11) (R Reg.x12)
        ((stIn ws s j).2 + 1#64 <<< (s % 64)) (BitVec.ofNat 64 s) (1#64 <<< (s % 64)) (R Reg.x16)
        (BitVec.ofNat 64 (P + 8 * j)) (R Reg.x18) (R Reg.x19) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23)
        (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
      hS hBr (by omega) h2r hFr (fun _ h => h) (by simp only [MachineState.code_setMem]) hSt1 h2 rfl h9 h19 h20 h18 hsv
    refine h47 _ _ ⟨hB, hS1, hs, rfl, rfl, h12, h11, j, hjk, rfl, rfl, h16, rfl, ?_, by rw [e]; rfl⟩
    rw [e]
    exact wordsAt_set hZ (by rw [stIn_len]; exact hjn) (by rw [e17, BitVec.toNat_ofNat]; omega)

end Rv64mc.ProofF.Multilinear.StackOffsets
