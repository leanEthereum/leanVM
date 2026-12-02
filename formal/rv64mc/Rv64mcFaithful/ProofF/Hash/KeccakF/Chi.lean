/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Chi

  `keccak_f`'s χ and ι (labels 211 to 374): the round's lanes from the array and the round's constant, stored into
  the state and into the head's registers and slots; to the head with a round fewer (`Head` at `k - 1`, the legacy
  `stAt_pred` and `round_getD`, matched by `Algebra.chiA`, `chiB`, `chi0`) or, after the last round, to the
  epilogue with the permutation in the state (`ExitIn`).

  ## Main results

  * `chi_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Cut
import Rv64mcFaithful.ProofF.Hash.KeccakF.Algebra

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl)
open Rv64mc.Proof.Hash.KeccakF (stAt thetaR piR length_stAt stAt_pred round_getD xor_allOnes)

set_option maxHeartbeats 550000 in -- one executor run: 164 instructions, 50 lanes matched
set_option rv_sym.heap true in
/-- **χ and ι**, from `ChiIn` with `k` rounds left to the head with `k - 1` or to the epilogue. -/
theorem chi_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) (hws : ws.length = 25) {k : Nat}
    (hhead : ∀ R M, Head env L ret top regs m ws (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, ExitIn env ret top regs m ws R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 750, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hC : ChiIn env L ret top regs m ws k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 422, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hS, hF, hst, hcode⟩, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0, hk24, ⟨hcnt, hrcs⟩, hb⟩ := hC
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hsal := C.sal
  have hdst := C.dst
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have hR := And.intro h2 (And.intro h8 (And.intro h19 h21))
  rv_introT hR
  have b0 := hb 0 (by decide)
  have b1 := hb 1 (by decide)
  have b2 := hb 2 (by decide)
  have b3 := hb 3 (by decide)
  have b4 := hb 4 (by decide)
  have b5 := hb 5 (by decide)
  have b6 := hb 6 (by decide)
  have b7 := hb 7 (by decide)
  have b8 := hb 8 (by decide)
  have b9 := hb 9 (by decide)
  have b10 := hb 10 (by decide)
  have b11 := hb 11 (by decide)
  have b12 := hb 12 (by decide)
  have b13 := hb 13 (by decide)
  have b14 := hb 14 (by decide)
  have b15 := hb 15 (by decide)
  have b16 := hb 16 (by decide)
  have b17 := hb 17 (by decide)
  have b18 := hb 18 (by decide)
  have b19 := hb 19 (by decide)
  have b20 := hb 20 (by decide)
  have b21 := hb 21 (by decide)
  have b22 := hb 22 (by decide)
  have b23 := hb 23 (by decide)
  have b24 := hb 24 (by decide)
  simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd] at b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24
  have hlen := length_stAt hws k
  rv_symTH hp stop [116, 750]
  · rw [hcnt] at hc
    have hk1 : k ≠ 1 := fun h => hc (by subst h; decide)
    refine hhead _ _ ⟨Kept.roundW C ⟨hS, hF, hst, hcode⟩ (loopW_roundW hroom ?hLW) ?st ?code,
      ⟨?_, ?_, ?_, ?_, (rho_loopW C ?hLW).trans hrho, rcAt_roundW C hrc (loopW_roundW hroom ?hLW)⟩, by omega,
      by omega, ?x15, ?lanes⟩
    case hLW => kf_frame C
    case st => kf_static C
    case code => simp only [MachineState.code_setMem]; exact hcode
    case x15 => rv_mem; rw [hcnt]; exact cnt_succ hk0 hk24
    case lanes =>
      unfold Lanes
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        first | kf_read C | rv_mem
        rw [stAt_pred ws hk0 hk24, round_getD hlen _ (by decide)]
        simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
          Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
          b20, b21, b22, b23, b24, hrcs, xor_allOnes]
        first | with_reducible exact chiA _ _ _ | with_reducible exact chiB _ _ _ | with_reducible exact chi0 _ _ _ _
    all_goals (rv_mem; with_reducible rfl)
  · rw [hcnt] at hc
    obtain rfl : k = 1 := cnt_last hk0 hk24 hc
    refine hexit _ _ ⟨Kept.roundW C ⟨hS, hF, hst, hcode⟩ (loopW_roundW hroom ?hLW) ?st ?code, ?_, ?lanes⟩
    case hLW => kf_frame C
    case st => kf_static C
    case code => simp only [MachineState.code_setMem]; exact hcode
    case lanes =>
      intro j hj
      change _ = (stAt ws (1 - 1)).getD j 0
      interval_cases j
      all_goals
        simp only [Nat.reduceMul, BitVec.add_zero]
        kf_read C
        rw [stAt_pred ws hk0 hk24, round_getD hlen _ (by decide)]
        simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul,
          Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
          b20, b21, b22, b23, b24, hrcs, xor_allOnes]
        first | with_reducible exact chiA _ _ _ | with_reducible exact chiB _ _ _ | with_reducible exact chi0 _ _ _ _
    all_goals (rv_mem; with_reducible rfl)

end Rv64mc.ProofF.Hash.KeccakF
