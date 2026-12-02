/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Theta1

  `keccak_f`'s θ, first part (labels 58 to 121): from the round loop's head (`Head`) the columns' parities and θ's
  `d` computed (`DOut`), each `d` matched with the legacy `dR` by `Algebra.c0_code` to `c4_code`.

  ## Main results

  * `theta1_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Cut
import Rv64mcFaithful.ProofF.Hash.KeccakF.Algebra

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl)
open Rv64mc.Proof.Hash.KeccakF (stAt dR cR rotl1 xor_left_comm)

set_option rv_sym.heap true in
/-- **θ's `d`**, from the head with `k` rounds left to `DOut`. -/
theorem theta1_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) {k : Nat}
    (hd : ∀ R M, DOut env L ret top regs m ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hH : Head env L ret top regs m ws k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hK, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0, hk24, h15, hl⟩ := hH
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l10, l11, l15, l16, l17, l18, l20, l21, l22, l23, l24, s9, s12, s13,
    s14, s19⟩ := hl
  obtain ⟨hS, hF, hst, hcode⟩ := hK
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hsal := C.sal
  have hdst := C.dst
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h21 (And.intro h15 (And.intro l0 (And.intro l1
    (And.intro l2 (And.intro l3 (And.intro l4 (And.intro l5 (And.intro l6 (And.intro l7 (And.intro l8 (And.intro l10
    (And.intro l11 (And.intro l15 (And.intro l16 (And.intro l17 (And.intro l18 (And.intro l20 (And.intro l21
    (And.intro l22 (And.intro l23 l24)))))))))))))))))))))))
  rv_introT hR
  rv_symTH hp stop [244]
  refine hd _ _ ⟨Kept.roundW C ⟨hS, hF, hst, hcode⟩ (loopW_roundW hroom ?hLW) ?st ?code,
    ⟨?_, ?_, ?_, ?_, (rho_loopW C ?hLW).trans hrho, rcAt_roundW C hrc (loopW_roundW hroom ?hLW)⟩, hk0, hk24,
    ?_, ?d0, ?d1, ?d2, ?d3, ?d4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  case hLW => rv_frameTH
  case st => rv_staticTH
  case code => simp only [MachineState.code_setMem]; exact hcode
  case d0 =>
    rv_mem
    simp only [s9, s12, s13, s14, s19, c0_code, c1_code, c2_code, c3_code, c4_code, ← rotl1, dR, Nat.reduceAdd,
      Nat.reduceMod]
    exact BitVec.xor_comm _ _
  case d1 =>
    rv_mem
    simp only [s9, s12, s13, s14, s19, c0_code, c1_code, c2_code, c3_code, c4_code, ← rotl1, dR, Nat.reduceAdd,
      Nat.reduceMod]
  case d2 =>
    rv_mem
    simp only [s9, s12, s13, s14, s19, c0_code, c1_code, c2_code, c3_code, c4_code, ← rotl1, dR, Nat.reduceAdd,
      Nat.reduceMod]
  case d3 =>
    rv_mem
    simp only [s9, s12, s13, s14, s19, c0_code, c1_code, c2_code, c3_code, c4_code, ← rotl1, dR, Nat.reduceAdd,
      Nat.reduceMod]
  case d4 =>
    rv_mem
    simp only [s9, s12, s13, s14, s19, c0_code, c1_code, c2_code, c3_code, c4_code, ← rotl1, dR, Nat.reduceAdd,
      Nat.reduceMod]
    exact BitVec.xor_comm _ _
  all_goals (rv_mem; first | with_reducible rfl | with_reducible assumption)

end Rv64mc.ProofF.Hash.KeccakF
