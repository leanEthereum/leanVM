/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Theta2

  `keccak_f`'s θ, second part (labels 122 to 167): θ's lanes `0` to `19` stored into the state (`TMid`), each read
  back through the stores by offset (`kf_read`) and matched with the legacy `thetaR_lane`.

  ## Main results

  * `theta2_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Cut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl)
open Rv64mc.Proof.Hash.KeccakF (stAt dR thetaR_lane length_stAt)

set_option maxHeartbeats 360000 in -- one executor run: 46 instructions, 20 lanes stored and read back
set_option rv_sym.heap true in
/-- **θ's lanes `0` to `19` stored**, from `DOut` to `TMid`. -/
theorem theta2_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) (hws : ws.length = 25) {k : Nat}
    (hmid : ∀ R M, TMid env L ret top regs m ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hD : DOut env L ret top regs m ws k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hS, hF, hst, hcode⟩, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0, hk24, h23, d0, d1, d2, d3, d4, l0, l1, l2, l3,
    l4, l5, l6, l7, l8, l12, l13, l14, l17, l19, l24, s9, s10, s11, s15, s16, s18, s20, s21, s22, s23⟩ := hD
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hsal := C.sal
  have hdst := C.dst
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h21 (And.intro h23 (And.intro d0 (And.intro d1
    (And.intro d2 (And.intro d3 (And.intro d4 (And.intro l0 (And.intro l1 (And.intro l2 (And.intro l3 (And.intro l4
    (And.intro l5 (And.intro l6 (And.intro l7 (And.intro l8 (And.intro l12 (And.intro l13 (And.intro l14
    (And.intro l17 (And.intro l19 l24)))))))))))))))))))))))
  rv_introT hR
  rv_symTH hp stop [336]
  refine hmid _ _ ⟨Kept.roundW C ⟨hS, hF, hst, hcode⟩ (loopW_roundW hroom ?hLW) ?st ?code,
    ⟨?_, ?_, ?_, ?_, (rho_loopW C ?hLW).trans hrho, rcAt_roundW C hrc (loopW_roundW hroom ?hLW)⟩, hk0, hk24,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?m20, ?m21, ?m22, ?m23, ?lanes⟩
  case hLW => kf_frame C
  case st => kf_static C
  case code => simp only [MachineState.code_setMem]; exact hcode
  case m20 => kf_read C; exact s20
  case m21 => kf_read C; exact s21
  case m22 => kf_read C; exact s22
  case m23 => kf_read C; exact s23
  case lanes =>
    have hlen := length_stAt hws k
    intro j hj
    rw [thetaR_lane hlen (by omega)]
    interval_cases j
    all_goals
      simp only [Nat.reduceMul, Nat.reduceMod, BitVec.add_zero]
      kf_read C
      try simp only [s9, s10, s11, s15, s16, s18]
      first | with_reducible rfl | exact BitVec.xor_comm _ _
  all_goals (rv_mem; with_reducible rfl)

end Rv64mc.ProofF.Hash.KeccakF
