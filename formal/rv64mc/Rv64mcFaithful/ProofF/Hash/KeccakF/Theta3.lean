/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Theta3

  `keccak_f`'s θ, third part (labels 168 to 192): the round counter and the round's constant saved in their slots,
  θ's lanes `20` to `24` stored, the array cleared by `memset` (`MemsetGH`), to `ThetaOut`.

  ## Main results

  * `theta3_ok`
-/

import Rv64mcFaithful.ProofF.Hash.KeccakF.Cut

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.GenF.Verifier.Hash.KeccakF (Link tmpl)
open Rv64mc.Proof.Hash.KeccakF (stAt dR thetaR_lane length_stAt)
open Rv64mc.ProofF.Mem (MemsetGH)

set_option rv_sym.heap true in
/-- **θ's last lanes stored and the array cleared**, from `TMid` to `ThetaOut`. -/
theorem theta3_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needS : Nat} (hset : MemsetGH env p L.memset.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ws : List Word} (C : Ctx env L top regs m) (hneed : env.stackLimit.toNat + (640 + needS) ≤ top.toNat)
    (hws : ws.length = 25) {k : Nat}
    (hout : ∀ R M, ThetaOut env L ret top regs m ws k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hT : TMid env L ret top regs m ws k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hS, hF, hst, hcode⟩, ⟨h2, h8, h19, h21, hrho, hrc⟩, hk0, hk24, h23, d0, d1, d2, d3, d4, l24, s20, s21,
    s22, s23, hth⟩ := hT
  have hW := C.win
  have hroom := C.room
  have hal := C.al
  have hsal := C.sal
  have hdst := C.dst
  obtain ⟨hsep, hfit, htop⟩ := C.sep
  have htl := hW.top_le
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h21 (And.intro h23 (And.intro d0 (And.intro d1
    (And.intro d2 (And.intro d3 (And.intro d4 l24)))))))))
  rv_introT hR
  rv_symTH hp stop [386] with [hL] using [hset]
  all_goals have hsh : BitVec.ofNat 64 (24 - k) <<< 3 = BitVec.ofNat 64 (8 * (24 - k)) := shl3 _
  all_goals have eA : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * (24 - k))).toNat =
      top.toNat - 0x1f0 + 8 * (24 - k) := rcA_toNat (by omega) (by omega)
  · rw [hsh, inWindow_iff, eA]; omega
  · rw [hsh, eA]; omega
  have hcf : FrameW _ _ m1 := hret1_14
  refine hout _ _ ⟨Kept.roundW C ⟨hS, hF, hst, hcode⟩ (loopW_roundW hroom ?hLW) hret1_15 ?code,
    ⟨?_, ?_, ?_, ?_, (rho_loopW C ?hLW).trans hrho, rcAt_roundW C hrc (loopW_roundW hroom ?hLW)⟩, hk0, hk24,
    ⟨?cnt, ?rcs⟩, ?lanes⟩
  case hLW =>
    refine FrameW.trans ?_ hcf ?_
    · kf_frame C
    · exact memset_loopW C
  case code => rw [hret1_18]; simp only [MachineState.code_setMem]; exact hcode
  case cnt =>
    rw [memset_keep_slot C hret1_14 (k := 0x230) rfl (by decide)]
    kf_read C
  case rcs =>
    rw [memset_keep_slot C hret1_14 (k := 0x210) rfl (by decide)]
    kf_read C
    rw [hsh, MachineState.getMem_setMem_ne fun h => by
      have := congrArg BitVec.toNat h
      rw [eA, toNat_neg (k := 0x230) rfl (by omega)] at this; omega]
    exact hrc (24 - k) (by omega)
  case lanes =>
    have hlen := length_stAt hws k
    intro j hj
    rw [memset_keep_lane C hret1_14 hj]
    rcases Nat.lt_or_ge j 20 with hj' | hj'
    · have e := hth j hj'
      interval_cases j
      all_goals
        simp only [Nat.reduceMul, BitVec.add_zero] at e ⊢
        kf_read C
        exact e
    · rw [thetaR_lane hlen hj]
      interval_cases j
      all_goals
        simp only [Nat.reduceMul, Nat.reduceMod]
        kf_read C
        try simp only [s20, s21, s22, s23]
        first | with_reducible rfl | exact BitVec.xor_comm _ _
  all_goals (rv_mem; with_reducible rfl)

end Rv64mc.ProofF.Hash.KeccakF
