/-
  Rv64mc.Proof.Layout.BuildLayoutT.Mid

  `build_layout` (function 45) from the outer loop's exit (label 315) to label 338: `keccak_shape` over the heights,
  `column_kappas` into `sp + 0xa0` (the tables and the heights), `stack` into `sp + 0xd8` (the kappas). The state at
  the exit is frozen (`Fr`).

  ## Main definitions

  * `P338`

  ## Main results

  * `mid_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Fr
import Rv64mc.Proof.Layout.ColumnKappasT
import Rv64mc.Proof.Layout.StackT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **At label 338**: `SF` at the outer loop's exit `M0`, `Fr` since, the heights' pointer and length in `x19`,
    `x24`, the kappas a vector of words at `sp + 0xa0` with their pointer and length in `x21`, `x22`, the offsets a
    vector of 16-byte elements at `sp + 0xd8`. -/
def P338 (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    SF env top ret regs m MT B hc hp hl M0 ∧
    Fr env ret top regs m M0 M ∧ VecT env M (top + 18446744073709551232#64) 8 ∧
    R .x21 = vecPtr M (top + 18446744073709551232#64) ∧ R .x22 = vecLen M (top + 18446744073709551232#64) ∧
    VecT env M (top + 18446744073709551288#64) 16

set_option rv_sym.heap true in
/-- **From the outer loop's exit** (pc 630) to label 338 (pc 676). -/
theorem mid_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needC needS : Nat} (hnK : 544 + needK ≤ need) (hnC : 544 + needC ≤ need) (hnS : 544 + needS ≤ need)
    (hks : KeccakShapeT.specT env p L.keccakShape.idx needK)
    (hck : ColumnKappasT.SpecT env p L.columnKappas.idx needC) (hsk : StackT.SpecT env p L.stack.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h676 : ∀ R M, P338 env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hc, hq, hl, r2, r19, hSF⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hks' := ColumnKappasT.ks_any hks
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hFr := Fr.init hM
  obtain ⟨-, -, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hHb, hHl, hHc, hH63⟩, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := id hSF
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  clear hT hTk
  rv_introT r2
  rv_symT hp stop [676] with [hL, hnK, hnC, hnS] using [hks', hck, hsk]
  all_goals
    have hV2 : VecT env m2 (top + 18446744073709551232#64) 8 :=
      ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
    have e1 : vecLen m2 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551248#64) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    have e2 : vecPtr m2 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551240#64) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
  · have := (FormReprT.vecT_buf hV2).1
    rw [e1, e2] at this; exact this
  have ea : (top + 18446744073709551232#64).toNat = top.toNat - 384 := top_sub rfl (by omega)
  have eb : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hF1 := Fr.call hlim (hFr trivial) hret1_14 (fun a h => h.elim) (fun a ha _ => keep1_1 a ha) hret1_16 hret1_15
  have hF2 := Fr.call hlim hF1.1 hret2_14 (fun a h => by
      unfold SretVecOut InRange at h; rw [up1, Tactic.rf_get_x10] at h
      simp only [Layouts.Vec.byteSize] at h; omega)
    (fun a ha ho => keep2_1 a ha ho) hret2_23 hret2_15
  have hF3 := Fr.call hlim hF2.1 hret3_14 (fun a h => by
      unfold Spec.Whir.SretOut InRange at h; rw [up1, Tactic.rf_get_x10] at h; omega)
    (fun a ha ho => keep3_1 a ha ho) hret3_25 hret3_15
  have rd : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551288 →
      m3.getMem (top + c) = m2.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact hF3.2 _ (by omega) (by unfold Spec.Whir.SretOut InRange; rw [up1, Tactic.rf_get_x10]; omega)
  have hV3 : VecT env m3 (top + 18446744073709551232#64) 8 :=
    FormReprT.vecT_keep hV2 hret3_14.1 fun b h1 h2 => hF3.2 b (by omega)
      (by unfold Spec.Whir.SretOut InRange; rw [up1, Tactic.rf_get_x10]; omega)
  have f1 : vecLen m3 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551248#64) := by
    rw [vecLen_eq, BitVec.add_assoc]; exact rd _ (by decide) (by decide)
  have f2 : vecPtr m3 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551240#64) := by
    rw [vecPtr_eq, BitVec.add_assoc]; exact rd _ (by decide) (by decide)
  exact h676 _ _ ⟨M, MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
    by rw [Tactic.rf_get_x24, w18], hSF trivial, hF3.1, hV3,
    by rw [Tactic.rf_get_x21, f2], by rw [Tactic.rf_get_x22, f1],
    ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩⟩

end Rv64mc.Proof.Layout.BuildLayoutT
