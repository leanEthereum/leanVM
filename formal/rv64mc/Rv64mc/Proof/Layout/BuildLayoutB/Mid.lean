/-
  Rv64mc.Proof.Layout.BuildLayoutB.Mid

  `build_layout` (function 45) with no abort from the outer loop's exit (label 315, `MSB`) to label 338 (`P338B`):
  `BuildLayoutT.mid_ok` over the callees' no-abort contracts. `keccak_shape` allocates nothing; `column_kappas` over
  the six tables (each table's opcode word its index, `opc_B`, from `tables`' return through `TF`) charges `ckB` and
  returns the `nK` kappas (`ColumnKappasW.PostF`, `kaps_lenB`); `stack` over them charges `stB` and returns the
  offsets, a vector of `nK` elements (`StackT.PostT`). The heap's room is `N1 + outerB 6 + ckB + stB + plB`.

  ## Main results

  * `ck_eqB`, `st_eqB`, `kaps_lenB`, `opc_B`, `mid_okB`
-/

import Rv64mc.Proof.Layout.BuildLayoutB.PostInv
import Rv64mc.Proof.Layout.ColumnKappasW
import Rv64mc.Proof.Layout.ColumnKappasB
import Rv64mc.Proof.Layout.StackB

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- `column_kappas`' budget over the six tables. -/
theorem ck_eqB {r : Reg → Word} {m : MachineState} (h : r .x12 = 6#64) : ColumnKappasB.ckBudget r m = ckB := by
  unfold ColumnKappasB.ckBudget ckB; rw [h]; rfl

/-- `stack`'s budget over the `nK` kappas. -/
theorem st_eqB {r : Reg → Word} {m : MachineState} (h : (r .x12).toNat = nK) : StackB.stBudget r m = stB := by
  unfold StackB.stBudget stB; rw [h]

theorem nK_lt : nK < 2 ^ 64 := by decide

/-- **The kappas of the six tables** are `nK`. -/
theorem kaps_lenB (m : MachineState) (r : Reg → Word) :
    (ColumnKappasW.kaps m r [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5].length).length = nK :=
  kapsOf_len _ _ _ _

/-- **Table `j`'s opcode word is `j`** at a memory agreeing with `M` below `NEXT` there, the tables frozen at `MT`. -/
theorem opc_B {MT M X : MachineState} {B : Word} (hT : TabsT env MT B)
    (hTn : B.toNat + 480 ≤ (env.next MT).toNat) (hTm : (env.next MT).toNat ≤ (env.next M).toNat)
    (hK : Kb (env.next MT).toNat MT M) (hX : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a)
    {j : Nat} (hj : j < 6) : (X.getMem (B + BitVec.ofNat 64 (80 * j + 72))).toNat = j := by
  have := (env.next MT).isLt
  have e : (B + BitVec.ofNat 64 (80 * j + 72)).toNat = B.toNat + 80 * j + 72 := toNat_add_ofNat (by omega)
  rw [hX _ (by omega), hK _ (by omega), (hT j hj).2.2, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem ops_getB : ∀ j (h : j < [0, 1, 2, 3, 4, 5].length), [0, 1, 2, 3, 4, 5][j] = j := by decide

theorem fit1B {a b N O K S P H : Nat} (h1 : b ≤ a + 0) (h0 : a ≤ N + O) (hr : N + O + K + S + P ≤ H) :
    b + K ≤ H := by omega

theorem fit2B {a b c N O K S P H : Nat} (h1 : b ≤ a + 0) (h2 : c ≤ b + K) (h0 : a ≤ N + O)
    (hr : N + O + K + S + P ≤ H) : c + S ≤ H := by omega

theorem nx3B {a b c d N O K S : Nat} (h1 : b ≤ a + 0) (h2 : c ≤ b + K) (h3 : d ≤ c + S) (h0 : a ≤ N + O) :
    d ≤ N + O + K + S := by omega

set_option rv_sym.heap true in
/-- **From the outer loop's exit** (pc 630) to label 338 (pc 676) with no abort: `P338B` at `NEXT` at most
    `N1 + outerB 6 + ckB + stB`, the offsets (`sp + 0xd8`) `nK` long. -/
theorem mid_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needC needS : Nat} (hnK : 544 + needK ≤ need) (hnC : 544 + needC ≤ need) (hnS : 544 + needS ≤ need)
    (hks : ∀ hs, HoldsT env p L.keccakShape.idx needK (KeccakShapeB.PreB env hs)
      (fun r m r' m' => Spec.Layout.KeccakShape.Post hs r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hck : HoldsT env p L.columnKappas.idx needC
      (fun r m => ColumnKappasB.PreB env r m ∧ ColumnKappasW.PreF env [0, 1, 2, 3, 4, 5] r m)
      (fun r m r' m' => ColumnKappasW.PostF env [0, 1, 2, 3, 4, 5] r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ColumnKappasB.ckBudget r m) SretVecOut)
    (hsk : HoldsT env p L.stack.idx needS (StackB.PreB env)
      (fun r m r' m' => StackT.PostT env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + StackB.stBudget r m)
      (Spec.Whir.SretOut 32))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N1 : Nat} (hroom : N1 + outerB 6 + ckB + stB + plB ≤ env.heapEnd.toNat) (hrows : RowsB regs)
    (h676 : ∀ R M, P338B env top ret regs m (N1 + outerB 6 + ckB + stB) R M →
      (vecLen M (top + 18446744073709551288#64)).toNat = nK →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 676, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MSB env top ret regs m N1 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hc, hq, hl, r2, r19, hSF, hTM, hN⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hks' := ColumnKappasB.ks_anyB hks
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hFr := Fr.init hM
  obtain ⟨-, -, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hHb, hHl, hHc, hH63⟩, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := id hSF
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hT := fun _ : True => hT
  replace hTk := fun _ : True => hTk
  replace hN := fun _ : True => hN
  replace hroom := fun _ : True => hroom
  rv_introT r2
  rv_symT hp stop [676] with [hL, hnK, hnC, hnS] using [hks', hck, hsk]
  · rw [ck_eqB (by rw [up1, Tactic.rf_get_x12, w10])]
    exact fit1B hret1_16 (hN trivial) (hroom trivial)
  · intro j hj
    rw [w10] at hj
    rw [w38, opc_B (hT trivial) hTn hTm (hTk trivial) (fun a h => keep1_2 a (.inl h)) (by simpa using hj)]
    simpa using hj
  · intro j hj
    rw [w38, opc_B (hT trivial) hTn hTm (hTk trivial) (fun a h => keep1_2 a (.inl h)) (by simpa using hj),
      ops_getB j hj]
  all_goals
    have hV2 : VecT env m2 (top + 18446744073709551232#64) 8 :=
      ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
    have e1 : vecLen m2 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551248#64) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    have e2 : vecPtr m2 (top + 18446744073709551232#64) = m2.getMem (top + 18446744073709551240#64) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
    have hK2 : (m2.getMem (top + 18446744073709551248#64)).toNat = nK := by
      rw [← e1, hret2_23, kaps_lenB, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt nK_lt
    have hck2 := hret2_25
    rw [ck_eqB (by rw [up1, Tactic.rf_get_x12, w10])] at hck2
  · have := (FormReprT.vecT_buf hV2).1
    rw [e1, e2] at this; exact this
  · rw [st_eqB (by rw [up1, Tactic.rf_get_x12, hK2])]
    exact fit2B hret1_16 hck2 (hN trivial) (hroom trivial)
  have hst3 := hret3_25
  rw [st_eqB (by rw [up1, Tactic.rf_get_x12, hK2])] at hst3
  have ea : (top + 18446744073709551232#64).toNat = top.toNat - 384 := top_sub rfl (by omega)
  have eb : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hF1 := Fr.call hlim (hFr trivial) hret1_14 (fun a h => h.elim) (fun a ha _ => keep1_1 a ha) hret1_17 hret1_15
  have hF2 := Fr.call hlim hF1.1 hret2_14 (fun a h => by
      unfold SretVecOut InRange at h; rw [up1, Tactic.rf_get_x10] at h
      simp only [Layouts.Vec.byteSize] at h; omega)
    (fun a ha ho => keep2_1 a ha ho) hret2_26 hret2_15
  have hF3 := Fr.call hlim hF2.1 hret3_14 (fun a h => by
      unfold Spec.Whir.SretOut InRange at h; rw [up1, Tactic.rf_get_x10] at h; omega)
    (fun a ha ho => keep3_1 a ha ho) hret3_26 hret3_15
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
  refine h676 _ _ ⟨⟨M, MT, B, hc, hq, hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
    by rw [Tactic.rf_get_x24, w18], hSF trivial, hF3.1, hV3,
    by rw [Tactic.rf_get_x21, f2], by rw [Tactic.rf_get_x22, f1],
    ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩⟩,
    nx3B hret1_16 hck2 hst3 (hN trivial), by rw [f1, hK2]⟩ ?_
  rw [hret3_22, hK2]

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.mid_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.mid_okB
