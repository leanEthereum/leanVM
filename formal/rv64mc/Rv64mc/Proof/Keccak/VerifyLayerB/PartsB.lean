/-
  Rv64mc.Proof.Keccak.VerifyLayerB.PartsB

  The parts of `verify_layer`'s no-abort proof (`VerifyLayerB`) from the first grind (instruction 153) to the second
  `sumcheck` (215), `VerifyLayerT.PartsB`'s with the callees' second contracts and heap use: `grinding_bits`
  (`p306B`), `grind_check` (`p314B`, its `Err` into the result `e328B`), the sample (`p336B`, giving the ground tag
  `0` back), `instance_weights` (`p344B`, `mu` of `16`), `kappa`'s sum (`p356B`), `poly_eval` (`p368B`), the
  equalities' `from_iter` (`p386B`, `p392B`, `n` elements) and the first `sumcheck` (`p404B`, its point of `n`
  elements, its `Err` into the result `e560B`); `partsBB` composes them. Each invariant is `VerifyLayerT`'s with
  `XB` (`NEXT` within the budgets so far and the tag `0`; between `grind_check` and the sample, the bound alone) and
  the lengths `G3B` reads.

  ## Main definitions

  * `H1N`, `H1B`, `HMB`, `HEB`

  ## Main results

  * `e328B`, `p306B`, `p314B`, `p336B`, `p344B`, `p356B`, `p368B`, `p386B`, `p392B`, `e560B`, `p404B`, `partsBB`
-/

import Rv64mc.Proof.Keccak.VerifyLayerB.Defs

namespace Rv64mc.Proof.Keccak.VerifyLayerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT (Ctx BaseM ClaimT G1 G3 H1 HM HE MuV ProdV EqV base_none base_call base_out3
  sponge_keep tag_keep vec_rd vec_rd' slot_in frame_not_tr claim_dw claim_keep claim_rdc sum_vec own_vec src_claim
  eq_vec)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- `H1`, `NEXT` within `cB` (between `grind_check` and the sample: no tag). -/
def H1N (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  H1 env ret top regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + cB

/-- `H1`, `XB` within `cB`. -/
def H1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  H1 env ret top regs m R M ∧ XB env regs m cB M

/-- `HM`, `XB` within `cC`, `mu`'s length `16` (at `sp + 0x50`). -/
def HMB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  HM env ret top regs m R M ∧ XB env regs m cC M ∧ (M.getMem (top + 18446744073709550976#64)).toNat = 16

/-- `HE`, `XB` within `cD n`, `mu`'s `16`, the equalities' length `n` (at `sp + 0x68`). -/
def HEB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  HE env ret top regs m R M ∧ XB env regs m (cD (nP regs m)) M ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16 ∧
    (M.getMem (top + 18446744073709551000#64)).toNat = nP regs m

set_option rv_sym.heap true in
/-- An `Err` (`s0 = -1`, `a0`, `a1`) into the result (`VerifyLayerT.e328`), to `ret_okB`'s return. -/
theorem e328B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x8 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h, fun h => absurd ?_ h⟩ <;>
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- An `Err` of `sumcheck` into the result (`VerifyLayerT.e560`), to `ret_okB`'s return. -/
theorem e560B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetB env p i Q ret top rest regs m) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 560, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h, fun h => absurd ?_ h⟩ <;>
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- `grinding_bits(46)` (`VerifyLayerT.p306`), `NEXT` and the tag kept. -/
theorem p306B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 720 + needB ≤ need) (hgb : GbW env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hB, hV⟩, hX0⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV hX0))
  clear hB hV hX0
  rv_symT hp stop [314] with [hL, hlim] using [hgb]
  obtain ⟨hB, hV, hX0⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hg := keep1_2 _ (tag_lt hC hB htop)
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩,
    xb_call (k := cB) (d := 0) hX0 hret1_17 (hg.trans hX0.2)⟩

set_option rv_sym.heap true in
/-- `grind_check` with no abort (`VerifyLayerT.p314`): no ground challenge waiting, the stream `Placed`; then the
    branch on its result. Three bits, so the tag is not known after it: `NEXT`'s bound alone is carried. -/
theorem p314B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 720 + needG ≤ need) (hgc : GcW env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
      R .x8 = 18446744073709551615#64) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, H1N env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hB, hV⟩, hX0⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsp := sp_at hCB hC hB hlim
  have hg := hX0.2
  have hN := hX0.1
  have hX := PLift.up hV
  clear hV hX0
  rv_symT hp stop [328, 336] with [hL, hlim] using [hgc]
  · exact hB.2.1.1.2.2.2
  all_goals
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_32 hret1_15 (fun a ha => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      exact .inr (.inr ha)) keep1_1 hT1.1
  · have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hV1 : ProdV env top m1 := by
      refine vec_rd' (k := 680) (c := 18446744073709550936#64) hX.down (by decide) (by decide) (by omega)
        hret1_14.1 rd ?_
      intro a h1 h2 h
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
      have q1 : top.toNat - 720 ≤ a.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
      have q2 : a.toNat < top.toNat := by omega
      exact frame_not_tr hC.tO hlim hnx q1 q2 h
    exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩, by omega⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩

set_option rv_sym.heap true in
/-- The sample with no abort (`VerifyLayerT.p336`): no ground challenge waiting after it. -/
theorem p336B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need) (hsa : SaW env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, H1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 344, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, H1N env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hN⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsT := hB.2.1.1
  have hoS := hB.2.2.1.sponge
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB hV)
  clear hB hV
  rv_symT hp stop [344] with [hL, hlim] using [hsa]
  · exact hsT.2.2.2
  obtain ⟨hB, hV⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_22 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
    exact .inr (.inr (.inl ha))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hV1 : ProdV env top m1 := by
    refine vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
    have q1 : top.toNat - 720 ≤ a.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
    have q2 : a.toNat < top.toNat := by omega
    exact frame_not_tr hC.tO hlim hnx q1 q2 (.inl h)
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩, by omega, hret1_20⟩

set_option rv_sym.heap true in
/-- `instance_weights(s)` with no abort into the frame (`VerifyLayerT.p344`): `MuV` of `16` elements, within
    `iwBudget`. -/
theorem p344B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI : Nat} (hnI : 720 + needI ≤ need) (hiw : IwW env p L.instanceWeights.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, HMB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 356, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, H1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 344, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hX0⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hfit := hCB.fit
  have hN := hX0.1
  have hc := c_vals (nP regs m)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV hX0))
  clear hB hV hX0
  rv_symT hp stop [356] with [hL, hlim] using [hiw]
  · simp only [Fits, InstanceWeightsB.iwBudget]
    omega
  obtain ⟨hB, hV, hX0⟩ := hX.down
  have hio : ∀ r a, Spec.Keccak.InstanceWeights.Out r M a → r .x10 = top + 18446744073709550960#64 →
      (top.toNat - 656 ≤ a.toNat ∧ a.toNat < top.toNat - 656 + 24) ∧
        (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := fun r a ha h10 => by
    unfold Spec.Keccak.InstanceWeights.Out at ha
    rw [h10] at ha
    exact slot_in (by decide) (by decide) (by decide) (by omega) ha
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (hio _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2)
      fun a ha => .inl (hio _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).2)
  have hV1 : ProdV env top m1 := by
    refine vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    have := (hio _ a h (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).1
    omega
  have hg := keep1_2 _ (tag_lt hC hB htop) fun h => tag_notIn (c := 18446744073709550960#64) (n := 24) hC hB hlim
    (by decide) (by decide) (by
      unfold Spec.Keccak.InstanceWeights.Out at h
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
      exact h)
  have hl := hret1_22
  simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hl
  exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩,
    xb_call (k := cB) (d := bIw) hX0 hret1_24 (hg.trans hX0.2), hl⟩

/-- A frame word `top + c` (`c = 2 ^ 64 - k`, `k ≤ 720`) read as before a call that kept the frame (`rd`). -/
private theorem fw_pb {M X : MachineState} {top c : Word} {k : Nat} (hck : c.toNat + k = 18446744073709551616)
    (hk : k ≤ 720) (htop : 720 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → X.getMem a = M.getMem a) :
    X.getMem (top + c) = M.getMem (top + c) :=
  rd _ (by rw [VerifyLayerT.fr hck (by omega)]; omega)

set_option rv_sym.heap true in
/-- `kappa = E::sum(mu)` (`VerifyLayerT.p356`), `NEXT` and the tag kept. -/
theorem p356B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hes : Transcript.SumcheckRoundPolyB.SumW env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HMB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 368, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HMB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 356, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, hX0, hl⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hes' := hes (M.getMem (top + 18446744073709550976#64))
  have hsv := sum_vec hmu hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsv
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hsv (And.intro hX0 hl)))))
  clear hB hV hmu hsv hX0 hl
  rv_symT hp stop [368] with [hL, hlim] using [hes']
  · exact hX.down.2.2.2.1
  obtain ⟨hB, hV, hmu, -, hX0, hl⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hg := keep1_2 _ (tag_lt hC hB htop)
  exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩, rfl⟩,
    vec_rd hmu (by decide) (by omega) hret1_14.1 rd⟩, xb_call (k := cC) (d := 0) hX0 hret1_16 (hg.trans hX0.2),
    by rw [fw_pb (k := 640) (by decide) (by decide) htop rd]; exact hl⟩

/-- `poly_eval`'s safety with its heap use (`PolyEvalSafeT.polySafe` over `PeW`). -/
private theorem polySafe_pb {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PeW env p i need) :
    HoldsT env p i need
      (fun regs m => Multilinear.OwnSliceT.OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, Multilinear.PolyEvalSafeT.preT_of_ownSlice hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', ⟨_, hnx⟩⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', ⟨trivial, hnx⟩⟩, hc⟩


set_option rv_sym.heap true in
/-- `poly_eval(product, s)` (`VerifyLayerT.p368`), `NEXT` and the tag kept. -/
theorem p368B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpe : PeW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HMB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HMB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 368, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, hX0, hl⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hpe' := polySafe_pb hpe
  have hos := own_vec (sp := top + 18446744073709550896#64) hV hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hos
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hos (And.intro hX0 hl)))))
  clear hB hV hmu hos hX0 hl
  rv_symT hp stop [386] with [hL, hlim] using [hpe']
  · exact hX.down.2.2.2.1
  obtain ⟨hB, hV, hmu, -, hX0, hl⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hg := keep1_2 _ (tag_lt hC hB htop)
  exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩, rfl⟩,
    vec_rd hmu (by decide) (by omega) hret1_14.1 rd⟩, xb_call (k := cC) (d := 0) hX0 hret1_16 (hg.trans hX0.2),
    by rw [fw_pb (k := 640) (by decide) (by decide) htop rd]; exact hl⟩

set_option rv_sym.heap true in
/-- The point's length read (`VerifyLayerT.p386`). -/
theorem p386B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HMB env ret top regs m R M ∧ R .x10 = M.getMem (regs .x15 + 40#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HMB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, hX0, hl⟩
  have hc0 := hB.1.2.1
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hX0 hl))))
  clear hB hV hmu hX0 hl
  rv_symT hp stop [392] with [hstk]
  obtain ⟨hB, hV, hmu, hX0, hl⟩ := hX.down
  exact hok _ _ ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB, hV⟩, rfl⟩, hmu⟩, hX0, hl⟩, rfl⟩

/-- A vector's elements as `from_iter`'s source: its byte length `16 len`. -/
private theorem src_len_pb {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (M.getMem (a + 8#64) + M.getMem (a + 16#64) <<< 4).toNat - (M.getMem (a + 8#64)).toNat =
      16 * (M.getMem (a + 16#64)).toNat := by
  obtain ⟨-, hl, hc⟩ := Layout.FormReprT.vecT_buf h
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hl
  rw [Runtime.VecHdrT.vecCap_eq] at hc
  have e4 : (M.getMem (a + 16#64) <<< 4).toNat = 16 * (M.getMem (a + 16#64)).toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have := (M.getMem (a + 8#64)).isLt
  rcases VerifyLayerT.vec_slice h hnx with h0 | ⟨-, hw, -⟩
  · rw [BitVec.toNat_add, e4, h0]; omega
  · have hlt := hw.lt
    rw [BitVec.toNat_add, e4]; omega

/-- `FromIterOptB`'s two conjuncts besides `FromIterPreT`, sealed so that the executor does not try them. -/
@[irreducible] private def FoX (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Fits env Runtime.FromIterOptB.fioBudget regs m ∧
    Runtime.WinB.Placed env m (regs .x11) ((regs .x12).toNat - (regs .x11).toNat)

/-- `FromIterOptB.fioBudget`, sealed. -/
@[irreducible] private def fioS (regs : Reg → Word) (m : MachineState) : Nat := Runtime.FromIterOptB.fioBudget regs m

/-- `FoW` with its extra conjuncts sealed. -/
private theorem foS {env : Env} {p : Lprog (Op Reg) Reg} {j need : Nat} (h : FoW env p j need) :
    HoldsT env p j need (fun regs m => Runtime.FromIterOptT.FromIterPreT env regs m ∧ FoX env regs m)
      (fun regs m r' m' => Runtime.FromIterOptT.FromIterPostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + fioS regs m) SretVecOut := by
  unfold FoX fioS; exact h

-- `rv_symT` over the call with `FromIterOptB`'s extra conjuncts exceeds the default.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- The equalities' `from_iter` with no abort into the frame (`VerifyLayerT.p392`): `EqV` of `n` elements, within
    `bFio n`; the point's buffer `Placed` (`vec_placed`, the point has `log_steps - 3 ≥ 1` elements). -/
theorem p392B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hfo : FoW env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, HEB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HMB env ret top regs m R M ∧ R .x10 = M.getMem (regs .x15 + 40#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, hX0, hl⟩, h10⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hsrc := src_claim hB hC (by omega)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hpv := (claim_keep hB hC (by omega)).2.2.2.1
  have hlen := src_len_pb hpv hnM
  have hpl := vec_placed hpv hnM (Nat.le_refl _)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlen hpl
  have h40 : (M.getMem (regs .x15 + 40#64)).toNat = nP regs m := by
    rw [claim_rdc hB hC (by omega) (c := 40#64) (by decide)]; rfl
  have hn1 : 1 ≤ nP regs m := by have := hCB.pl; have := hCB.l4; omega
  have hpl' : Runtime.WinB.Placed env M (M.getMem (regs .x15 + 32#64))
      ((M.getMem (regs .x15 + 32#64) + M.getMem (regs .x15 + 40#64) <<< 4).toNat -
        (M.getMem (regs .x15 + 32#64)).toNat) := by
    rw [hlen]; rcases hpl with h | h
    · omega
    · exact h
  have hY := PLift.up (And.intro hpl' (And.intro hlen (And.intro h40 hn1)))
  have hfo' := foS hfo
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h8 h10))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu (And.intro hsrc (And.intro hX0 hl)))))
  clear hB hV hmu hsrc hX0 hl hpv hpl hpl' hlen h40 hn1
  rv_symT hp stop [404] with [hL, hlim] using [hfo']
  · exact hX.down.2.2.2.1.1
  · exact hX.down.2.2.2.1.2.1
  · exact hX.down.2.2.2.1.2.2
  · obtain ⟨hpl', hlen, h40, hn1⟩ := hY.down
    have hN := hX.down.2.2.2.2.1.1
    have hfit := hCB.fit
    have hc := c_vals (nP regs m)
    unfold FoX
    simp only [Fits, Runtime.FromIterOptB.fioBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    refine ⟨?_, hpl'⟩
    rw [hlen, h40]
    omega
  obtain ⟨hB, hV, hmu, -, hX0, hl⟩ := hX.down
  obtain ⟨-, hlen, h40, -⟩ := hY.down
  have hso : ∀ r a, SretVecOut r M a → r .x10 = top + 18446744073709550984#64 →
      (top.toNat - 632 ≤ a.toNat ∧ a.toNat < top.toNat - 632 + 24) ∧
        (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := fun r a ha h10 => by
    unfold SretVecOut at ha
    rw [h10] at ha
    exact slot_in (by decide) (by decide) (by decide) (by omega) ha
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (hso _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2)
      fun a ha => .inl (hso _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).2)
  have hV1 : ProdV env top m1 := by
    refine vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    have := (hso _ a h (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).1
    omega
  have hmu1 : MuV env top m1 := by
    refine vec_rd' (k := 656) (c := 18446744073709550960#64) hmu (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    have := (hso _ a h (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).1
    omega
  have hg := keep1_2 _ (tag_lt hC hB htop) fun h => tag_notIn (c := 18446744073709550984#64) (n := 24) hC hB hlim
    (by decide) (by decide) (by
      unfold SretVecOut at h
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
      exact h)
  have hl1 : m1.getMem (top + 18446744073709550976#64) = M.getMem (top + 18446744073709550976#64) :=
    rd _ (by rw [VerifyLayerT.fr (k := 640) (by decide) (by omega)]; omega) fun h => by
      have := (hso _ _ h (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).1
      rw [VerifyLayerT.fr (k := 640) (by decide) (by omega)] at this
      omega
  have h22 := hret1_22
  simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h22
  have h24 := hret1_24
  unfold fioS at h24
  simp only [Runtime.FromIterOptB.fioBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h24
  rw [hlen, h40] at h24 h22
  have hN := hX0.1
  have hc := c_vals (nP regs m)
  exact hok _ _ ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩, hmu1⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, ⟨by omega, hg.trans hX0.2⟩,
    by rw [hl1]; exact hl, by omega⟩

set_option rv_sym.heap true in
/-- The first `sumcheck` with no abort (`VerifyLayerT.p404`): `n` rounds of count `3`, no ground challenge waiting,
    the stream `Placed`, within `bSc1 n`; then the branch on its tag: `Err` (instruction 280) or `G3B` (215), its point
    of `n` elements and the tag `0`. -/
theorem p404B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 720 + needC ≤ need) (hsc : OpenB.ScW env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 560, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G3B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HEB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, heq⟩, hX0, hl, hle⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have htop : 720 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hc0 hn0
  have hef := eq_vec heq hWM hnM
  have hsp := sp_at hCB hC hB hlim
  have hg := hX0.2
  have hY := PLift.up (And.intro hX0.1 (And.intro hl hle))
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hX := PLift.up (And.intro hV hmu)
  clear hV hmu heq hX0 hl hle
  rv_symT hp stop [560, 430] with [hL, hlim] using [hsc]
  · exact hB.2.1.1.2.2.2
  · obtain ⟨hN, -, hle⟩ := hY.down
    have hfit := hCB.fit
    have hcv := c_vals (nP regs m)
    simp only [Transcript.SumcheckB.scBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, srpS3]
    rw [hle]
    omega
  all_goals
    obtain ⟨hV, hmu⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    have hso : ∀ r a, Transcript.SumcheckT.Out r M a → r .x10 = top + 18446744073709551056#64 →
        r .x11 = regs .x11 → ((top.toNat - 560 ≤ a.toNat ∧ a.toNat < top.toNat - 560 + 40) ∧
          (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)) ∨
          InRange (regs .x11) Layouts.Sponge.byteSize a ∨
            a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun r a ha h10 h11 => by
      unfold Transcript.SumcheckT.Out NextScalar.Out at ha
      rw [h10, h11] at ha
      rcases ha with h | h | h
      · exact .inl (slot_in (by decide) (by decide) (by decide) (by omega) h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_33 hret1_15 (fun a ha => by
      rcases hso _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) with h | h | h
      · exact .inl h.2
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 hT1.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hno : ∀ a : Word, top.toNat - 656 ≤ a.toNat → a.toNat < top.toNat - 632 →
        ¬ Transcript.SumcheckT.Out (updReg (Tactic.rf (R .x0) L.s14.hi (top + 18446744073709550896#64) (R .x3)
          (R .x4) (R .x5) (R .x6) (R .x7) (18446744073709551615#64) (R .x9) (top + 18446744073709551056#64)
          (regs .x11) (R .x21) (R .x22) (3#64) (M.getMem (top + 18446744073709550992#64))
          (M.getMem (top + 18446744073709551000#64)) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22)
          (regs .x10) (R .x24) (regs .x11) (R .x26) (regs .x15) (R .x28) (R .x29) (R .x30) (R .x31)) .x1
          (L.base + 844#64)) M a := fun a h1 h2 h => by
      have q1 : top.toNat - 720 ≤ a.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
      have q2 : a.toNat < top.toNat := by omega
      rcases hso _ a h (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) with h | h | h
      · omega
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inl h)
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inr h)
    have hmu1 : MuV env top m1 :=
      vec_rd' (k := 656) (c := 18446744073709550960#64) hmu (by decide) (by decide) (by omega)
        hret1_14.1 rd fun a h1 h2 => hno a h1 (by omega)
  · exact herr _ _ ⟨⟨rfl, rfl⟩, hB1⟩
  · obtain ⟨hN, hl, hle⟩ := hY.down
    have hv := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc).1
    simp only [BitVec.reduceAdd] at hv
    have hlen := (hret1_30 hc).2
    simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hlen
    have h32 := hret1_32
    simp only [Transcript.SumcheckB.scBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, srpS3] at h32
    rw [hle] at h32
    have hl1 : m1.getMem (top + 18446744073709550976#64) = M.getMem (top + 18446744073709550976#64) :=
      rd _ (by rw [VerifyLayerT.fr (k := 640) (by decide) (by omega)]; omega)
        (hno _ (by rw [VerifyLayerT.fr (k := 640) (by decide) (by omega)]; omega)
          (by rw [VerifyLayerT.fr (k := 640) (by decide) (by omega)]; omega))
    have hcv := c_vals (nP regs m)
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, hv, hB1, hmu1⟩, ⟨by omega, hret1_31 hc⟩, by rw [hlen]; exact hle,
      by rw [hl1]; exact hl⟩

/-- **From the first grind (instruction 153) to the second `sumcheck` (215) with no abort**: the parts composed,
    every `Err` stored into the result and returned through `hret`. -/
theorem partsBB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needI needE needP needF needC : Nat} (hnB : 720 + needB ≤ need)
    (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need) (hnI : 720 + needI ≤ need) (hnE : 720 + needE ≤ need)
    (hnP : 720 + needP ≤ need) (hnF : 720 + needF ≤ need) (hnC : 720 + needC ≤ need)
    (hgb : GbW env p L.grindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SaW env p L.sample.idx needS) (hiw : IwW env p L.instanceWeights.idx needI)
    (hes : Transcript.SumcheckRoundPolyB.SumW env p L.sumCopiedIterE.idx needE)
    (hpe : PeW env p L.polyEval.idx needP)
    (hfo : FoW env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needF)
    (hsc : OpenB.ScW env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m) (hret : RetB env p i Q ret top rest regs m)
    (hG3 : ∀ R M, G3B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have k404 := p404B env p i L hp hL hnC hsc hstk hal hW hC hCB (e560B env p i L hp hlim hW hC hret) hG3
  have k386 := p386B env p i L hp hlim hal hW hC (p392B env p i L hp hL hnF hfo hstk hal hW hC hCB k404)
  have k344 := p344B env p i L hp hL hnI hiw hstk hal hW hC hCB
    (p356B env p i L hp hL hnE hes hstk hal hW hC (p368B env p i L hp hL hnP hpe hstk hal hW hC k386))
  exact p306B env p i L hp hL hnB hgb hstk hal hW hC (p314B env p i L hp hL hnG hgc hstk hal hW hC hCB
    (e328B env p i L hp hlim hW hC hret) (p336B env p i L hp hL hnS hsa hstk hal hW hC k344))

end Rv64mc.Proof.Keccak.VerifyLayerB

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerB.partsBB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerB.partsBB
