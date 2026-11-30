/-
  Rv64mc.Proof.WalkC.S7ED2

  The fifth sub-part of `walk`'s combined part `S7E` (template labels 606 to 632, `pb2E`): `WalkB.pb2X`'s run from
  `J606E`, `Layout::committed(QKECCAK)` (57) called through `WalkB.cmSealedX` at two layouts, the no-abort cut's
  (`B7`'s) and the ghost one (`FrF`'s), joined by `HoldsT.and_both`, with the frame kept but for the slot
  (`cmSealedE`). On `Err` the run fails (`runNone_cm`); on `Ok(q)` the rest is `verify_stacked_opening` with `q`
  (`runEq_cm`), its variables and index loaded (`f632_fin`).

  ## Main definitions

  * `CmPreE`, `CmPostE`

  ## Main results

  * `cmSealedE`, `f632_fin`, `pb2E`
-/

import Rv64mc.Proof.WalkC.S7ED1

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J606 J632 R7 K rd_ne rd_eq x192_out X192 CmPreS CmPostS)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Rest FrF CCs kOpen stackClaims slot lay)
open Rv64mc.Proof.WalkB (J606X J632X CmPreX CmPostX cmSealedX FK claims_below relink qk_res)
open Rv64mc.Spec.Layout (ResultPlacementAt)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## `committed` -/

/-- `committed`'s arguments at its call (label 609), sealed: `CmPreX` at the no-abort cut's layout `l` and at the
    ghost layout `gl`. -/
@[irreducible] def CmPreE (l gl : Model.LayoutRust) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  CmPreX l env ret top regs m r M' ∧ CmPreX gl env ret top regs m r M'

/-- After `committed`, sealed: `CmPostX` at both layouts, the frame kept but for the slot. -/
@[irreducible] def CmPostE (l gl : Model.LayoutRust) (env : Env) (ret top : Word) (regs : Reg → Word)
    (m : MachineState) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CmPostX l env ret top regs m r M' r' m' ∧ CmPostX gl env ret top regs m r M' r' m' ∧
    ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 560 ∨ top.toNat - 536 ≤ b.toNat) →
      m'.getMem b = M'.getMem b

/-- **`committed`'s contract at its call** (label 609) at two layouts, from `CmPreE` to `CmPostE`. -/
theorem cmSealedE (l gl : Model.LayoutRust) {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word}
    {regs : Reg → Word} {m : MachineState} (hcmF : Layout.CommittedT.specT env p j needC)
    (hcmW : HoldsT env p j needC (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (CmPreE l gl env ret top regs m) (CmPostE l gl env ret top regs m)
      Spec.Layout.Committed.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  refine Isa.TContract.mono ((cmSealedX l (ret := ret) hcmF hcmW hC hlim htop hal).and_both
    ((cmSealedX gl (ret := ret) hcmF hcmW hC hlim htop hal).mono_stop (Stop' := AbortStop)
      fun _ _ _ _ _ h => h.elim))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
      ⟨⟨he, h2', h3', h4', by unfold CmPreE at hcp; exact hcp, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP1, hP2⟩, hc⟩ => ⟨⟨ha, hf, hst, ?_⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  unfold CmPreE CmPreX CmPreS at hcp
  obtain ⟨⟨⟨e2, e10, -⟩, -⟩, -⟩ := hcp
  have e2' : top' = sp top := he2.symm.trans e2
  subst e2'
  unfold CmPostE
  refine ⟨hP1, hP2, fun b h1 h2 => hf.getMem_above (by omega) (by rw [hsp]; exact h1) fun ho => ?_⟩
  unfold Spec.Layout.Committed.Out InRange at ho
  rw [e10, es] at ho
  simp only [Layouts.ResultPlacement.byteSize] at ho
  omega

/-! ## `F632` -/

/-- **`F632` after `committed` returned `Ok`**: `F606`'s components kept (the frame but the slot), the placement the
    ghost layout's committed column, its variables (`s11`) and index (`s10`) loaded from the slot. -/
theorem f632_fin {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top : Word}
    {regs R R' : Reg → Word} {m M Y : MachineState} {g : Gh} {cl : List ColumnClaim} {s : Model.SummaryRust}
    {t : Model.TState} {rt : E} {rw : Model.RingWeightRust} (hC : Ctx env top regs m)
    (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 8 = 0)
    (hq : M.getMem (lay top + 144#64) = regs .x11)
    (hRn : RunEq bc pi pf (Model.TM.ofOption (g.layout.committed 4) >>= fun q =>
      kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) t)
    (hS : St7 env bc top M g cl t (R .x22))
    (hW : Wt7 env M rt rw (R .x23) (R .x21) (R .x24) (M.getMem (top + 18446744073709551408#64))
      (M.getMem (top + 18446744073709551416#64)) (R .x25) (M.getMem (top + 18446744073709551392#64))
      (M.getMem (top + 18446744073709551400#64))) (hA : WalkT.Agree env top M Y)
    (hk : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 560 ∨ top.toNat - 536 ≤ b.toNat) →
      Y.getMem b = M.getMem b)
    (hr : ResultPlacementAt Y (slot top) (g.layout.placements.getD 4 none))
    (h0 : Y.getMem (top + 18446744073709551056#64) = 0#64)
    (h22 : R' .x22 = R .x22) (h23 : R' .x23 = R .x23) (h21 : R' .x21 = R .x21) (h24 : R' .x24 = R .x24)
    (h25 : R' .x25 = R .x25) (h27 : R' .x27 = Y.getMem (top + 18446744073709551064#64))
    (h26 : R' .x26 = Y.getMem (top + 18446744073709551072#64)) :
    F632 env bc pi pf top R' Y := by
  have hl := env.layout
  have hG := hS.2.1
  have hS' := hS.keep hC hAl hB hlim hal hq hA fun b hb => hk b (by unfold KW7 FrW at hb; omega)
    (by unfold KW7 FrW at hb; omega)
  have hW' := hW.keep ⟨hA.next, hA.below⟩
  cases hq4 : g.layout.placements.getD 4 none with
  | none =>
    rw [hq4] at hr
    exfalso
    have := hr.1
    simp only [slot, Layouts.ResultPlacement.tagOffset, Layouts.ResultPlacement.Err.tag, BitVec.add_zero] at this
    rw [h0] at this
    exact absurd this (by decide)
  | some q =>
    rw [hq4] at hr
    obtain ⟨-, hv, hi⟩ := hr
    simp only [slot, Layouts.ResultPlacement.Ok.f0, Layouts.Placement.variables, Layouts.Placement.index,
      Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at hv hi
    have hvq := committed_vars hG (by unfold Model.LayoutRust.committed; exact hq4)
    refine ⟨g, cl, s, t, rt, rw, q, runEq_cm hRn (by unfold Model.LayoutRust.committed; exact hq4), ?_, ?_,
      by rw [h27, hv], by omega, by rw [h26, hi]⟩
    · rw [h22]; exact hS'
    · rw [h23, h21, h24, h25, hk _ (by tn) (.inr (by tn)), hk _ (by tn) (.inr (by tn)), hk _ (by tn) (.inr (by tn)),
        hk _ (by tn) (.inr (by tn))]
      exact hW'

/-- **Labels 606 to 632**, combined: `committed`; its `Err` into the result and `X192C` (the run fails), else
    `J632E`. -/
theorem pb2E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1264 + needC ≤ need) (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (WalkB.CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out) :
    PartC env p i need 1212 J606E [(1264, J632E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g632 : Goes env p i Q ret top rest regs m 1264 (J632E bc pi pf) := houts (1264, J632E) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  clear houts hF
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hs, v1, v2⟩, hx11, hx12, hb7⟩, hFk⟩ := hI
  obtain ⟨-, l, bc', hOkl, -, hBl, hKl, -, -⟩ := id hb7
  obtain ⟨g, cl, s, t, rt, rw, hRn, hS, hWt⟩ := hFk
  obtain ⟨lmw, hLW⟩ := hR7.1.1
  have hq : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hgB : ∃ bcg, BuiltLayoutAt env M (lay top) g.layout bcg := ⟨bc, hS.2.2.1.1⟩
  clear hLW
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hcm' := cmSealedE l g.layout (ret := ret) hcmF hcmW hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hs (And.intro v1 (And.intro v2
    (And.intro hb7 (And.intro hBl (And.intro hKl (And.intro hx11 (And.intro hx12 hgB)))))))))))
  have hY := PLift.up (And.intro hRn (And.intro hS (And.intro hWt hq)))
  replace hC := fun (_ : True) => hC
  replace hAl := fun (_ : True) => hAl
  clear hB hO hR7 hs v1 v2 hb7 hBl hKl hx11 hx12 hCB hgB hRn hS hWt hq
  rv_introT hR'
  rv_symT hp stop [1264, 384] with [hL, hlim] using [hcm']
  · obtain ⟨hB, hO, hR7, hs, v1, v2, -, hBl, -, hx11, hx12, hgB⟩ := hX.down
    unfold CmPreE CmPreX CmPreS
    exact ⟨⟨⟨rfl, rfl, hs, hB, hO, hR7, v1, v2⟩, hx11, hx12, rfl, bc', hBl⟩,
      ⟨⟨rfl, rfl, hs, hB, hO, hR7, v1, v2⟩, hx11, hx12, rfl, hgB⟩⟩
  all_goals
    unfold CmPostE at hret1_16
    obtain ⟨hret1_16, hgp, hk⟩ := hret1_16
    unfold CmPostX at hret1_16 hgp
    obtain ⟨hcp, hfk, hnn, k3c8, k3d0, k428, hres⟩ := hret1_16
    obtain ⟨-, -, -, -, -, -, hgres⟩ := hgp
    unfold CmPostS at hcp
    obtain ⟨bB, bO, bR, b1, b2⟩ := hcp
  · obtain ⟨hB0, -, hR70, -, -, -, hb7, -, hKl, -, -, -⟩ := hX.down
    obtain ⟨hRn, hS, hWt, hq⟩ := hY.down
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB0.2.2.2
    have hbl := claims_below hR70.2.2
    have hBm := hKl _ (hfk.relB (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)))
    obtain ⟨xv, xle⟩ := qk_res hOkl hres (by simpa using hc)
    refine g632 _ _ ⟨⟨⟨⟨rfl, rfl, bB, bO⟩, bR, h0, b1, b2⟩, ?_⟩, ?_⟩
    · rw [k3c8, k3d0]
      refine hb7.keep (hfk.relB _ _) (hfk.tb (hC trivial) hnm h328 hb7.1 (by have := hb7.1.2.2; omega))
        hfk.2.2.2.2.1 fun l' bc' hOk' hB' ⟨⟨h160, hcm⟩, h428⟩ => ?_
      obtain ⟨es, eh⟩ := relink hBm hB' hOkl hOk'
      have ek : l.keccak = l'.keccak := by rw [hOkl.ok.keccak.1, hOk'.ok.keccak.1, eh]
      refine ⟨⟨h160, ?_⟩, by rw [k428]; exact h428, ?_, by rw [← ek, ← es]; exact xle⟩
      · rw [k3d0]; exact hcm.keep hbl hfk.1.2
      · simp only [BitVec.add_assoc, BitVec.reduceAdd] at xv
        rw [Tactic.rf_get_x27, ← ek]; exact xv
    · exact f632_fin (hC trivial) (hAl trivial) hB0 hlim (by omega) hq hRn hS hWt
        ⟨hfk.1.1, hfk.1.2, hfk.2.1⟩ hk hgres (by simpa using hc) (by rw [Tactic.rf_get_x22])
        (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x21]) (by rw [Tactic.rf_get_x24])
        (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x27]) (by rw [Tactic.rf_get_x26])
  · refine g192 _ _ ⟨x192_out bB bR.1 bR.2.1 (hC trivial) hlim rfl, retW_err3 ?_⟩
    obtain ⟨hRn, -⟩ := hY.down
    refine runNone_cm hRn ?_
    unfold Model.LayoutRust.committed
    revert hgres
    cases g.layout.placements.getD 4 none with
    | none => intro _; rfl
    | some q =>
      intro h
      exfalso
      simp only [ResultPlacementAt, Layouts.ResultPlacement.tagOffset, Layouts.ResultPlacement.Ok.tag,
        BitVec.add_zero] at h
      exact hc h.1

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.cmSealedE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.cmSealedE

/-- info: 'Rv64mc.Proof.WalkC.pb2E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.pb2E
