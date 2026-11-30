/-
  Rv64mc.Proof.Bus.GkrL.Entry

  `GkrW.Entry` at depth `0` when the mirror returns (`G t regs ≠ none`), with `LivePt` carried to the epilogue: the
  first root (`entL`), then the second root, `alloc(48)`, the values and the `Ok` (`ent2L`), whose point is
  `Vec::new()`, of pointer `8` below `NEXT` (`okrL`). The loop's head is refuted by the depth (`HInv`'s
  `layer ≠ 0`), the error paths by the mirror's `some`.

  ## Main results

  * `ent2L`, `entL`
-/

import Rv64mc.Proof.Bus.GkrW.Entry
import Rv64mc.Proof.Bus.GkrL.Fin

namespace Rv64mc.Proof.Bus.GkrL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Bus.GkrW
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM EInv NsPre NsPost Vals6 base_none base_slot vals6 slOk_empty)
open Rv64mc.Proof.Bus.BusBalW.Head (LivePt)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option rv_sym.heap true in
/-- **From the first root to the `Ok` at depth `0`** (`GkrW.ent2_okF`), `LivePt` carried: the point `Vec::new()`'s
    dangling pointer `8` is below `NEXT`. The head is refuted by the depth, the error by the mirror's `some`. -/
theorem ent2L (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needA needG needP : Nat} (hnS : 416 + needS ≤ need) (hnA : 416 + needA ≤ need)
    (hnG : 416 + needG ≤ need) (hnP : 416 + needP ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hpn : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvF env ret top regs m t R M → LivePt env t regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hd : regs .x11 = 0#64) (hGn : G t regs ≠ none) {x1 : E} {t1 : Model.TState} :
    ∀ R M, E2F env ret top regs m t x1 t1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2r, h8, h9, h18, h19, h20, hB, hT, h1⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hns' := ns_sealedF (ret := ret) hns hnsP hS h2 hC.tO hlim hW.top_le h16 t1
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
    R .x18 = regs .x12 ∧ R .x19 = (Model.limbs x1).1 ∧ R .x20 = (Model.limbs x1).2 := ⟨h2r, h8, h9, h18, h19, h20⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hX := PLift.up (And.intro hB hT)
  clear hB hT h2r h8 h9 h18 h19 h20
  rv_introT hR
  rv_symT hp stop [70, 162, 814] with [hL, hlim] using [hns', hac, hgb, hpn]
  · unfold NsPreF NsPre; exact ⟨⟨rfl, rfl, rfl, hX.down.1⟩, hX.down.2.1⟩
  · obtain ⟨x2, t2, h2s⟩ : ∃ x2 t2, Model.TM.nextScalar.run t1 = some (x2, t2) := by
      cases hr : Model.TM.nextScalar.run t1 with
      | none => exact absurd (ns_none hret1_16 rfl hr) (by rw [hc_1]; decide)
      | some r => exact ⟨r.1, r.2, rfl⟩
    obtain ⟨-, e344, e352, hT2⟩ := ns_some hret1_16 rfl rfl h2s
    have b1 := ns_base hret1_16
    obtain ⟨b2, k2⟩ := base_none b1 hlim hret2_14 hret2_19 hret2_15 keep2_1
    have hn1 := b1.1.1.1
    have hge0 := hW.next_ge
    simp only [BitVec.toNat_ofNat] at hret2_18
    obtain ⟨bV, hv, hTV, -, hEV, hFV⟩ := vals_okF (x1 := x1) hS h2 hC.tO hlim b1 b2 k2 hret2_16 (by omega) hret2_17
      (by omega) hT2 ((nextScalar_proof h2s).trans (nextScalar_proof h1)) e344 e352
    exact okrL env p i L hp hstk (by omega) hW hC hS h2 hfin _ _ ⟨⟨rfl, rfl, bV,
      ⟨.inl rfl, Nat.le_refl _, show (0#64).toNat * 16 < 2 ^ 63 by decide⟩, hv⟩, [], [x1, x1, x2], t2,
      g_zero h1 h2s hc e344 e352, hTV, ⟨elist_nil, .inl rfl⟩, ⟨⟨rfl, hEV⟩, .inr hFV⟩⟩
      (show env.Live _ 8#64 (16 * (0#64).toNat) from
        Nat.le_trans (by decide) (Nat.le_trans hW.next_ge bV.1.1.1))
  · exact absurd hd hc
  · have hnone : Model.TM.nextScalar.run t1 = none := by
      cases hr : Model.TM.nextScalar.run t1 with
      | none => rfl
      | some r => exact absurd (ns_some hret1_16 rfl rfl hr).1 hc
    exact absurd (g_none2 h1 hnone) hGn

set_option rv_sym.heap true in
/-- **From the prologue at depth `0`** (`GkrW.ent_okF`): the first root, then `ent2L`; the error refuted. -/
theorem entL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needA needG needP : Nat} (hnS : 416 + needS ≤ need) (hnA : 416 + needA ≤ need)
    (hnG : 416 + needG ≤ need) (hnP : 416 + needP ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hpn : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : Spec.Bus.VerifyGkr.Pre env t regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvF env ret top regs m t R M → LivePt env t regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hd : regs .x11 = 0#64) (hGn : G t regs ≠ none) :
    ∀ R M, EInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2r, h10, h11, h12, hB⟩, hT⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hns' := ns_sealedF (ret := ret) hns hnsP hS h2 hC.tO hlim hW.top_le h16 t
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 := ⟨h2r, h10, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hT)
  clear hB hT h2r h10 h11 h12
  rv_introT hR
  rv_symT hp stop [50, 70] with [hL, hlim] using [hns']
  · unfold NsPreF NsPre; exact ⟨⟨rfl, rfl, rfl, hX.down.1⟩, hX.down.2.1⟩
  · have hnone : Model.TM.nextScalar.run t = none := by
      cases hr : Model.TM.nextScalar.run t with
      | none => rfl
      | some r => exact absurd (ns_some hret1_16 rfl rfl hr).1 hc
    exact absurd (g_none1 hnone) hGn
  · obtain ⟨x1, t1, h1⟩ : ∃ x1 t1, Model.TM.nextScalar.run t = some (x1, t1) := by
      cases hr : Model.TM.nextScalar.run t with
      | none => exact absurd (ns_none hret1_16 rfl hr) (by rw [hc]; decide)
      | some r => exact ⟨r.1, r.2, rfl⟩
    obtain ⟨-, e344, e352, hT1⟩ := ns_some hret1_16 rfl rfl h1
    exact ent2L env p i L hp hL hnS hnA hnG hnP hns hnsP hal hgb hpn hstop hstk h16 hW hC hS h2 hfin hd hGn _ _
      ⟨rfl, rfl, rfl, rfl, e344, e352, ns_base hret1_16, ⟨hT1, nextScalar_proof h1⟩, h1⟩

end Rv64mc.Proof.Bus.GkrL

/-- info: 'Rv64mc.Proof.Bus.GkrL.entL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrL.entL
