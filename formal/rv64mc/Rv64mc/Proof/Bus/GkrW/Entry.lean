/-
  Rv64mc.Proof.Bus.GkrW.Entry

  From the prologue (instruction 14) of `verify_gkr_grand_products` to the layer loop's head with values
  (`GkrT.Entry`'s `ent_ok`, `HInvF`): the first root (`ent1_okF`, `next_scalar` from the entry's state `t`), then
  from instruction 25 (`E2F`, the first root `x1` in `(x19, x20)` and the transcript after it at `t1`) the second
  root, `alloc(48)` and the values `[x1, x1, count]` (`ent2_okF`), then the depth `0`'s `Ok` (`OInvF`) or
  `grinding_bits(2)` and the loop's head (`HInvF`). A failing `next_scalar` goes to an error's stores (`XInvF`).

  ## Main definitions

  * `EInvF`, `E2F`

  ## Main results

  * `ent2_okF`, `ent_okF`
-/

import Rv64mc.Proof.Bus.GkrW.EntryLem

namespace Rv64mc.Proof.Bus.GkrW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM EInv NsPre NsPost Vals6 base_none base_slot vals6 slOk_empty)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After the prologue with values** (instruction 14): `EInv`, the transcript at the entry's state. -/
def EInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  EInv env ret top regs m R M ∧ TrW env t regs M t

/-- **After the first root** (instruction 25): the stack pointer, the result `x8`, the depth `x9`, the transcript
    `x18`, the root `x1`'s limbs in `(x19, x20)`, `BaseM`, the transcript at `t1`, the state after the root. -/
def E2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (x1 : E)
    (t1 : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551200#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧ R .x18 = regs .x12 ∧
    R .x19 = (Model.limbs x1).1 ∧ R .x20 = (Model.limbs x1).2 ∧ BaseM env ret top regs m M ∧
    TrW env t regs M t1 ∧ Model.TM.nextScalar.run t = some (x1, t1)

set_option rv_sym.heap true in
/-- **From the first root to the loop's head**: the second root, the values, the depth `0`'s `Ok`, or the head. -/
theorem ent2_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hfin : ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hhead : ∀ R M, HInvF env ret top regs m t (regs .x11) R M → env.Live M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) {x1 : E} {t1 : Model.TState} :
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
    exact okr_okF env p i L hp hstk (by omega) hW hC hS h2 hfin _ _ ⟨⟨rfl, rfl, bV,
      ⟨.inl rfl, Nat.le_refl _, show (0#64).toNat * 16 < 2 ^ 63 by decide⟩, hv⟩, [], [x1, x1, x2], t2,
      g_zero h1 h2s hc e344 e352, hTV, ⟨elist_nil, .inl rfl⟩, ⟨⟨rfl, hEV⟩, .inr hFV⟩⟩
  · obtain ⟨x2, t2, h2s⟩ : ∃ x2 t2, Model.TM.nextScalar.run t1 = some (x2, t2) := by
      cases hr : Model.TM.nextScalar.run t1 with
      | none => exact absurd (ns_none hret1_16 rfl hr) (by rw [hc_1]; decide)
      | some r => exact ⟨r.1, r.2, rfl⟩
    obtain ⟨-, e344, e352, hT2⟩ := ns_some hret1_16 rfl rfl h2s
    have b1 := ns_base hret1_16
    obtain ⟨b2, k2⟩ := base_none b1 hlim hret2_14 hret2_19 hret2_15 keep2_1
    have hn1 := b1.1.1.1
    have hge0 := hW.next_ge
    have hlay := env.layout
    simp only [BitVec.toNat_ofNat] at hret2_18
    obtain ⟨bV, hv, hTV, hnV, hEV, -⟩ := vals_okF (x1 := x1) hS h2 hC.tO hlim b1 b2 k2 hret2_16 (by omega) hret2_17
      (by omega) hT2 ((nextScalar_proof h2s).trans (nextScalar_proof h1)) e344 e352
    obtain ⟨b5, k5⟩ := base_none bV hlim hret4_14 hret4_17 hret4_15 keep4_1
    obtain ⟨b6, n6⟩ := base_slot (a := top + 18446744073709551248#64) (v := 9223372036854775800#64) hC.tO b5 hlim
      (by tn) (by tn)
    obtain ⟨b7, n7⟩ := base_slot (a := top + 18446744073709551256#64)
      (v := BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 2#64)) <<< 32 >>> 32) hC.tO b6 hlim (by tn) (by tn)
    have hnx2 := b2.1.1.2.1
    have hT1 := hS.2.1
    rw [h2] at hT1
    unfold InFrame at hT1
    simp only [Layouts.Transcript.byteSize] at hT1
    refine hhead _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hc, b7, ?_, ⟨3#64, hv.mono ?_⟩, slOk_empty⟩, gb0, ?_,
      [x1, x1, x2], [], t2, g_head h1 h2s e344 e352,
      ⟨tr_reG hS h2 (by omega) b7 hTV.1 hTV.2 fun e he => ?_, hTV.2⟩, ⟨rfl, hEV.keep fun e he => ?_⟩, elist_nil⟩ ?_
    · rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
    · rw [n7, n6]; exact hret4_14.1
    · rw [MachineState.getMem_setMem_eq]; exact gb0
    · unfold InRange at he
      simp only [Layouts.Transcript.byteSize] at he
      rw [slots2_get (by omega) _ _ e (.inr (by omega)), k5 e (.inr (by omega))]
    · simp only [InRange, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Layouts.E.byteSize] at he
      rw [slots2_get (by omega) _ _ e (.inl (by omega)), k5 e (.inl (by rw [hnV]; omega))]
    · unfold Env.Live
      have := b7.1.1.1
      show 8 + 16 * 0 ≤ _
      omega
  · have hnone : Model.TM.nextScalar.run t1 = none := by
      cases hr : Model.TM.nextScalar.run t1 with
      | none => rfl
      | some r => exact absurd (ns_some hret1_16 rfl rfl hr).1 hc
    exact err_okF env p i L hp hstk (by omega) hW h16 hC hfin 70 (by omega) _ _
      ⟨⟨rfl, rfl, ns_base hret1_16⟩, g_none2 h1 hnone⟩

set_option rv_sym.heap true in
/-- **From the prologue to the loop's head with values**: the first root, then `ent2_okF`, or an error. -/
theorem ent_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hfin : ∀ R M, FInvF env ret top regs m t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hhead : ∀ R M, HInvF env ret top regs m t (regs .x11) R M → env.Live M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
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
    exact err_okF env p i L hp hstk (by omega) hW h16 hC hfin 70 (by omega) _ _
      ⟨⟨rfl, rfl, ns_base hret1_16⟩, g_none1 hnone⟩
  · obtain ⟨x1, t1, h1⟩ : ∃ x1 t1, Model.TM.nextScalar.run t = some (x1, t1) := by
      cases hr : Model.TM.nextScalar.run t with
      | none => exact absurd (ns_none hret1_16 rfl hr) (by rw [hc]; decide)
      | some r => exact ⟨r.1, r.2, rfl⟩
    obtain ⟨-, e344, e352, hT1⟩ := ns_some hret1_16 rfl rfl h1
    exact ent2_okF env p i L hp hL hnS hnA hnG hnP hns hnsP hal hgb hpn hstop hstk h16 hW hC hS h2 hfin hhead _ _
      ⟨rfl, rfl, rfl, rfl, e344, e352, ns_base hret1_16, ⟨hT1, nextScalar_proof h1⟩, h1⟩

end Rv64mc.Proof.Bus.GkrW

/-- info: 'Rv64mc.Proof.Bus.GkrW.ent_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrW.ent_okF
