/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsD1

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) from the second grind (instruction 348) to the lane
  weights (366): `VerifyLayerT.PartsD`'s parts re-run with values. `afterLocal` (`RunC`) cut at `grind_check`
  (`afterGc`) and at the sample (`afterBeta`, whose run always succeeds: `run_beta`). `DW`: the values every part
  of `PartsD` carries in memory (`mu`, `eq_z`, `eq_lane` at their frame headers, the first `sumcheck`'s point, `t`),
  kept across a part by `dw_keep`. `grinding_bits(2)` (`p696W`), `grind_check` through `GcF` (`p704W`, its `Err`
  `e718W` where the run fails), `beta`'s sample through `SmF` (`p724W`).

  ## Main definitions

  * `afterGc`, `afterBeta`, `DW`, `V704`, `V724`, `V732`

  ## Main results

  * `afterLocal_eq`, `run_gc2_none`, `run_gc2_some`, `run_sample2`, `lt_some`, `run_beta`, `dw_keep`, `dw_of`
  * `p696W`, `p704W`, `e718W`, `p724W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.RunC

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF GcS GcQ gcS gcQ gcW bits_word bits_lt)
open Rv64mc.Proof.Transcript.SumcheckW (SmF SmS SmQ smS smQ smW sm_pre)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-! ### The model after the second grind -/

/-- `verify_layer` after `beta`: the transposed weights and the result. Irreducible: unfolding it evaluates
    `linear_transpose`'s length check over `1600` elements. -/
@[irreducible] def afterBeta (mu point eqZ eqLane t : List E) (beta : E) : Model.TM KeccakClaim := do
  let weights ← Model.TM.ofOption (Model.linearTransposeRust (Model.nextWeightsRust eqZ eqLane beta))
  Pure.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), mu, point, weights⟩

/-- `verify_layer` after the second grind: `beta`, then `afterBeta`. -/
def afterGc (mu point eqZ eqLane t : List E) : Model.TM KeccakClaim := do
  let beta ← Model.TM.sample
  afterBeta mu point eqZ eqLane t beta

theorem afterLocal_eq (mu point eqZ eqLane t : List E) :
    afterLocal mu point eqZ eqLane t = (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 2)) >>=
      fun _ ↦ afterGc mu point eqZ eqLane t) := by
  unfold afterGc afterBeta; rfl

theorem run_gc2_none {mu point eqZ eqLane tv : List E} {t : Model.TState}
    (h : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 2))).run t = none) :
    (afterLocal mu point eqZ eqLane tv).run t = none := by
  rw [afterLocal_eq, StateT.run_bind, h]; rfl

theorem run_gc2_some {mu point eqZ eqLane tv : List E} {t t' : Model.TState}
    (h : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 2))).run t = some ((), t')) :
    (afterLocal mu point eqZ eqLane tv).run t = (afterGc mu point eqZ eqLane tv).run t' := by
  rw [afterLocal_eq, StateT.run_bind, h]; rfl

theorem run_sample2 {mu point eqZ eqLane tv : List E} {t : Model.TState} :
    (afterGc mu point eqZ eqLane tv).run t =
      (afterBeta mu point eqZ eqLane tv t.sponge.sample.1).run { t with sponge := t.sponge.sample.2 } := rfl

/-- The next weights have `1600` elements, so `linear_transpose` has a value. -/
theorem lt_some (eqZ eqLane : List E) (beta : E) :
    Model.linearTransposeRust (Model.nextWeightsRust eqZ eqLane beta) =
      some (keccakLinearTranspose (Model.nextWeightsRust eqZ eqLane beta)) :=
  Model.linearTransposeRust_eq (by simp [Model.nextWeightsRust])

/-- **`afterBeta` always succeeds**, keeping the transcript. -/
theorem run_beta (mu point eqZ eqLane tv : List E) (beta : E) (t : Model.TState) :
    (afterBeta mu point eqZ eqLane tv beta).run t =
      some (⟨tv.getD 0 0 + beta * (tv.getD 1 0 + beta * tv.getD 2 0), mu, point,
        keccakLinearTranspose (Model.nextWeightsRust eqZ eqLane beta)⟩, t) := by
  unfold afterBeta
  simp only [lt_some, Model.TM.ofOption]; rfl

/-! ### The values carried in memory -/

/-- **What `PartsD` carries in memory**: `mu`, `eq_z`, `eq_lane` at their frame headers, the first `sumcheck`'s
    point (capacity `s10`, pointer `s2`, its length at `sp`, not empty), `t` (pointer `s11`, three elements, live). -/
def DW (env : Env) (top : Word) (M : MachineState) (R : Reg → Word) (mu point eqZ eqLane tv : List E) : Prop :=
  MuW env M (top + 18446744073709550960#64) mu ∧ MuW env M (top + 18446744073709551008#64) eqZ ∧
    MuW env M (top + 18446744073709551032#64) eqLane ∧
    PtW env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) point ∧ point ≠ [] ∧
    EListAt M (R .x27) (tv.map Model.limbs) ∧ env.Live M (R .x27) (16 * tv.length) ∧ tv.length = 3

/-- A point of `PtW`, not empty, is live. -/
theorem ptW_live {env : Env} {M : MachineState} {cap ptr len : Word} {point : List E} (h : PtW env M cap ptr len point)
    (hne : point ≠ []) : env.Live M ptr (16 * point.length) := by
  obtain ⟨n, -, hle, -, -, -, hl⟩ := h
  have : point.length ≠ 0 := by simpa using hne
  rcases hl with h0 | hl
  · omega
  · unfold Env.Live at hl ⊢; have := Nat.mul_le_mul_left 16 hle; omega

/-- **`DW` kept** by a memory agreeing below `NEXT` and on `GW`'s frame words, `NEXT` not lower, the registers it
    names unchanged. -/
theorem dw_keep {env : Env} {top : Word} {M X : MachineState} {R R' : Reg → Word} {mu point eqZ eqLane tv : List E}
    (h : DW env top M R mu point eqZ eqLane tv) (hh : HeapKept env M X)
    (hw : ∀ a, GW top a → X.getMem a = M.getMem a) (htop : 720 ≤ top.toNat)
    (r26 : R' .x26 = R .x26) (r18 : R' .x18 = R .x18) (r27 : R' .x27 = R .x27) :
    DW env top X R' mu point eqZ eqLane tv := by
  obtain ⟨hmu, hez, hel, hpt, hne, htv, hlt, h3⟩ := h
  have := top.isLt
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have mk : ∀ {c : Word} {xs : List E}, MuW env M (top + c) xs → 2 ^ 64 - 720 ≤ c.toNat →
      c.toNat + 24 ≤ 2 ^ 64 →
      (∀ b : Word, (top + c).toNat ≤ b.toNat → b.toNat < (top + c).toNat + 24 → GW top b) →
      MuW env X (top + c) xs := fun {c xs} hm hc0 hc hg => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 := by rw [BitVec.toNat_add]; omega
    refine muW_keep hm (by omega) hh.1 fun b hb => ?_
    rcases hb with hb | hb
    · exact hh.2 b hb
    · exact hw b (hg b hb.1 hb.2)
  refine ⟨mk hmu (by decide) (by decide) fun b h1 h2 => ?_, mk hez (by decide) (by decide) fun b h1 h2 => ?_,
    mk hel (by decide) (by decide) fun b h1 h2 => ?_, ?_, hne, ?_, ?_, h3⟩
  · have : (top + 18446744073709550960#64).toNat = top.toNat - 656 := by tn
    unfold GW; omega
  · have : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
    unfold GW; omega
  · have : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    unfold GW; omega
  · have hl := ptW_live hpt hne
    obtain ⟨n, hc, hle, hlt', hlen, hE, hlv⟩ := hpt
    refine ⟨n, by rw [r26]; exact hc, hle, hlt', by rw [hw _ (.inl e0)]; exact hlen,
      by rw [r18]; exact hE.keep fun b hb => hh.2 b (by
        unfold Env.Live at hl; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega),
      ?_⟩
    · rcases hlv with h0 | hlv
      · exact .inl h0
      · exact .inr (by rw [r18]; unfold Env.Live at hlv ⊢; have := hh.1; omega)
  · rw [r27]; exact htv.keep fun b hb => hh.2 b (by
      unfold Env.Live at hlt; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega)
  · rw [r27]; unfold Env.Live at hlt ⊢; have := hh.1; omega

/-- The values after `grinding_bits(2)`: the rest `afterLocal`, `DW`. -/
def V704 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (tk : Model.TState), Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c
      (afterLocal mu point eqZ eqLane tv) tk ∧ DW env top M R mu point eqZ eqLane tv

/-- The values after `grind_check`: the rest `afterGc`, `DW`. -/
def V724 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (tk : Model.TState), Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c
      (afterGc mu point eqZ eqLane tv) tk ∧ DW env top M R mu point eqZ eqLane tv

/-- The values after `beta`'s sample: the rest `afterBeta`, `DW`, `beta` in `s1`, `a1`. -/
def V732 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (beta : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterBeta mu point eqZ eqLane tv beta) tk ∧
    DW env top M R mu point eqZ eqLane tv ∧ R .x9 = (Model.limbs beta).1 ∧ R .x11 = (Model.limbs beta).2

/-- **`V696` as `PartsD` carries it**: the point not empty, since the claim's is not. -/
theorem dw_of {env : Env} {top : Word} {regs : Reg → Word} {M : MachineState} {t : Model.TState}
    {c : KeccakClaim} {R : Reg → Word} (hV : V696 env top regs M t c R)
    (hne : c.point ≠ []) : V704 env top regs M t c R := by
  obtain ⟨mu, point, localPt, tv, tk, hrest, hmu, hpt, hpl, htv, -, h3, hez, hel, -, hlv⟩ := hV
  refine ⟨mu, point, _, _, tv, tk, hrest, hmu, hez, hel, hpt, fun h => hne ?_, htv, hlv, h3⟩
  rw [← List.length_eq_zero_iff, ← hpl, h, List.length_nil]

set_option rv_sym.heap true in
/-- **`grinding_bits(2)` with values** (instructions 348 to 351): its count in `a0`. -/
theorem p696W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 720 + needB ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, (G6 env ret top regs m R M ∧
      R .x10 = BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 2#64))) ∧ V704 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6 env ret top regs m R M ∧ V704 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, mu, point, eqZ, eqLane, tv, tk, hrest, hD⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hG (And.intro hB (And.intro hrest hD)))
  clear hG hB hrest hD
  rv_symT hp stop [704] with [hL, hlim] using [hgb]
  obtain ⟨hG, hB, hrest, hD⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
  refine hok _ _ ⟨⟨g6_keep hG hB1 hret1_14.1 (fun a ha => rd a (gw_frame ha)) (by omega)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, mu, point, eqZ, eqLane, tv, tk,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 (fun a h _ => rd a h) fun _ h => h.elim⟩,
    dw_keep hD hh (fun a ha => rd a (gw_frame ha)) (by omega) rfl rfl rfl⟩

set_option rv_sym.heap true in
/-- **`grind_check`'s `Err` with values** (instructions 359, 429 to 432): the run fails, and the result holds
    `Err`. -/
theorem e718W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetKW env p i Q ret top rest regs m t c) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 718, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x10) hB hC hlim (by omega) (by omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10 + 16#64) (v := R .x11) b1 hC hlim (by omega) (by omega)
  obtain ⟨b3, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b2 hC hlim (by omega) (by omega)
  refine hret _ _ ⟨⟨rfl, b3, fun h => absurd MachineState.getMem_setMem_eq h⟩, ?_⟩
  simp only [Spec.Keccak.VerifyLayer.Post, hnone, Layouts.ResultKeccakClaim.tagOffset, BitVec.add_zero]
  exact MachineState.getMem_setMem_eq

set_option rv_sym.heap true in
/-- **The second `grind_check` with values** (instructions 352 to 356) through its functional contract, then the
    branch on its result: `Err` (718) where the run fails, or the sample (724) with the rest `afterGc`. -/
theorem p704W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 720 + needG ≤ need) (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (herr : ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 718, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G6 env ret top regs m R M ∧ V724 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 724, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (G6 env ret top regs m R M ∧
      R .x10 = BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 2#64))) ∧ V704 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h10⟩, mu, point, eqZ, eqLane, tv, tk, hrest, hD⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hbits : ((R .x10 <<< 32) >>> 32).toNat = Model.grindingBitsRust (BitVec.ofNat 128 2) := by
    rw [h10]; exact bits_word 2#64
  have hlt : ((R .x10 <<< 32) >>> 32).toNat < 2 ^ 32 := bits_lt _
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hsT := hB.2.1.1
  have hgA := fun (_ : True) => And.intro hrest.2 (And.intro (proofSafe_sp (proofSafe_of_owned hB.2.2.1)
    (by omega : (top + 18446744073709550896#64).toNat ≤ top.toNat)) hlt)
  rv_introT hR
  have hX := PLift.up (And.intro hG (And.intro hrest (And.intro hD hbits)))
  clear hG hrest hD hbits h10 hlt
  rv_symT hp stop [718, 724] with [hL, hlim] using [gcW hgc tk]
  · exact hsT.2.2.2
  · obtain ⟨hTr, hPS, hlt⟩ := hgA trivial
    rw [gcS]
    simp only [GrindCheck.Pre, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact ⟨hTr, ⟨by omega, hC.tO.1.2⟩, hPS, hlt⟩
  all_goals
    obtain ⟨hG, hrest, hD, hbits⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_31 hret1_15
      (fun a ha => .inr (.inr (gc_out (by rg) ha))) keep1_1 hT1.1
    have hq := hret1_30
    rw [gcQ] at hq
    simp only [GrindCheck.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      Layouts.ResultUnit.Ok.tag, hbits] at hq
    have hh := heap_call hret1_14 hnM hlim fun a ha => by
      have := tr_out_ge hC.tO hT (gc_out (by rg) ha); omega
    have hgw := gw_tr hB hC.tO hlim (fun a ha => gc_out (by rg) ha) rd
    simp only [StateT.run] at hq
  all_goals
    rcases hg : Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 2)) tk with _ | ⟨⟨⟩, t2⟩ <;>
      rw [hg] at hq
  · exact absurd hc hq
  · exact hok _ _ ⟨g6_keep hG hB1 hret1_14.1 hgw (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      mu, point, eqZ, eqLane, tv, t2, ⟨hrest.1.trans (run_gc2_some (by rw [StateT.run, hg])), hq.2⟩,
      dw_keep hD hh hgw (by omega) rfl rfl rfl⟩
  · exact herr _ _ ⟨⟨⟨rfl, rfl⟩, hB1⟩, hrest.1.trans (run_gc2_none (by rw [StateT.run, hg]))⟩
  · exact absurd hq.1 hc

set_option rv_sym.heap true in
/-- **`beta`'s sample with values** (instructions 362 to 365) through `SmF`: `beta` in `s1` and `a1`, the
    transcript's sponge sampled, the rest `afterBeta`. -/
theorem p724W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need) (hsa : SmF env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G6 env ret top regs m R M ∧ V732 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 732, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G6 env ret top regs m R M ∧ V724 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 724, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, mu, point, eqZ, eqLane, tv, tk, hrest, hD⟩
  have hB := hG.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsT := hB.2.1.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsp : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hsP := sm_pre hrest.2 (top := top + 18446744073709550896#64) (by omega) hC.tO.1.2
  rv_introT hR
  have hX := PLift.up (And.intro hG (And.intro hB (And.intro hrest hD)))
  clear hG hB hrest hD
  rv_symT hp stop [732] with [hL, hlim] using [smW hsa tk.sponge]
  · exact hsT.2.2.2
  · exact hsP _ (by rg) (by rg)
  obtain ⟨hG, hB, hrest, hD⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_21 hret1_15
    (fun a ha => .inr (.inr (smp_out (by rg) ha))) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
  have hq := hret1_20
  rw [smQ] at hq
  simp only [Sample.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  have hh := heap_call hret1_14 hnM hlim fun a ha => by
    have := tr_out_ge hC.tO hT (smp_out (by rg) ha); omega
  have hgw := gw_tr hB hC.tO hlim (fun a ha => smp_out (by rg) ha) rd
  have hT3 := hrest.2.through (top := top) (s := tk.sponge.sample.2) (by rw [BitVec.add_zero]; exact hq.2.2)
    hC.tO.1.2 hT (proofSafe_of_owned hB.2.2.1) hh.1 hnM (by omega) fun b hb hb' => by
      rcases hb' with hb' | hb'
      · exact hh.2 b hb'
      · exact rd b (by omega) fun h => hb (by
          simpa only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hG.2.2.1] using h)
  exact hok _ _ ⟨g6_keep hG hB1 hret1_14.1 hgw (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    mu, point, eqZ, eqLane, tv, tk.sponge.sample.1, _, ⟨hrest.1.trans run_sample2, hT3⟩,
    dw_keep hD hh hgw (by omega) rfl rfl rfl, hq.1, hq.2.1⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.dw_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.dw_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.dw_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.dw_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p696W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p696W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e718W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e718W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p704W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p704W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p724W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p724W
