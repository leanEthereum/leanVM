/-
  Rv64mc.Proof.Keccak.VerifyLayerW.Check

  The end of `verify_layer`'s checked branch with values (`Proof/Keccak/VerifyLayerW`), `VerifyLayerT/Iota`'s parts
  re-run: `claim.mu`'s words (`p260W`, `p264W`), `kappa = E::sum(claim.mu)` through `Table/Field.eSumCopied`'s
  contract combined with `ESumCopiedSafeT`'s by `HoldsT.of_holds_out` (`p266W`), `iota * kappa` through `E::mul`
  (`p274W`), and the product check against `claim.value`, a limb at a time (`p286W`, `p294W`): where a limb differs the
  run fails (`run_check`) and the result holds `Err` (`e548W`); where both agree the rest is `afterCheck pr` from the
  same transcript, at the grind (instruction 153) where the unchecked branch joins.

  ## Main definitions

  * `FnTS`, `checkSum`, `IotaV`, `S264W`, `S266W`, `S274W`, `S286W`, `S294W`

  ## Main results

  * `run_check`, `eq_of_limbs`, `limbs_checkSum`, `value_at`
  * `p260W`, `p264W`, `p266W`, `p274W`, `p286W`, `p294W`, `e548W`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.Loop
import Rv64mc.Spec.Field.ESum
import Rv64mc.Proof.Field.ESumCopiedSafeT

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word read as before a call (`rd`, from `top - 720`) with no store since. -/
local macro "kept0 " rd:term : tactic =>
  `(tactic| (
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact $rd:term _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- Step 1's checked sum: the projected value plus `iota` times `sum(mu)`. -/
abbrev checkSum (regs : Reg → Word) (c : KeccakClaim) (pr : List E) : E :=
  Model.projectedRust c.mu pr + Model.iotaRust (shOf regs) (regs .x14).toNat c * Model.sumRust c.mu

/-- **The run at the check**: from the rest `afterProduct pr` at a checked `t1`, the run is `afterCheck pr`'s from
    `t1` where the check holds and fails where it does not. -/
theorem run_check {regs : Reg → Word} {c : KeccakClaim} {pr : List E} {t t1 : Model.TState}
    (h : (VL regs c).run t = (afterProduct (shOf regs) (regs .x14).toNat c pr).run t1) (hck : t1.checked = true) :
    (VL regs c).run t = if checkSum regs c pr = c.value then (afterCheck c pr).run t1 else none := by
  rw [h, afterProduct_checked hck, checkProd, show StateT.run (Model.TM.require (checkSum regs c pr = c.value)) t1 =
    if checkSum regs c pr = c.value then some ((), t1) else none from rfl]
  by_cases hc : checkSum regs c pr = c.value <;> simp [hc]

/-- Elements with equal limbs are equal. -/
theorem eq_of_limbs {x z : E} (h1 : (Model.limbs x).1 = (Model.limbs z).1)
    (h2 : (Model.limbs x).2 = (Model.limbs z).2) :
    x = z := by
  rw [← Model.ofLimbsW_limbs x, ← Model.ofLimbsW_limbs z]
  exact congrArg Model.ofLimbsW (Prod.ext h1 h2)

/-- `iota` in `s8`, `s7`. -/
def IotaV (regs : Reg → Word) (c : KeccakClaim) (R : Reg → Word) : Prop :=
  R .x24 = (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c)).1 ∧
    R .x23 = (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c)).2

set_option rv_sym.heap true in
/-- **`Err(KeccakProduct)` with values** (instruction 274): the run fails, and the result holds `Err`. -/
theorem e548W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hret : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10))) ∧
      Spec.Keccak.VerifyLayer.Post env t c regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, hB, hS1⟩, hnone⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  obtain ⟨w0, a0⟩ := hwS.dword hW haS (x := regs .x10) (o := 0) (by omega) (by omega) (by omega)
  obtain ⟨w8, a8⟩ := hwS.dword hW haS (x := regs .x10 + 8#64) (o := 8) (toNat_add_ofNat (by omega)) (by omega)
    (by omega)
  rw [← hS1.1] at w0 a0 w8 a8
  rv_introT h2
  rv_symT hp stop [866] with [hlim]
  rw [hS1.1]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) hB hC hlim (Nat.le_refl _)
    (by omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10 + 8#64) (v := 22#64) b1 hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  refine hret _ _ ⟨⟨rfl, b2, fun h => absurd (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega)
    (by omega)) h⟩, ?_⟩
  simp only [Spec.Keccak.VerifyLayer.Post, hnone, Layouts.ResultKeccakClaim.tagOffset, BitVec.add_zero]
  exact tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega)

/-- `G0W`'s with the claim in `s11` and `mu`'s length in `a1` (instruction 132). -/
def S264W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ((G0 env ret top regs m R M ∧ R .x27 = regs .x15) ∧ R .x11 = m.getMem (regs .x15 + 16#64)) ∧
    (∃ pr t1, VI env top regs m M t c pr t1) ∧ IotaV regs c R

set_option rv_sym.heap true in
/-- **`claim.mu`'s length with values** (instructions 130, 131). -/
theorem p260W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S264W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G0W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, hB, hV, hS1⟩, hVI, h24, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have e16 := claim_rdc hB hC (by omega) (c := 16#64) (by decide)
  obtain ⟨w16, a16⟩ := claim_dw hC hW (c := 16#64) (by decide) (by decide)
  have hR := And.intro h2 h18
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hVI (And.intro h24 h23)))))
  clear hB hV hS1 hVI h24 h23
  rv_symT hp stop [264] with [hlim]
  obtain ⟨hB, hV, hS1, hVI, h24, h23⟩ := hX.down
  exact hok _ _ ⟨⟨⟨⟨rfl, rfl, hB, hV, hS1⟩, rfl⟩, e16⟩, hVI, h24, h23⟩

/-- `S266`'s and the values (instruction 133). -/
def S266W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S266 env ret top regs m R M ∧ (∃ pr t1, VI env top regs m M t c pr t1) ∧ IotaV regs c R

-- One load of the claim's words, its window found by `omega` over the claim's disjunctive window (see
-- `VerifyLayerT.p264`): above the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **`claim.mu`'s pointer with values** (instruction 132). -/
theorem p264W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S266W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S264W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 264, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h18, hB, hV, hS1⟩, h27⟩, h11⟩, hVI, h24, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have e8 := claim_rdc hB hC (by omega) (c := 8#64) (by decide)
  obtain ⟨w8, a8⟩ := claim_dw hC hW (c := 8#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro h11 (And.intro hVI (And.intro h24
    h23))))))
  clear hB hV hS1 h11 hVI h24 h23
  rv_symT hp stop [266] with [hlim]
  obtain ⟨hB, hV, hS1, h11, hVI, h24, h23⟩ := hX.down
  refine hok _ _ ⟨⟨rfl, rfl, rfl, ?_, ?_, hB, hV, hS1⟩, hVI, h24, h23⟩
  · simp only [Tactic.rf]; exact h11
  · simp only [Tactic.rf]; exact e8

/-- `S274`'s, the values, `iota`, `kappa = sum(mu)` in `a0`, `a1` (instruction 137). -/
def S274W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S274 env ret top regs m R M ∧ (∃ pr t1, VI env top regs m M t c pr t1) ∧ IotaV regs c R ∧
    R .x10 = (Model.limbs (Model.sumRust c.mu)).1 ∧ R .x11 = (Model.limbs (Model.sumRust c.mu)).2

set_option rv_sym.heap true in
/-- **`kappa = E::sum(claim.mu)` with values** (instructions 133 to 136): `ESumCopiedSafeT`'s total contract and
    `ESumCopied.spec` combined by `HoldsT.of_holds_out`. -/
theorem p266W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    (hsc : Spec.Field.ESumCopied.spec env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S274W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S266W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, h11, h10, hB, hV, hS1⟩, ⟨pr, t1, hVI⟩, h24, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsv := sum_vec' hC.cC.2.2.1 (le_trans hn0 hnM)
  have hpre : m.getMem (regs .x15 + 16#64) = 0#64 ∨
      env.Live M (R .x10) (16 * (m.getMem (regs .x15 + 16#64)).toNat) ∧
      InWin env (R .x10) (16 * (m.getMem (regs .x15 + 16#64)).toNat) ∧ (R .x10).toNat % 8 = 0 := by
    rcases hsv with h0 | ⟨hl, hw, ha⟩
    · exact .inl h0
    · refine .inr ⟨?_, by rw [h10]; exact hw, by rw [h10]; exact ha⟩
      rw [h10]; unfold Env.Live at hl ⊢; omega
  obtain ⟨⟨qm, cm, hvm0, -⟩, -, -, -⟩ := id hCA
  obtain ⟨⟨qm', cm', hvm, hlm⟩, -, -, -⟩ := claimAt_keep hCA hB hC (by omega) hS hT
  have hq : R .x10 = qm' := by
    have e1 := hvm.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at e1
    simp only [Layouts.KeccakClaim.mu, BitVec.reduceAdd] at e1
    rw [h10, ← claim_rdc hB hC (by omega) (c := 8#64) (by decide), e1]
  have hlen : m.getMem (regs .x15 + 16#64) = BitVec.ofNat 64 (c.mu.map Model.limbs).length := by
    have := hvm0.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    simpa only [Layouts.KeccakClaim.mu, BitVec.reduceAdd, BitVec.add_zero] using this
  have hEm := hvm.elems
  have hbm := hEm.1
  unfold Env.Live at hlm
  simp only [Layouts.E.byteSize, List.length_map] at hlm hbm
  have hes' := (hes (m.getMem (regs .x15 + 16#64))).of_holds_out (hsc (c.mu.map Model.limbs))
  have hAr := fun (_ : True) => And.intro hq (And.intro hlen (And.intro hEm (And.intro hlm hbm)))
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hpre (And.intro h11 (And.intro hVI
    (And.intro h24 h23)))))))
  clear hB hV hS1 hsv h10 h11 hpre hVI h24 h23
  rv_symT hp stop [274] with [hL, hlim] using [hes']
  all_goals obtain ⟨hB, hV, hS1, hpre, h11, hVI, h24, h23⟩ := hX.down
  all_goals obtain ⟨hq, hlen, hEm, hlm, hbm⟩ := hAr trivial
  · rw [h11]
  · exact hpre
  · rw [hq]; exact hEm
  · rw [h11, hlen]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, List.length_map]
    omega
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  refine hok _ _ ⟨⟨rfl, rfl, rfl, hB1, vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd),
    Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩,
    ⟨pr, t1, hVI.keep hB hV hC hlim hT hret1_14.1 (keepV_rd (fun b hb => keep1_2 b (.inl hb)) rd)⟩, ⟨h24, h23⟩,
    ?_, ?_⟩ <;> simp only [Tactic.rf, limbs_sumRust]

/-- `S286`'s, the values, `iota * kappa` in `a0`, `a1` (instruction 143). -/
def S286W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S286 env ret top regs m R M ∧ (∃ pr t1, VI env top regs m M t c pr t1) ∧
    R .x10 = (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c * Model.sumRust c.mu)).1 ∧
    R .x11 = (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c * Model.sumRust c.mu)).2

set_option rv_sym.heap true in
/-- **`iota * kappa` with values** (instructions 137 to 142), through `E::mul`. -/
theorem p274W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, S286W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 286, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S274W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, hB, hV, hS1⟩, ⟨pr, t1, hVI⟩, ⟨h24, h23⟩, h10, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hpm : Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c * Model.sumRust c.mu) =
      Model.eMul (R .x24, R .x23) (R .x10, R .x11) := by rw [h24, h23, h10, h11, Model.eMul_eq]
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hVI hpm))))
  clear hB hV hS1 hVI hpm h24 h23 h10 h11
  rv_symT hp stop [286] with [hL, hlim] using [hmul]
  obtain ⟨hB, hV, hS1, hVI, hpm⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  refine hok _ _ ⟨⟨rfl, rfl, rfl, hB1, vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd),
    Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩,
    ⟨pr, t1, hVI.keep hB hV hC hlim hT hret1_14.1 (keepV_rd (fun b hb => keep1_2 b (.inl hb)) rd)⟩, ?_, ?_⟩ <;>
    simp only [Tactic.rf, hpm]

/-- At the second limb's check (instruction 147): `S286`'s, the values with the first limbs agreeing, the product's
    second limb in `a1`. -/
def S294W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S286 env ret top regs m R M ∧ (∃ pr t1, VI env top regs m M t c pr t1 ∧
    (Model.limbs (checkSum regs c pr)).1 = (Model.limbs c.value).1) ∧
    R .x11 = (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c * Model.sumRust c.mu)).2

/-- The limbs of the checked sum: the projected value's and the product's, added. -/
theorem limbs_checkSum (regs : Reg → Word) (c : KeccakClaim) (pr : List E) :
    Model.limbs (checkSum regs c pr) =
      ((Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c * Model.sumRust c.mu)).1 ^^^
          (Model.limbs (Model.projectedRust c.mu pr)).1,
        (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c * Model.sumRust c.mu)).2 ^^^
          (Model.limbs (Model.projectedRust c.mu pr)).2) := by
  rw [checkSum, ← Model.eAdd_eq]
  simp only [Model.eAdd, BitVec.xor_comm]

/-- `claim.value`'s limbs at `M`, read through the entry's frame. -/
theorem value_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c : KeccakClaim}
    (hCA : ClaimAt env m (regs .x15) c) (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) :
    M.getMem (regs .x15 + 72#64) = (Model.limbs c.value).1 ∧
      M.getMem (regs .x15 + 80#64) = (Model.limbs c.value).2 := by
  obtain ⟨-, -, -, e0, e1⟩ := claimAt_keep hCA hB hC hlim hS hT
  simp only [Layouts.KeccakClaim.value, Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero] at e0 e1
  exact ⟨e0, e1⟩

-- One load of the claim's words, its window found by `omega` over the claim's disjunctive window (see
-- `VerifyLayerT.p264`): above the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The product check's first limb with values** (instructions 143 to 146): where it differs the run fails and
    the result is `Err` (274), else on (147). -/
theorem p286W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S294W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 294, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S286W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 286, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, hB, hV, hS1⟩, ⟨pr, t1, hVI⟩, h10, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  obtain ⟨w72, a72⟩ := claim_dw hC hW (c := 72#64) (by decide) (by decide)
  have hv := (value_at hCA hB hC (by omega) hS hT).1
  have hrun := run_check hVI.1.1 hVI.2.1
  have hP0 := hVI.2.2.2.1
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 hVI)))
  have hAr := fun (_ : True) => And.intro hv (And.intro hrun (And.intro hP0 (And.intro h10 h11)))
  clear hB hV hS1 hVI hv hrun hP0 h10 h11
  rv_symT hp stop [548, 294] with [hlim]
  all_goals obtain ⟨hB, hV, hS1, hVI⟩ := hX.down
  all_goals obtain ⟨hv, hrun, hP0, h10, h11⟩ := hAr trivial
  · refine herr _ _ ⟨⟨rfl, hB, hS1⟩, ?_⟩
    rw [hrun]
    refine ite_eq_right_iff.2 fun hcs => absurd ?_ hc
    rw [h10, hP0, hv, ← hcs]
    simp only [limbs_checkSum]
  · refine hok _ _ ⟨⟨rfl, rfl, rfl, hB, hV, hS1⟩, ⟨pr, t1, hVI, ?_⟩, ?_⟩
    · simp only [limbs_checkSum]; rw [← h10, ← hP0, ← hv]; exact hc
    · simp only [Tactic.rf]; exact h11

-- One load of the claim's words, its window found by `omega` over the claim's disjunctive window (see
-- `VerifyLayerT.p264`): above the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The product check's second limb with values** (instructions 147 to 150): where it differs the run fails and
    the result is `Err` (274); else the check holds, and with the result and the transcript back from the frame the
    rest is `afterCheck pr` from the same transcript, at the grind (153). -/
theorem p294W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧ Saved1 top regs M) ∧
      (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 548, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G1 env ret top regs m R M ∧
      (∃ pr t1, Rest env M (regs .x11) t ⟨(regs .x12).toNat, (regs .x13).toNat⟩ (regs .x14).toNat c
        (afterCheck c pr) t1 ∧ PrV top M pr) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S294W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 294, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h27, hB, hV, hS1⟩, ⟨pr, t1, hVI, hl0⟩, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  obtain ⟨w80, a80⟩ := claim_dw hC hW (c := 80#64) (by decide) (by decide)
  have hv := (value_at hCA hB hC (by omega) hS hT).2
  have hrun := run_check hVI.1.1 hVI.2.1
  have hP1 := hVI.2.2.2.2.1
  have hR := And.intro h2 (And.intro h18 h27)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 hVI)))
  have hAr := fun (_ : True) => And.intro hv (And.intro hrun (And.intro hP1 (And.intro hl0 h11)))
  clear hB hV hS1 hVI hv hrun hP1 hl0 h11
  rv_symT hp stop [548, 306] with [hlim]
  all_goals obtain ⟨hB, hV, hS1, hVI⟩ := hX.down
  all_goals obtain ⟨hv, hrun, hP1, hl0, h11⟩ := hAr trivial
  · refine herr _ _ ⟨⟨rfl, hB, hS1⟩, ?_⟩
    rw [hrun]
    refine ite_eq_right_iff.2 fun hcs => absurd ?_ hc
    rw [h11, hP1, hv, ← hcs]
    simp only [limbs_checkSum]
  · have hcs : checkSum regs c pr = c.value := eq_of_limbs hl0 (by
      simp only [limbs_checkSum]; rw [← h11, ← hP1, ← hv]; exact hc)
    refine hok _ _ ⟨⟨rfl, hS1.1, hS1.2, rfl, hB, hV⟩, pr, t1, ⟨?_, hVI.1.2⟩, hVI.2.2.1⟩
    rw [hrun]
    simp only [hcs, ↓reduceIte]

/-- **The corrected functional total contract of `verify_layer`**: `FnT`'s with the step below `2 ^ 63`, which every
    caller's step (below the depth, `KECCAK_DEPTH = 12` at the image) satisfies. `FnT` itself is false for a step
    near `2 ^ 64` (`step_wrap`). -/
def FnTS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c, HoldsT env p i need (fun regs m => PreF env t c regs m ∧ (regs .x14).toNat < 2 ^ 63) (PostF env t c) Out
    AbortStop

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.run_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.run_check

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e548W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e548W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p260W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p260W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p264W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p264W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p266W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p266W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p274W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p274W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p286W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p286W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p294W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p294W
