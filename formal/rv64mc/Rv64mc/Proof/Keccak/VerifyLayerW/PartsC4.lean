/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsC4

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) on the checked branch from `at_local` (instruction
  310) to the second grind (348): `VerifyLayerT.PartsC`'s last parts re-run with values. `t`'s bounds checks
  (`p620W`, `p638W`), `kappa * t[0]` (`p622W`), `(t[1] + kappa) * t[2]` (`p650W`), `at_local` times their sum and
  the comparison with the second `sumcheck`'s value a limb at a time (`p666W`): where a limb differs the run fails
  (`afterT_checked`) and `Err` goes into the result (`e856W`, `e858W`); where both agree the rest is `afterLocal`,
  the state `V696`. `partsCW` composes `PartsC1` to `PartsC4` from the second `sumcheck` to the second grind.

  ## Main definitions

  * `X620`, `X638`, `X650`, `X666`

  ## Main results

  * `tv_at`, `chk_keep`, `p620W`, `p622W`, `p638W`, `p650W`, `e856W`, `e858W`, `p666W`, `partsCW`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsC3

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word read as before a call writing nothing of the caller's (`rd`). -/
local macro "kp" : tactic =>
  `(tactic| (try simp only [BitVec.add_assoc, BitVec.reduceAdd]
             exact rd _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- `t`'s three elements' limbs at its pointer. -/
theorem tv_at {M : MachineState} {q : Word} {tv : List E} (h : EListAt M q (tv.map Model.limbs))
    (h3 : tv.length = 3) :
    M.getMem q = (Model.limbs (tv.getD 0 0)).1 ∧ M.getMem (q + 8#64) = (Model.limbs (tv.getD 0 0)).2 ∧
      M.getMem (q + 16#64) = (Model.limbs (tv.getD 1 0)).1 ∧ M.getMem (q + 24#64) = (Model.limbs (tv.getD 1 0)).2 ∧
      M.getMem (q + 32#64) = (Model.limbs (tv.getD 2 0)).1 ∧ M.getMem (q + 40#64) = (Model.limbs (tv.getD 2 0)).2 := by
  have e : ∀ k (hk : k < 3), EAt M (q + BitVec.ofNat 64 (16 * k)) (Model.limbs (tv.getD k 0)) := fun k hk => by
    have := h.2 k (by simp [h3]; omega)
    rw [List.getD_eq_getElem _ _ (show k < tv.length by omega)]
    simpa [Layouts.E.byteSize] using this
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, Nat.mul_zero, Nat.mul_one,
    BitVec.reduceAdd] at e0 e1 e2
  exact ⟨e0.1, e0.2, e1.1, e1.2, e2.1, e2.2⟩

/-- **`VCore`, `eq_z` and `eq_lane` kept** across a call writing nothing of the caller's. -/
theorem chk_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {t : Model.TState}
    {c : KeccakClaim} {R R' : Reg → Word} {k : Model.TM KeccakClaim} {mu point : List E} {v : E} {tv : List E}
    {tk : Model.TState} {ez el : List E} (h : VCore env top regs M t c R k mu point v tv tk)
    (hEz : MuW env M (top + 18446744073709551008#64) ez) (hEl : MuW env M (top + 18446744073709551032#64) el)
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → X.getMem a = M.getMem a)
    (hR : R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧ R' .x26 = R .x26 ∧ R' .x18 = R .x18 ∧ R' .x27 = R .x27 ∧
      R' .x24 = R .x24) :
    VCore env top regs X t c R' k mu point v tv tk ∧ MuW env X (top + 18446744073709551008#64) ez ∧
      MuW env X (top + 18446744073709551032#64) el := by
  refine ⟨vcore_keep h hB hC hlim hT hn hh (fun a h1 _ => rd a h1) (fun b hb => rd b (by omega)) hR,
    muW_keep hEz (by tn) hn fun b hb => ?_, muW_keep hEl (by tn) hn fun b hb => ?_⟩
  · have : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
    rcases hb with hb | hb
    · exact hh b hb
    · exact rd b (by omega)
  · have : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    rcases hb with hb | hb
    · exact hh b hb
    · exact rd b (by omega)

/-- The layer check's sum as the code adds it. -/
theorem sum_comm (k t0 t1 t2 : E) : (t1 + k) * t2 + k * t0 = k * t0 + (k + t1) * t2 := by ring

/-- `at_local` in `a0`, `a1` (instruction 310). -/
abbrev X620 (R : Reg → Word) (_mu _tv : List E) (a : E) : Prop :=
  R .x10 = (Model.limbs a).1 ∧ R .x11 = (Model.limbs a).2

/-- `at_local` in `s9`, `s5`; `kappa * t[0]` in `a0`, `a1` (instruction 319). -/
abbrev X638 (R : Reg → Word) (mu tv : List E) (a : E) : Prop :=
  R .x25 = (Model.limbs a).1 ∧ R .x21 = (Model.limbs a).2 ∧
    R .x10 = (Model.limbs (Model.sumRust mu * tv.getD 0 0)).1 ∧
    R .x11 = (Model.limbs (Model.sumRust mu * tv.getD 0 0)).2

/-- `at_local` in `s9`, `s5`; `kappa * t[0]` in `s6`, `s7` (instruction 325). -/
abbrev X650 (R : Reg → Word) (mu tv : List E) (a : E) : Prop :=
  R .x25 = (Model.limbs a).1 ∧ R .x21 = (Model.limbs a).2 ∧
    R .x22 = (Model.limbs (Model.sumRust mu * tv.getD 0 0)).1 ∧
    R .x23 = (Model.limbs (Model.sumRust mu * tv.getD 0 0)).2

/-- `X650`'s and `(t[1] + kappa) * t[2]` in `a0`, `a1` (instruction 333). -/
abbrev X666 (R : Reg → Word) (mu tv : List E) (a : E) : Prop :=
  X650 R mu tv a ∧ R .x10 = (Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0)).1 ∧
    R .x11 = (Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0)).2

set_option rv_sym.heap true in
/-- **`t[0]`'s bounds check with values** (instruction 310). -/
theorem p620W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, G7a env ret top regs m R M ∧ VChk env top regs M t c R (X620 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 622, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7 env ret top regs m R M ∧ VChk env top regs M t c R (X620 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, hV⟩
  obtain ⟨h2, -, -, -, -, hB, -⟩ := id hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_introT h2
  have hX := PLift.up (And.intro hG hV)
  clear hG hB hV
  rv_symT hp stop [622] with [hL, hlim] using [hpb]
  obtain ⟨⟨-, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hV⟩ := hX.down
  exact hok _ _ ⟨⟨⟨rfl, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hc⟩, hV⟩

set_option rv_sym.heap true in
/-- **`kappa * t[0]` with values** (instructions 311 to 318). -/
theorem p622W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G7a env ret top regs m R M ∧ VChk env top regs M t c R (X638 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 638, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7a env ret top regs m R M ∧ VChk env top regs M t c R (X620 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 622, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h0⟩, mu, pt, lp, v, tv, tk, a, hV, hl11, hEz, hEl, hck, ha, h10, h11⟩
  obtain ⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hl1 : 1 ≤ (R .x24).toNat := by
    rcases Nat.eq_zero_or_pos (R .x24).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  have d0 := slice_dw (c := 0#64) ht hnM hW (by simp; omega) (by decide)
  have d8 := slice_dw (c := 8#64) ht hnM hW (by simp; omega) (by decide)
  rw [BitVec.add_zero] at d0
  obtain ⟨d0w, d0a⟩ := d0
  obtain ⟨d8w, d8a⟩ := d8
  obtain ⟨t0a, t0b, -, -, -, -⟩ := tv_at hV.2.2.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2.2.2.1
  have h19 := hV.2.2.1
  have h20 := hV.2.2.2.1
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h10 h11)))
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez (And.intro hel
    (And.intro hV (And.intro hEz hEl))))))))
  clear ht hv hB hmu hez hel hV hEz hEl
  rv_symT hp stop [638] with [hL, hlim] using [hmul]
  · exact d0w
  · exact d8w
  obtain ⟨ht, hv, hB, hmu, hez, hel, hV, hEz, hEl⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
  obtain ⟨hV1, hEz1, hEl1⟩ := chk_keep hV hEz hEl hB hC hlim hT hn1 hh.2 rd ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm : Model.eMul (R .x19, R .x20) (M.getMem (R .x27), M.getMem (R .x27 + 8#64)) =
      Model.limbs (Model.sumRust mu * tv.getD 0 0) := by
    rw [h19, h20, t0a, t0b, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩, h0⟩, mu, pt, lp, v, tv, tk, a, hV1, hl11,
    hEz1, hEl1, hck, ha, rfl, rfl, ?_, ?_⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)
  · rg; rw [hm]
  · rg; rw [hm]

set_option rv_sym.heap true in
/-- **`t[1]`'s and `t[2]`'s bounds checks with values** (instructions 319 to 324). -/
theorem p638W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hok : ∀ R M, G7b env ret top regs m R M ∧ VChk env top regs M t c R (X650 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7a env ret top regs m R M ∧ VChk env top regs M t c R (X638 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 638, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h0⟩, mu, pt, lp, v, tv, tk, a, hV, hl11, hEz, hEl, hck, ha, h25, h21, h10, h11⟩
  obtain ⟨h2, -, -, -, -, hB, -⟩ := id hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h25 (And.intro h21 (And.intro h10 h11)))
  rv_introT hR
  have hX := PLift.up (And.intro hG hV)
  clear hG hB hV
  rv_symT hp stop [650] with [hL, hlim] using [hpb]
  rw [BitVec.lt_def] at hc
  have h3 : 3 ≤ (R .x24).toNat := by simp only [show (2#64 : Word).toNat = 2 from rfl] at hc; omega
  obtain ⟨⟨-, h8, h9, ht, hv, hB, hmu, hez, hel⟩, hV⟩ := hX.down
  exact hok _ _ ⟨⟨⟨rfl, h8, h9, ht, hv, hB, hmu, hez, hel⟩, h3⟩, mu, pt, lp, v, tv, tk, a, hV, hl11, hEz, hEl, hck,
    ha, rfl, rfl, rfl, rfl⟩

set_option rv_sym.heap true in
/-- **`(t[1] + kappa) * t[2]` with values** (instructions 325 to 332). -/
theorem p650W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G7 env ret top regs m R M ∧ VChk env top regs M t c R (X666 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 666, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7b env ret top regs m R M ∧ VChk env top regs M t c R (X650 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h0⟩, mu, pt, lp, v, tv, tk, a, hV, hl11, hEz, hEl, hck, ha, h25, h21, h22, h23⟩
  obtain ⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩ := hG
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  obtain ⟨d1w, d1a⟩ := slice_dw (c := 16#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d2w, d2a⟩ := slice_dw (c := 24#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d3w, d3a⟩ := slice_dw (c := 32#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨d4w, d4a⟩ := slice_dw (c := 40#64) ht hnM hW (by simp; omega) (by decide)
  obtain ⟨-, -, t1a, t1b, t2a, t2b⟩ := tv_at hV.2.2.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2.2.2.1
  have h19 := hV.2.2.1
  have h20 := hV.2.2.2.1
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h25 (And.intro h21 (And.intro h22 h23)))))
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez (And.intro hel
    (And.intro hV (And.intro hEz hEl))))))))
  clear ht hv hB hmu hez hel hV hEz hEl
  rv_symT hp stop [666] with [hL, hlim] using [hmul]
  all_goals try first | exact d1w | exact d2w | exact d3w | exact d4w
  obtain ⟨ht, hv, hB, hmu, hez, hel, hV, hEz, hEl⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hn1 := hret1_14.1
  have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
  obtain ⟨hV1, hEz1, hEl1⟩ := chk_keep hV hEz hEl hB hC hlim hT hn1 hh.2 rd ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm : Model.eMul (M.getMem (R .x27 + 16#64) ^^^ R .x19, M.getMem (R .x27 + 24#64) ^^^ R .x20)
      (M.getMem (R .x27 + 32#64), M.getMem (R .x27 + 40#64)) =
      Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0) := by
    rw [h19, h20, t1a, t1b, t2a, t2b, Prod.mk.eta]
    rw [show ((Model.limbs (tv.getD 1 0)).1 ^^^ (Model.limbs (Model.sumRust mu)).1,
      (Model.limbs (tv.getD 1 0)).2 ^^^ (Model.limbs (Model.sumRust mu)).2) =
      Model.eAdd (Model.limbs (tv.getD 1 0)) (Model.limbs (Model.sumRust mu)) from rfl, Model.eAdd_eq,
      Model.eMul_eq]
  refine hok _ _ ⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩, mu, pt, lp, v, tv, tk, a, hV1, hl11,
    hEz1, hEl1, hck, ha, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
  · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
  · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)
  · rg; rw [hm]
  · rg; rw [hm]

set_option rv_sym.heap true in
/-- **The layer check's `Err` with values** (instructions 428, 429): the run fails, and the result holds `Err`. -/
theorem e856W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetKW env p i Q ret top rest regs m t c) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x8 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M) ∧ (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x11) hB hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b1 hC hlim (le_refl _) (by omega)
  refine hret _ _ ⟨⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h⟩, ?_⟩
  simp only [Spec.Keccak.VerifyLayer.Post, hnone, Layouts.ResultKeccakClaim.tagOffset, BitVec.add_zero]
  exact MachineState.getMem_setMem_eq

set_option rv_sym.heap true in
/-- **The layer check's second `Err` with values** (instruction 429), to the return. -/
theorem e858W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : RetKW env p i Q ret top rest regs m t c) :
    ∀ R M, ((R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x13 = 8#64) ∧
      BaseM env ret top regs m M) ∧ (VL regs c).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 858, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hnone⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [866] with [hlim]
  obtain ⟨b1, -⟩ := base_out (x := regs .x10 + 8#64) (v := R .x11) hB hC hlim
    (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  obtain ⟨b2, -⟩ := base_out (x := regs .x10) (v := 18446744073709551615#64) b1 hC hlim (le_refl _) (by omega)
  refine hret _ _ ⟨⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h⟩, ?_⟩
  simp only [Spec.Keccak.VerifyLayer.Post, hnone, Layouts.ResultKeccakClaim.tagOffset, BitVec.add_zero]
  exact MachineState.getMem_setMem_eq

set_option rv_sym.heap true in
/-- **The last product and the layer check with values** (instructions 333 to 347): `at_local` times
    `kappa * t[0] + (t[1] + kappa) * t[2]` against the second `sumcheck`'s value, a limb at a time; `Err` (428, 429)
    where a limb differs and the run fails, else the second grind (348) with the rest `afterLocal`. -/
theorem p666W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 720 + needM ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hret : RetKW env p i Q ret top rest regs m t c)
    (hok : ∀ R M, G6 env ret top regs m R M ∧ V696 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G7 env ret top regs m R M ∧ VChk env top regs M t c R (X666 R) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 666, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h9, ht, hv, hB, hmu, hez, hel⟩, mu, pt, lp, v, tv, tk, a, hV, hl11, hEz, hEl, hck, ha,
    ⟨h25, h21, h22, h23⟩, h10, h11⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hrun := hV.1.1.trans (afterT_checked hck ha)
  have hv1 := hV.2.2.2.2.2.2.1
  have hv2 := hV.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h25 (And.intro h21 (And.intro h22 (And.intro h23
    (And.intro h10 h11)))))))
  rv_introT hR
  have hX := PLift.up (And.intro ht (And.intro hv (And.intro hB (And.intro hmu (And.intro hez (And.intro hel
    (And.intro hV (And.intro hEz hEl))))))))
  clear ht hv hB hmu hez hel hV hEz hEl
  rv_symT hp stop [856, 858, 696] with [hL, hlim] using [hmul]
  all_goals obtain ⟨ht, hv, hB, hmu, hez, hel, hV, hEz, hEl⟩ := hX.down
  all_goals obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  all_goals
    have hm : Model.eMul ((Model.limbs a).1, (Model.limbs a).2)
        ((Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0)).1 ^^^
          (Model.limbs (Model.sumRust mu * tv.getD 0 0)).1,
        (Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0)).2 ^^^
          (Model.limbs (Model.sumRust mu * tv.getD 0 0)).2) =
        Model.limbs (a * (Model.sumRust mu * tv.getD 0 0 + (Model.sumRust mu + tv.getD 1 0) * tv.getD 2 0)) := by
      rw [Prod.mk.eta, show ((Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0)).1 ^^^
          (Model.limbs (Model.sumRust mu * tv.getD 0 0)).1,
        (Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0)).2 ^^^
          (Model.limbs (Model.sumRust mu * tv.getD 0 0)).2) = Model.eAdd
          (Model.limbs ((tv.getD 1 0 + Model.sumRust mu) * tv.getD 2 0))
          (Model.limbs (Model.sumRust mu * tv.getD 0 0)) from rfl, Model.eAdd_eq, Model.eMul_eq, sum_comm]
    rw [hm] at hc
  · rw [hv1] at hc
    have hne : ¬ a * (Model.sumRust mu * tv.getD 0 0 + (Model.sumRust mu + tv.getD 1 0) * tv.getD 2 0) = v :=
      fun h => hc (by rw [h])
    exact e856W env p i L hp hlim hW hC hret _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, by simp only [hrun, hne, ↓reduceIte]⟩
  · rw [hv2] at hc
    have hne : ¬ a * (Model.sumRust mu * tv.getD 0 0 + (Model.sumRust mu + tv.getD 1 0) * tv.getD 2 0) = v :=
      fun h => hc (by rw [h])
    exact e858W env p i L hp hlim hW hC hret _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1⟩, by simp only [hrun, hne, ↓reduceIte]⟩
  · rw [hv2] at hc
    rw [hm, hv1] at hc_1
    have heq := eq_of_limbs hc_1 hc
    have hn1 := hret1_14.1
    have hh := heap_call (out' := fun _ => False) hret1_14 hnM hlim fun _ h => h.elim
    obtain ⟨⟨hrest, hT1⟩, hMu, -, -, hPt, hPl, -, -, hEt, h24, h3, hLt⟩ :=
      (chk_keep hV hEz hEl hB hC hlim hT hn1 hh.2 rd (R' := R) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).1
    obtain ⟨-, hEz1, hEl1⟩ := chk_keep hV hEz hEl hB hC hlim hT hn1 hh.2 rd (R' := R) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine hok _ _ ⟨⟨rfl, rfl, rfl, ht.mono hn1, ?_, hB1, ?_, ?_, ?_⟩, mu, pt, lp, tv, tk,
      ⟨by simp only [hrun, heq, ↓reduceIte], hT1⟩, hMu, hPt, hPl, hEt, h24, h3, hEz1, hEl1, hl11, hLt⟩
    · rw [rd _ (by tn)]; exact ⟨hv.1.mono hn1, hv.2.1, hv.2.2⟩
    · exact vec_keep3 hmu hn1 (by kp) (by kp) (by kp)
    · exact vec_keep3 hez hn1 (by kp) (by kp) (by kp)
    · exact vec_keep3 hel hn1 (by kp) (by kp) (by kp)

/-- **From the second `sumcheck` (instruction 215) to the second grind (348), with values**: every `Err` stored into
    the result where the run fails, returned through `hret`. -/
theorem partsCW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needN needK needZ needM needP : Nat} (hnS : 720 + needS ≤ need)
    (hnN : 720 + needN ≤ need) (hnK : 720 + needK ≤ need) (hnZ : 720 + needZ ≤ need) (hnM : 720 + needM ≤ need)
    (hnP : 720 + needP ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needS)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hsl : Field.ESumLaneW.SumFnT env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0) (hzS : StaticNones env L)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hwl : c.weights.length = 1600)
    (hret : RetKW env p i Q ret top rest regs m t c)
    (hG6 : ∀ R M, G6 env ret top regs m R M ∧ V696 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G3 env ret top regs m R M ∧ V430 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h666 := p666W env p i L hp hL hnM hmul hstk hal hW hC hT hret hG6
  have h650 := p650W env p i L hp hL hnM hmul hstk hal hW hC hT h666
  have h638 := p638W env p i L hp hL hnP hpb hstop hstk hal hW h650
  have h622 := p622W env p i L hp hL hnM hmul hstk hal hW hC hT h638
  have h620 := p620W env p i L hp hL hnP hpb hstop hstk hal hW h622
  have h616 := p616W env p i L hp hL hnZ hsl hstop hstk hal hW hC hT hwl h620
  have h524 := p524W env p i L hp hlim hal hW hC hCA hS hT hwl h616
  have h514 := p514W env p i L hp hlim hal hW hC hG6 h524
  have h504 := p504W env p i L hp hL hnK hek hstop hstk hal hW hC hT h514
  have h490 := p490W env p i L hp hL hnK hek hstop hstk hal hW hC hT h504
  have h472 := p472W env p i L hp hL hnN hns hnsP hstop hstk hal hW hC hT hret h490
  have h460 := p460W env p i L hp hlim hal hW hC hT h472
  exact p430W env p i L hp hL hnS hsc hstop hstk hal hW hC hT hst hzS hret h460

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.tv_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.tv_at

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.chk_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.chk_keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.sum_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.sum_comm

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p620W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p620W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p622W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p622W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p638W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p638W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p650W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p650W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e856W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e856W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.e858W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.e858W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p666W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p666W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.partsCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.partsCW
