/-
  Rv64mc.Proof.Keccak.VerifyLayerW.PartsD3

  `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`) from `t`'s words (instruction 391) to the return:
  `VerifyLayerT.PartsD`'s parts re-run with values. `beta * t[2]` and `beta * (t[1] + beta * t[2])` through `E::mul`
  (`p782W`, `p802W`), the value `t[0] + beta * (t[1] + beta * t[2])` and `mu` into the result (`p814W`),
  `linear_transpose` of the next weights through its total contract, whose postcondition is the first contract's
  (`p834W`), the point and the value into the result and the return with `VerifyLayer.Post`'s `Ok` branch (`p842W`);
  composed with `PartsD1`'s and `PartsD2`'s in `partsDW`. The transcript is kept across the result's stores by
  `tr_gen` (the result is apart from it and its proof).

  ## Main definitions

  * `LtS`, `LtQ`, `V802`, `V814`, `V834`, `V842`

  ## Main results

  * `tv_words`, `val_limbs`, `tr_gen`, `ltW`, `lt_pre`, `vec_copy`
  * `p782W`, `p802W`, `p814W`, `p834W`, `p842W`, `partsDW`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsD2

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF)
open Rv64mc.Proof.Transcript.SumcheckW (SmF)
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of the call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- `t`'s three elements' words. -/
theorem tv_words {M : MachineState} {q : Word} {tv : List E} (h : EListAt M q (tv.map Model.limbs))
    (h3 : tv.length = 3) :
    M.getMem q = (Model.limbs (tv.getD 0 0)).1 ∧ M.getMem (q + 8#64) = (Model.limbs (tv.getD 0 0)).2 ∧
      M.getMem (q + 16#64) = (Model.limbs (tv.getD 1 0)).1 ∧
      M.getMem (q + 24#64) = (Model.limbs (tv.getD 1 0)).2 ∧
      M.getMem (q + 32#64) = (Model.limbs (tv.getD 2 0)).1 ∧
      M.getMem (q + 40#64) = (Model.limbs (tv.getD 2 0)).2 := by
  have h0 := h.2 0 (by simp [h3])
  have h1 := h.2 1 (by simp [h3])
  have h2 := h.2 2 (by simp [h3])
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, Nat.reduceMul,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at h0 h1 h2
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)]
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-- The new claim's value, as the code adds it: `beta * (beta * t[2] + t[1])` plus `t[0]`. -/
theorem val_limbs (t0 t1 t2 beta : E) :
    Model.eAdd (Model.limbs (beta * (beta * t2 + t1))) (Model.limbs t0) =
      Model.limbs (t0 + beta * (t1 + beta * t2)) := by
  rw [Model.eAdd_eq]; congr 1; ring

/-- **The transcript kept** by a memory agreeing below `NEXT` and from `top` on outside the result: the result is
    apart from the transcript and from its proof. -/
theorem tr_gen {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {tk : Model.TState}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hTk : TranscriptAt env M (regs .x11) tk) (hh : HeapKept env M X)
    (hk : ∀ a : Word, top.toNat ≤ a.toNat → ¬ InRange (regs .x10) 88 a → X.getMem a = M.getMem a) :
    TranscriptAt env X (regs .x11) tk := by
  have hO := hB.2.2.1
  have hA := hC.apST
  have hAP := hC.apSP
  rw [← hB.2.2.2] at hAP
  have hq := proofSafe_of_owned hO
  have ha := hO.1.2
  unfold Apart at hA hAP
  unfold ProofSafe proofAddr at hq
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize, Layouts.Transcript.proof] at hA hAP hq ha
  refine hTk.keep hO.1.2 (fun b hb => hk b ?_ ?_) (fun b hb => ?_) hh
  · unfold InRange at hb; omega
  · unfold InRange at hb ⊢; simp only [Layouts.Transcript.byteSize] at hb; omega
  · unfold InRange at hb
    simp only [Layouts.Proof.byteSize, Layouts.Transcript.proof] at hb
    rcases hq with hl | hf
    · unfold Env.Live at hl; exact hh.2 b (by omega)
    · exact hk b (by omega) fun h => by unfold InRange at h; omega

/-- The values before `beta * t[2]`'s result is used: the rest `afterBeta`, `DW`, `beta`, the next weights, `t[0]`
    in `s0`, `s3`, `t[1]` in `s4`, `s5`, `beta * t[2]` in `a0`, `a1`. -/
def V802 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (beta : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterBeta mu point eqZ eqLane tv beta) tk ∧
    DW env top M R mu point eqZ eqLane tv ∧ R .x9 = (Model.limbs beta).1 ∧ R .x22 = (Model.limbs beta).2 ∧
    MuW env M (top + 18446744073709551456#64) (Model.nextWeightsRust eqZ eqLane beta) ∧
    R .x8 = (Model.limbs (tv.getD 0 0)).1 ∧ R .x19 = (Model.limbs (tv.getD 0 0)).2 ∧
    R .x20 = (Model.limbs (tv.getD 1 0)).1 ∧ R .x21 = (Model.limbs (tv.getD 1 0)).2 ∧
    R .x10 = (Model.limbs (beta * tv.getD 2 0)).1 ∧ R .x11 = (Model.limbs (beta * tv.getD 2 0)).2

set_option rv_sym.heap true in
/-- **`t`'s words and `beta * t[2]` with values** (instructions 391 to 400). -/
theorem p782W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G8 env ret top regs m R M ∧ V802 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (G8 env ret top regs m R M ∧ 3 ≤ (R .x24).toNat) ∧ V772 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hG, h3⟩, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hD, h9, h22, hnw⟩
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩, ⟨w16, a16⟩, ⟨w24, a24⟩, ⟨w32, a32⟩, ⟨w40, a40⟩⟩ :=
    t_words hG.1.2.2.2.1 hnx h3 hW
  obtain ⟨t0, t8, t16, t24, t32, t40⟩ := tv_words hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2
  have hst : Model.limbs (beta * tv.getD 2 0) = Model.eMul (R .x9, R .x22)
      (M.getMem (R .x27 + 32#64), M.getMem (R .x27 + 40#64)) := by
    rw [h9, h22, t32, t40, Model.eMul_eq]
  have hAr := fun (_ : True) => And.intro hst (And.intro t0 (And.intro t8 (And.intro t16 t24)))
  rv_introT hR
  have hX := PLift.up (And.intro hG (And.intro hrest (And.intro hD (And.intro h9 (And.intro h22 hnw)))))
  clear hG hB h3 hrest hD h9 h22 hnw hst t0 t8 t16 t24 t32 t40
  rv_symT hp stop [802] with [hL, hlim] using [hmul]
  all_goals try with_reducible assumption
  obtain ⟨hG, hrest, hD, h9, h22, hnw⟩ := hX.down
  obtain ⟨hst, t0, t8, t16, t24⟩ := hAr trivial
  have hB := hG.1.2.2.2.2.2.1
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hh := heap_call (out' := fun _ => False) hret1_14 hnx hlim fun _ h => h.elim
  refine hok _ _ ⟨g8_keep hG hB1 hret1_14.1 rd (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    mu, point, eqZ, eqLane, tv, beta, tk,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 (fun a h _ => rd a h) fun _ h => h.elim⟩,
    dw_keep hD hh (fun a ha => rd a (gw_frame ha)) (by omega) rfl rfl rfl, h9, h22,
    muW_keep hnw (by tn) hh.1 fun b hb => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hb with hb | hb
    · exact hh.2 b hb
    · have : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
      exact rd b (by omega)
  all_goals simp only [Tactic.rf]
  all_goals first | rw [hst] | exact t0 | exact t8 | exact t16 | exact t24

/-- The values after `beta * (t[1] + beta * t[2])`: the rest `afterBeta`, `DW`, the next weights, `t[0]` in `s0`,
    `s3`, the product in `a0`, `a1`. -/
def V814 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (beta : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterBeta mu point eqZ eqLane tv beta) tk ∧
    DW env top M R mu point eqZ eqLane tv ∧
    MuW env M (top + 18446744073709551456#64) (Model.nextWeightsRust eqZ eqLane beta) ∧
    R .x8 = (Model.limbs (tv.getD 0 0)).1 ∧ R .x19 = (Model.limbs (tv.getD 0 0)).2 ∧
    R .x10 = (Model.limbs (beta * (beta * tv.getD 2 0 + tv.getD 1 0))).1 ∧
    R .x11 = (Model.limbs (beta * (beta * tv.getD 2 0 + tv.getD 1 0))).2

set_option rv_sym.heap true in
/-- **`beta * (t[1] + beta * t[2])` with values** (instructions 401 to 406). -/
theorem p802W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G8 env ret top regs m R M ∧ V814 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8 env ret top regs m R M ∧ V802 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hD, h9, h22, hnw, h8, h19, h20, h21, h10, h11⟩
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hst : Model.limbs (beta * (beta * tv.getD 2 0 + tv.getD 1 0)) =
      Model.eMul (R .x9, R .x22) (R .x10 ^^^ R .x20, R .x11 ^^^ R .x21) := by
    rw [h9, h22, h10, h11, h20, h21, ← Model.eMul_eq, ← Model.eAdd_eq]; rfl
  have hAr := fun (_ : True) => And.intro hst (And.intro h8 h19)
  rv_introT hR
  have hX := PLift.up (And.intro hG (And.intro hrest (And.intro hD hnw)))
  clear hG hB hrest hD h9 h22 hnw h8 h19 h20 h21 h10 h11 hst
  rv_symT hp stop [814] with [hL, hlim] using [hmul]
  obtain ⟨hG, hrest, hD, hnw⟩ := hX.down
  obtain ⟨hst, h8, h19⟩ := hAr trivial
  have hB := hG.1.2.2.2.2.2.1
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hh := heap_call (out' := fun _ => False) hret1_14 hnx hlim fun _ h => h.elim
  refine hok _ _ ⟨g8_keep hG hB1 hret1_14.1 rd (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    mu, point, eqZ, eqLane, tv, beta, tk,
    ⟨hrest.1, tr_call hB hC hlim hT hrest.2 hret1_14 (fun a h _ => rd a h) fun _ h => h.elim⟩,
    dw_keep hD hh (fun a ha => rd a (gw_frame ha)) (by omega) rfl rfl rfl,
    muW_keep hnw (by tn) hh.1 fun b hb => ?_, ?_, ?_, ?_, ?_⟩
  · rcases hb with hb | hb
    · exact hh.2 b hb
    · have : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
      exact rd b (by omega)
  all_goals simp only [Tactic.rf]
  all_goals first | rw [hst] | exact h8 | exact h19

/-- **A vector of `E`s copied**: its three header words read at `S`, its buffer below `NEXT` kept. -/
theorem vec_copy {env : Env} {M X : MachineState} {a S : Word} {xs : List E} (h : MuW env M a xs)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (h0 : X.getMem S = M.getMem a)
    (h8 : X.getMem (S + 8#64) = M.getMem (a + 8#64)) (h16 : X.getMem (S + 16#64) = M.getMem (a + 16#64))
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : MuW env X S xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, ?_⟩, ?_⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, h8, ← Runtime.VecHdrT.vecPtr_eq]; exact hv.ptr_eq
  · rw [Runtime.VecHdrT.vecCap_eq, h0, ← Runtime.VecHdrT.vecCap_eq]; exact hv.cap_eq
  · rw [Runtime.VecHdrT.vecLen_eq, h16, ← Runtime.VecHdrT.vecLen_eq]; exact hv.len_eq
  · exact hv.elems.keep fun b hb => hh b (by unfold Env.Live at hl; unfold InRange at hb; omega)
  · unfold Env.Live at hl ⊢; omega

/-- The new claim's value. -/
abbrev vOf (tv : List E) (beta : E) : E := tv.getD 0 0 + beta * (tv.getD 1 0 + beta * tv.getD 2 0)

/-- The values at `linear_transpose`'s call (instruction 417): the rest `afterBeta`, `mu` copied into the result,
    the point, the next weights at `a3` (their length in `a2`), the new claim's value in `s0`, `s1`. -/
def V834 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (beta : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterBeta mu point eqZ eqLane tv beta) tk ∧
    MuW env M (regs .x10) mu ∧ PtW env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) point ∧
    point ≠ [] ∧ EListAt M (R .x13) ((Model.nextWeightsRust eqZ eqLane beta).map Model.limbs) ∧
    R .x12 = BitVec.ofNat 64 1600 ∧
    R .x8 = (Model.limbs (vOf tv beta)).1 ∧ R .x9 = (Model.limbs (vOf tv beta)).2

/-- **A memory agreeing outside the result** keeps a point of `PtW` (its length word in the frame). -/
theorem ptW_keepH {env : Env} {M X : MachineState} {cap ptr len : Word} {point : List E}
    (h : PtW env M cap ptr len point) (hne : point ≠ []) (hh : HeapKept env M X) : PtW env X cap ptr len point := by
  have hl := ptW_live h hne
  obtain ⟨n, hc, hle, hlt, hlen, hE, hlv⟩ := h
  refine ⟨n, hc, hle, hlt, hlen, hE.keep fun b hb => hh.2 b (by
    unfold Env.Live at hl; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega), ?_⟩
  rcases hlv with h0 | hlv
  · exact .inl h0
  · exact .inr (by unfold Env.Live at hlv ⊢; have := hh.1; omega)

set_option rv_sym.heap true in
/-- **The value and `mu` into the result with values** (instructions 407 to 416). -/
theorem p814W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {c : KeccakClaim} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hS : top.toNat ≤ (regs .x10).toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G9 env ret top regs m R M ∧ V834 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 834, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G8 env ret top regs m R M ∧ V814 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 814, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hG, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hD, hnw, h8, h19, h10, h11⟩
  have hB := hG.1.2.2.2.2.2.1
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧ R .x25 = regs .x11 :=
    ⟨hG.1.1, hG.1.2.1, hG.1.2.2.1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hval : Model.limbs (vOf tv beta) = (R .x10 ^^^ R .x8, R .x11 ^^^ R .x19) := by
    rw [h10, h11, h8, h19, ← val_limbs]; rfl
  have hAr := fun (_ : True) => hval
  rv_introT hR
  have hX := PLift.up (And.intro hG (And.intro hrest (And.intro hD hnw)))
  clear hG h8 h19 h10 h11 hrest hD hnw hval
  rv_symT hp stop [834] with [hlim]
  obtain ⟨hG, hrest, hD, hnw⟩ := hX.down
  have hval := hAr trivial
  obtain ⟨⟨-, -, -, -, ⟨hb, hcp, hl⟩, -, hmu, -, -⟩, hV, h1600⟩ := hG
  have hnx' : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnx
  obtain ⟨hn3, rd3⟩ := out3_keep (M := M) (a := M.getMem (top + 18446744073709550960#64))
    (b := M.getMem (top + 18446744073709550968#64)) (c := M.getMem (top + 18446744073709550976#64)) hC hlim hnx'
  have hmv := Transcript.SumcheckT.hdrV_at 18446744073709550960#64 hmu
  simp only [BitVec.reduceAdd] at hmv
  have hws := vec_slice hV hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hws
  rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at h1600
  simp only [BitVec.reduceAdd] at h1600
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hlay := env.layout
  have hagree : ∀ b : Word, ¬ InRange (regs .x10) 88 b →
      (((M.setMem (regs .x10) (M.getMem (top + 18446744073709550960#64))).setMem (regs .x10 + 8#64)
        (M.getMem (top + 18446744073709550968#64))).setMem (regs .x10 + 16#64)
          (M.getMem (top + 18446744073709550976#64))).getMem b = M.getMem b := fun b hb => by
    unfold InRange at hb
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hheap : ∀ b : Word, b.toNat < (env.next M).toNat → ¬ InRange (regs .x10) 88 b := fun b hb h => by
    unfold InRange at h; omega
  have hh : HeapKept env M (((M.setMem (regs .x10) (M.getMem (top + 18446744073709550960#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709550968#64))).setMem (regs .x10 + 16#64)
        (M.getMem (top + 18446744073709550976#64))) :=
    ⟨by rw [hn3], fun b hb => hagree b (hheap b hb)⟩
  rcases hws with h0 | ⟨hlv, hw, ha⟩
  · omega
  obtain ⟨qn, hqn8, hqn16, hEn, hln⟩ := muW_words hnw
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hqn8 hqn16
  have hpt := hD.2.2.2.1
  refine hok _ _ ⟨⟨rfl, rfl, ⟨hb.mono (by rw [hn3]), hcp, by rw [rd3 _ (by omega) (by omega)]; exact hl⟩,
    base_out3 hB hC hlim, Transcript.NextScalarsT.vecT_stores (hwS.sub (Nat.le_refl _) (by omega)) haS hmv.1
    hmv.2.1 hmv.2.2, ?_, ?_, hw, ha⟩, mu, point, eqZ, eqLane, tv, beta, tk,
    ⟨hrest.1, tr_gen hB hC hT hrest.2 hh fun a _ ha => hagree a ha⟩, ?_, ?_, hD.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · show (M.getMem (top + 18446744073709551472#64)).toNat ≠ 0
    omega
  · show env.Live _ (M.getMem (top + 18446744073709551464#64)) (16 * (M.getMem (top + 18446744073709551472#64)).toNat)
    unfold Env.Live at hlv ⊢
    rw [hn3]
    exact hlv
  · refine vec_copy hD.1 (by rw [hn3]) ?_ ?_ ?_ hh.2
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq,
        BitVec.add_assoc]; rfl
    · rw [MachineState.getMem_setMem_eq, BitVec.add_assoc]; rfl
  · have e1 : M.getMem (top + 18446744073709550896#64) = (((M.setMem (regs .x10)
        (M.getMem (top + 18446744073709550960#64))).setMem (regs .x10 + 8#64)
          (M.getMem (top + 18446744073709550968#64))).setMem (regs .x10 + 16#64)
            (M.getMem (top + 18446744073709550976#64))).getMem (top + 18446744073709550896#64) :=
      (rd3 _ (by omega) (by omega)).symm
    rw [← e1]
    exact ptW_keepH hpt hD.2.2.2.2.1 hh
  · simp only [Tactic.rf]
    rw [hqn8]
    exact hEn.keep fun b hb => hh.2 b (by
      unfold Env.Live at hln; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega)
  · simp only [Tactic.rf]
    rw [hqn16, Model.nextWeightsRust]
    simp
  · simp only [Tactic.rf]; rw [hval]
  · simp only [Tactic.rf]; rw [hval]

/-- `linear_transpose`'s total precondition at the elements `ws`, sealed. -/
@[irreducible] def LtS (env : Env) (ws : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Keccak.LinearTransposeT.PreT env ws regs m
/-- `linear_transpose`'s total postcondition, which holds its first contract's, sealed. -/
@[irreducible] def LtQ (env : Env) (ws : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Keccak.LinearTransposeT.PostT env ws regs m r' m'

theorem ltQ {env : Env} {ws : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : LtQ env ws regs m r' m' ↔ Keccak.LinearTransposeT.PostT env ws regs m r' m' := by
  unfold LtQ; rfl

theorem ltW {env : Env} {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Keccak.LinearTransposeT.SpecT env p j need)
    (ws : List E) :
    HoldsT env p j need (LtS env ws) (LtQ env ws) Spec.Keccak.LinearTranspose.Out AbortStop := by
  unfold LtS LtQ; exact h ws

/-- **`linear_transpose`'s precondition** at the next weights: the slice (`a1`, `a2`) of `1600` elements, live and
    in a window, the result's `weights` (`a0`) owned and aligned. -/
theorem lt_pre {env : Env} {M : MachineState} {ws : List E} {r : Reg → Word} (hl : ws.length = 1600)
    (hE : EListAt M (r .x11) (ws.map Model.limbs)) (h12 : r .x12 = BitVec.ofNat 64 1600)
    (hlv : env.Live M (r .x11) (16 * 1600)) (hwl : InWin env (r .x11) (16 * 1600)) (hal : (r .x11).toNat % 8 = 0)
    (hw : InWin env (r .x10) Layouts.Vec.byteSize) (ha : (r .x10).toNat % 8 = 0)
    (ho : env.Owned M (r .x2) (r .x10) Layouts.Vec.byteSize) (hsp : (r .x2).toNat % 8 = 0) : LtS env ws r M := by
  unfold LtS Keccak.LinearTransposeT.PreT Spec.Keccak.LinearTranspose.Pre SliceArgs TryFromFnT.SliceT
  rw [h12]
  simp only [List.length_map, hl, Layouts.E.byteSize]
  exact ⟨⟨⟨trivial, hE⟩, hlv, ho, hsp⟩, hw, ha, .inr ⟨hwl, hal⟩⟩

/-- The values after `linear_transpose` (instruction 421): the rest `afterBeta`, `mu` and the transposed weights in
    the result, the point, the new claim's value in `s0`, `s1`. -/
def V842 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) : Prop :=
  ∃ (mu point eqZ eqLane tv : List E) (beta : E) (tk : Model.TState),
    Rest env M (regs .x11) t (shOf regs) (regs .x14).toNat c (afterBeta mu point eqZ eqLane tv beta) tk ∧
    MuW env M (regs .x10) mu ∧
    MuW env M (regs .x10 + 48#64) (keccakLinearTranspose (Model.nextWeightsRust eqZ eqLane beta)) ∧
    PtW env M (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64)) point ∧ point ≠ [] ∧
    R .x8 = (Model.limbs (vOf tv beta)).1 ∧ R .x9 = (Model.limbs (vOf tv beta)).2

set_option rv_sym.heap true in
/-- **`linear_transpose` of the next weights with values** (instructions 417 to 420): the transposed weights into
    the result's `weights`. -/
theorem p834W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT : Nat} (hnT : 720 + needT ≤ need)
    (hlt : Keccak.LinearTransposeT.SpecT env p L.linearTransposeE.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : top.toNat ≤ (regs .x10).toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, G10 env ret top regs m R M ∧ V842 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G9 env ret top regs m R M ∧ V834 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 834, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, hpt, hB, hmu, hl0, hlv, hwl, hal'⟩, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hMu,
    hPt, hne, hE, h12, h8, h9⟩
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 := ⟨h2, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hwS := hC.wS
  have hlS := hwS.lt
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hw48 : InWin env (regs .x10 + 48#64) Layouts.Vec.byteSize :=
    hwS.sub (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega)
  have ha48 : (regs .x10 + 48#64).toNat % 8 = 0 := by rw [toNat_add_ofNat (by omega)]; have := hC.aS; omega
  have ho48 : env.Owned M (top + 18446744073709550896#64) (regs .x10 + 48#64) Layouts.Vec.byteSize :=
    oS_at (k := 48) hC hn0 (by omega) (by omega)
  have hsp8 : (top + 18446744073709550896#64).toNat % 8 = 0 := by omega
  have h1600 : (R .x12).toNat = 1600 := by rw [h12]; rfl
  rw [h1600] at hlv hwl
  have hwsl : (Model.nextWeightsRust eqZ eqLane beta).length = 1600 := by simp [Model.nextWeightsRust]
  have hpre := fun (r : Reg → Word) (r2 : r .x2 = top + 18446744073709550896#64)
      (r10 : r .x10 = regs .x10 + 48#64) (r11 : r .x11 = R .x13) (r12 : r .x12 = R .x12) =>
    lt_pre (ws := Model.nextWeightsRust eqZ eqLane beta) (r := r) hwsl (by rw [r11]; exact hE)
      (by rw [r12]; exact h12) (by rw [r11]; exact hlv) (by rw [r11]; exact hwl) (by rw [r11]; exact hal')
      (by rw [r10]; exact hw48) (by rw [r10]; exact ha48) (by rw [r10, r2]; exact ho48) (by rw [r2]; exact hsp8)
  rv_introT hR
  have hX := PLift.up (And.intro hpt (And.intro hmu (And.intro hrest (And.intro hMu (And.intro hPt
    (And.intro h8 h9))))))
  clear hpt hmu hrest hMu hPt h8 h9 hE h12 hlv hwl hal' hl0
  rv_symT hp stop [842] with [hL, hlim] using [ltW hlt (Model.nextWeightsRust eqZ eqLane beta)]
  · exact hpre _ (by rg) (by rg) (by rg) (by rg)
  obtain ⟨hpt, hmu, hrest, hMu, hPt, h8, h9⟩ := hX.down
  have hq := hret1_16
  rw [ltQ] at hq
  obtain ⟨hpost, hvt⟩ := hq
  have hS' := sponge_keep hB hC hlim keep1_2
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_17 hret1_15
    (fun a ha => .inr (.inl (lt_out hlS (by rg) ha).1)) keep1_1
    (hS' fun a ha => .inr (lt_out hlS (by rg) ha).1)
  have hh := heap_call hret1_14 hnx hlim fun a ha => by
    have := (lt_out hlS (by rg) ha).1; unfold InRange at this; omega
  have hsw : M.getMem (top + 18446744073709550896#64) = m1.getMem (top + 18446744073709550896#64) :=
    (rd _ (by omega) fun ho => frame_not_S hC hlim (le_trans hn0 hnx) (by omega) (by omega)
      (lt_out hlS (by rg) ho).1).symm
  obtain ⟨ptr, cap, hv, hfr⟩ := hpost _ (lt_some eqZ eqLane beta)
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hv hfr
  refine hok _ _ ⟨⟨rfl, rfl, ⟨hpt.1.mono hret1_14.1, hpt.2.1, hsw ▸ hpt.2.2⟩, hB1,
    s_keep hC hmu hret1_14 hn0 hnx (by omega) (by omega) (fun a ha => (lt_out hlS (by rg) ha).2),
    hvt⟩, mu, point, eqZ, eqLane, tv, beta, tk,
    ⟨hrest.1, tr_gen hB hC hT hrest.2 hh fun a h1 h2 => rd a (by omega) fun ho => h2 (lt_out hlS (by rg) ho).1⟩,
    muW_keep hMu (by omega) hh.1 fun b hb => ?_, ⟨ptr, cap, hv, ?_⟩, ?_, hne, h8, h9⟩
  · rcases hb with hb | hb
    · exact hh.2 b hb
    · exact rd b (by omega) fun ho => by have := (lt_out hlS (by rg) ho).2; omega
  · unfold Env.Fresh at hfr; unfold Env.Live
    have := hv.len_le
    simp only [List.length_map, Layouts.E.byteSize] at this hfr ⊢
    omega
  · rw [← hsw]; exact ptW_keepH hPt hne hh

/-- A memory agreeing with `M` outside the result's point (`+ 24` to `+ 48`) and value (`+ 72` to `+ 88`). -/
def FinAgr (M X : MachineState) (S : Word) : Prop :=
  ∀ b : Word, (b.toNat < S.toNat + 24 ∨ (S.toNat + 48 ≤ b.toNat ∧ b.toNat < S.toNat + 72) ∨
    S.toNat + 88 ≤ b.toNat) → X.getMem b = M.getMem b

/-- `FinAgr` and `NEXT` kept by a store into the result's point or value. -/
theorem fin_set {env : Env} {M X : MachineState} {S x v : Word} (hwS : InWin env S 88) (h : FinAgr M X S)
    (hn : env.next X = env.next M)
    (hx : (S.toNat + 24 ≤ x.toNat ∧ x.toNat < S.toNat + 48) ∨
      (S.toNat + 72 ≤ x.toNat ∧ x.toNat < S.toNat + 88)) :
    FinAgr M (X.setMem x v) S ∧ env.next (X.setMem x v) = env.next M := by
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact h b hb
  · rw [Tactic.next_setMem (hwS.ne_next (by omega) (by omega)), hn]

/-- **The new claim at the result**: `mu` and the weights kept, the point's header and the value stored. -/
theorem fin_claim {env : Env} {M X : MachineState} {S cap ptr : Word} {mu point w : List E} {v : E}
    (hwS : InWin env S 88) (hA : FinAgr M X S) (hn : env.next X = env.next M)
    (h24 : X.getMem (S + 24#64) = cap) (h32 : X.getMem (S + 32#64) = ptr)
    (h40 : X.getMem (S + 40#64) = BitVec.ofNat 64 point.length)
    (h72 : X.getMem (S + 72#64) = (Model.limbs v).1) (h80 : X.getMem (S + 80#64) = (Model.limbs v).2)
    (hMu : MuW env M S mu) (hW : MuW env M (S + 48#64) w) {len : Word} (hpt : PtW env M cap ptr len point)
    (hne : point ≠ []) (hnS : (env.next M).toNat ≤ S.toNat) :
    Spec.Keccak.VerifyLayer.ClaimAt env X S ⟨v, mu, point, w⟩ := by
  have hlS := hwS.lt
  have e48 : (S + 48#64).toNat = S.toNat + 48 := toNat_add_ofNat (by omega)
  have hl := ptW_live hpt hne
  obtain ⟨n, hc, hle, hlt, -, hE, -⟩ := hpt
  have hnl : ∀ b : Word, b.toNat < (env.next M).toNat → b.toNat < S.toNat := fun b hb => by omega
  refine ⟨?_, ⟨ptr, n, ⟨?_, ?_, ?_, by simpa using hle, hlt, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [Layouts.KeccakClaim.mu, BitVec.add_zero]
    exact muW_keep hMu (by omega) (by rw [hn]) fun b hb => hA b (by
      rcases hb with hb | hb
      · exact .inl (by have := hnl b hb; omega)
      · exact .inl hb.2)
  · simp only [Layouts.KeccakClaim.point]
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; exact h32
  · simp only [Layouts.KeccakClaim.point]
    rw [Runtime.VecHdrT.vecCap_eq, h24, hc]
  · simp only [Layouts.KeccakClaim.point]
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; simp only [List.length_map]; exact h40
  · exact hE.keep fun b hb => hA b (.inl (by
      unfold Env.Live at hl; unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb
      have := hnl b (by omega); omega))
  · unfold Env.Live at hl ⊢; rw [hn]; simpa only [List.length_map, Layouts.E.byteSize] using hl
  · simp only [Layouts.KeccakClaim.weights]
    exact muW_keep hW (by omega) (by rw [hn]) fun b hb => hA b (by
      rcases hb with hb | hb
      · exact .inl (by have := hnl b hb; omega)
      · exact .inr (.inl ⟨by omega, by omega⟩))
  · simp only [EAt, Layouts.KeccakClaim.value, Layouts.E.c0, Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero]
    exact ⟨h72, h80⟩

/-- The five stores of the point's header and the value into the result keep `FinAgr` and `NEXT`. -/
theorem fin_agr5 {env : Env} {M : MachineState} {S : Word} (hwS : InWin env S 88) (v1 v2 v3 v4 v5 : Word) :
    FinAgr M (((((M.setMem (S + 24#64) v1).setMem (S + 32#64) v2).setMem (S + 40#64) v3).setMem (S + 72#64)
      v4).setMem (S + 80#64) v5) S ∧
    env.next (((((M.setMem (S + 24#64) v1).setMem (S + 32#64) v2).setMem (S + 40#64) v3).setMem (S + 72#64)
      v4).setMem (S + 80#64) v5) = env.next M := by
  have hlS := hwS.lt
  have e : ∀ k : Nat, k < 88 → (S + BitVec.ofNat 64 k).toNat = S.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  obtain ⟨a1, n1⟩ := fin_set (x := S + 24#64) (v := v1) hwS (fun _ _ => rfl) rfl
    (.inl ⟨by have := e 24 (by omega); omega, by have := e 24 (by omega); omega⟩)
  obtain ⟨a2, n2⟩ := fin_set (x := S + 32#64) (v := v2) hwS a1 n1
    (.inl ⟨by have := e 32 (by omega); omega, by have := e 32 (by omega); omega⟩)
  obtain ⟨a3, n3⟩ := fin_set (x := S + 40#64) (v := v3) hwS a2 n2
    (.inl ⟨by have := e 40 (by omega); omega, by have := e 40 (by omega); omega⟩)
  obtain ⟨a4, n4⟩ := fin_set (x := S + 72#64) (v := v4) hwS a3 n3
    (.inr ⟨by have := e 72 (by omega); omega, by have := e 72 (by omega); omega⟩)
  exact fin_set (x := S + 80#64) (v := v5) hwS a4 n4
    (.inr ⟨by have := e 80 (by omega); omega, by have := e 80 (by omega); omega⟩)

set_option rv_sym.heap true in
/-- **The point and the value into the result with values** (instructions 421 to 427), to the return: the result
    holds the new claim, the transcript the run's last state (`VerifyLayer.Post`'s `Ok` branch). -/
theorem p842W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : top.toNat ≤ (regs .x10).toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hret : RetKW env p i Q ret top rest regs m t c) :
    ∀ R M, G10 env ret top regs m R M ∧ V842 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, hpt, hB, hmu, hwv⟩, mu, point, eqZ, eqLane, tv, beta, tk, hrest, hMu, hWv, hPt, hne,
    h8, h9⟩
  have hR : R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 := ⟨h2, h23⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnx := hB.1.1.2.1
  have hlay := env.layout
  have e0 : (top + 18446744073709550896#64).toNat = top.toNat - 720 := by tn
  have hsp8 : (top + 18446744073709550896#64).toNat % 8 = 0 := by omega
  have hnS : (env.next M).toNat ≤ (regs .x10).toNat := by omega
  rv_introT hR
  have hX := PLift.up (And.intro hpt (And.intro hmu (And.intro hwv (And.intro hrest (And.intro hMu (And.intro hWv
    (And.intro hPt (And.intro h8 h9))))))))
  clear hpt hmu hwv hrest hMu hWv hPt h8 h9
  rv_symT hp stop [866] with [hlim]
  obtain ⟨hpt, hmu, hwv, hrest, hMu, hWv, hPt, h8, h9⟩ := hX.down
  obtain ⟨b2, v0, v48, hv⟩ := st2 hC hlim (le_trans hn0 hnx) hB hmu hwv hpt
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
  have hsp : ((M.setMem (regs .x10 + 24#64) (R .x26)).setMem (regs .x10 + 32#64) (R .x18)).getMem
      (top + 18446744073709550896#64) = M.getMem (top + 18446744073709550896#64) := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  rw [hsp] at hv
  obtain ⟨b3, hcl⟩ := fin3 (v := R .x8) (w := R .x9) hC hlim b2 v0 v48 hv
  refine hret _ _ ⟨⟨rfl, b3, fun _ => hcl⟩, ?_⟩
  have e := hrest.1
  simp only [Spec.Keccak.VerifyLayer.Post]
  rw [e, run_beta]
  obtain ⟨hA, hN⟩ := fin_agr5 (M := M) hwS (R .x26) (R .x18) (M.getMem (top + 18446744073709550896#64))
    (R .x8) (R .x9)
  have hlen : M.getMem (top + 18446744073709550896#64) = BitVec.ofNat 64 point.length := by
    obtain ⟨n, -, -, -, hl, -⟩ := hPt; exact hl
  refine ⟨fin_claim hwS hA hN ?_ ?_ ?_ ?_ ?_ hMu hWv hPt hne hnS,
    tr_gen hB hC hT hrest.2 ⟨by rw [hN], fun b hb => hA b (.inl (by omega))⟩ fun a _ ha => hA a ?_⟩
  all_goals try simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  all_goals first | exact hlen | exact h8 | exact h9 | (unfold InRange at ha; omega)

/-- **From the second grind (instruction 348) to the return, with values**: every `Err` stored into the result where
    the run fails, the new claim and the transcript where it succeeds, returned through `hret`. -/
theorem partsDW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needT needF needP needM needL : Nat} (hnB : 720 + needB ≤ need)
    (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need) (hnT : 720 + needT ≤ need) (hnF : 720 + needF ≤ need)
    (hnP : 720 + needP ≤ need) (hnM : 720 + needM ≤ need) (hnL : 720 + needL ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GcF env p L.grindCheck.idx needG) (hsa : SmF env p L.sample.idx needS)
    (htf : TryFromFnW.FnT env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    (hfi : Runtime.FromIterEW.FnT env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needF)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hlt : Keccak.LinearTransposeT.SpecT env p L.linearTransposeE.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : top.toNat ≤ (regs .x10).toNat) (hT : top.toNat ≤ (regs .x11).toNat)
    (hne : c.point ≠ []) (hret : RetKW env p i Q ret top rest regs m t c) :
    ∀ R M, G6 env ret top regs m R M ∧ V696 env top regs M t c R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have k834 := p834W env p i L hp hL hnL hlt hstop hstk hal hW hC hS hT
    (p842W env p i L hp hlim hal hW hC hS hT hret)
  have k782 := p782W env p i L hp hL hnM hmul hstk hal hW hC hT
    (p802W env p i L hp hL hnM hmul hstk hal hW hC hT (p814W env p i L hp hlim hal hW hC hS hT k834))
  have k732 := p732W env p i L hp hL hnT htf hstop hstk hal hW hC hT
    (p752W env p i L hp hL hnF hfi hstop hstk hal hW hC hT (p772W env p i L hp hL hnP hpb hstop hstk hal hW k782))
  have k696 := p696W env p i L hp hL hnB hgb hstk hal hW hC hT
    (p704W env p i L hp hL hnG hgc hstop hstk hal hW hC hT (e718W env p i L hp hlim hW hC hret)
      (p724W env p i L hp hL hnS hsa hstop hstk hal hW hC hT k732))
  exact fun R M ⟨hG, hV⟩ => k696 R M ⟨hG, dw_of hV hne⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.tr_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.tr_gen

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p782W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p782W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p802W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p802W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p814W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p814W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p834W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p834W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p842W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p842W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.fin_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.fin_claim

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.partsDW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.partsDW
