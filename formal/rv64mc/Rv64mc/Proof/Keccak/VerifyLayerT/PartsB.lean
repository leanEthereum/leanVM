/-
  Rv64mc.Proof.Keccak.VerifyLayerT.PartsB

  The parts of `verify_layer`'s total proof (`VerifyLayerT`) from the first grind (instruction 153) to the second
  `sumcheck` (215): `grinding_bits` (`p306`), `grind_check` (`p314`, its `Err` into the result), the sample
  (`p336`), `instance_weights` (`p344`), `kappa`'s sum (`p356`), `poly_eval` over the product (`p368`), the
  equalities' `Vec<Option<E>>` (`p386`, `p392`) and the first `sumcheck` (`p404`, its `Err` into the result);
  `partsB` composes them.

  ## Main definitions

  * `H1`, `HM`, `EqV`, `HE`

  ## Main results

  * `vec_rd`, `vec_rd'`, `fr`, `slot_in`, `frame_not_tr`, `sum_vec`, `own_vec`, `src_vec`, `src_claim`, `eq_vec`
  * the parts: `p306`, `p314`, `e328`, `p336`, `p344`, `p356`, `p368`, `p386`, `p392`, `p404`, `e560`; `partsB`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT.Head

namespace Rv64mc.Proof.Keccak.VerifyLayerT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- `G1`, and the niche `-1` in `s0` (instruction 162 on). -/
def H1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G1 env ret top regs m R M ∧ R .x8 = 18446744073709551615#64

/-- `H1` and `MuV` (instruction 178 on). -/
def HM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  H1 env ret top regs m R M ∧ MuV env top M

/-- The equalities' `Vec<Option<E>>` (`sp + 0x58`, `24`-byte elements) a vector's. -/
def EqV (env : Env) (top : Word) (M : MachineState) : Prop := VecT env M (top + 18446744073709550984#64) 24

/-- `HM` and `EqV` (instruction 202 on). -/
def HE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  HM env ret top regs m R M ∧ EqV env top M

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A frame vector kept** by a call that left every frame word as it was (`rd`), `NEXT` not lower. -/
theorem vec_rd {env : Env} {M X : MachineState} {top c : Word} {s : Nat} (h : VecT env M (top + c) s)
    (hc : 18446744073709550896 ≤ c.toNat) (htop : 720 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → X.getMem a = M.getMem a) : VecT env X (top + c) s := by
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  exact Layout.FormReprT.vecT_keep h hn fun b h1 _ => rd b (by omega)

/-- A frame word `top + c` (`c = 2 ^ 64 - k`) as a number. -/
theorem fr {top c : Word} {k : Nat} (hck : c.toNat + k = 18446744073709551616) (htop : k ≤ top.toNat) :
    (top + c).toNat = top.toNat - k := by
  have := top.isLt
  rw [BitVec.toNat_add]; omega

/-- **A frame vector kept** (at `top - k`) by a call writing none of its words (`out'`), `rd` reading the frame's
    other words as before. -/
theorem vec_rd' {env : Env} {M X : MachineState} {top c : Word} {s k : Nat} {out' : Word → Prop}
    (h : VecT env M (top + c) s) (hck : c.toNat + k = 18446744073709551616) (hk : k ≤ 720)
    (htop : 720 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 720 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a)
    (hno : ∀ a : Word, top.toNat - k ≤ a.toNat → a.toNat < top.toNat - k + 24 → ¬ out' a) :
    VecT env X (top + c) s := by
  have e := fr (top := top) hck (by omega)
  exact Layout.FormReprT.vecT_keep h hn fun b h1 h2 => rd b (by omega) (hno b (by omega) (by omega))

/-- A callee's `n`-byte result slot at the frame word `top + c` (`c = 2 ^ 64 - k`): a word it writes lies in it, in
    the frame below the slots. -/
theorem slot_in {top c a : Word} {k n : Nat} (hck : c.toNat + k = 18446744073709551616) (hk : n + 104 ≤ k)
    (hk' : k ≤ 720) (htop : 720 ≤ top.toNat) (h : InRange (top + c) n a) :
    (top.toNat - k ≤ a.toNat ∧ a.toNat < top.toNat - k + n) ∧
      (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := by
  have e := fr (top := top) hck (by omega)
  unfold InRange at h
  omega

/-- A word of the frame is neither the transcript's sponge nor its stream offset: the transcript is owned by the
    caller. -/
theorem frame_not_tr {env : Env} {m : MachineState} {top T a : Word} (hO : OwnedT env m top T)
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (h1 : top.toNat - 720 ≤ a.toNat) (h2 : a.toNat < top.toNat) :
    ¬ (InRange T Layouts.Sponge.byteSize a ∨ a = T + BitVec.ofNat 64 Layouts.Transcript.stream_offset) := by
  have hlay := env.layout
  obtain ⟨⟨hO1, hO2⟩, -⟩ := hO
  simp only [Layouts.Transcript.byteSize] at hO1 hO2
  rintro (h | h)
  · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
  · have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)] at this
    simp only [Layouts.Transcript.stream_offset] at this
    omega

set_option rv_sym.heap true in
/-- An `Err` (`s0 = -1`, `a0`, `a1`) into the result (instruction 164), to the return. -/
theorem e328 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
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
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- `grinding_bits(46)` (instructions 153 to 156). -/
theorem p306 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 720 + needB ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, G1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, h25, h27, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB hV)
  clear hB hV
  rv_symT hp stop [314] with [hL, hlim] using [hgb]
  obtain ⟨hB, hV⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2
  exact hok _ _ ⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩

set_option rv_sym.heap true in
/-- `grind_check` (instructions 157 to 161), then the branch on its result: `Err` into the result (164) to the
    return, or the sample (168). -/
theorem p314 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 720 + needG ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10 ∧
      R .x8 = 18446744073709551615#64) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, H1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h23, h25, h27, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 h27))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up hV
  clear hV
  rv_symT hp stop [328, 336] with [hL, hlim] using [hgc]
  · exact hB.2.1.1.2.2.2
  all_goals
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_30 hret1_15 (fun a ha => by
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
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩

set_option rv_sym.heap true in
/-- The sample (instructions 168 to 170): `Sponge::sample` on the transcript's sponge. -/
theorem p336 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 720 + needS ≤ need)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, H1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 344, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, H1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩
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
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_20 hret1_15 (fun a ha => by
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
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩

set_option rv_sym.heap true in
/-- `instance_weights(s)` into the frame (`sp + 0x40`, instructions 173 to 177): `MuV`. -/
theorem p344 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI : Nat} (hnI : 720 + needI ≤ need)
    (hiw : InstanceWeightsT.specT env p L.instanceWeights.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HM env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 356, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, H1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 344, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB hV)
  clear hB hV
  rv_symT hp stop [356] with [hL, hlim] using [hiw]
  obtain ⟨hB, hV⟩ := hX.down
  have hio : ∀ r a, Spec.Keccak.InstanceWeights.Out r M a → r .x10 = top + 18446744073709550960#64 →
      (top.toNat - 656 ≤ a.toNat ∧ a.toNat < top.toNat - 656 + 24) ∧
        (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := fun r a ha h10 => by
    unfold Spec.Keccak.InstanceWeights.Out at ha
    rw [h10] at ha
    exact slot_in (by decide) (by decide) (by decide) (by omega) ha
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_24 hret1_15
    (fun a ha => .inl (hio _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2)
      fun a ha => .inl (hio _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).2)
  have hV1 : ProdV env top m1 := by
    refine vec_rd' (k := 680) (c := 18446744073709550936#64) hV (by decide) (by decide) (by omega)
      hret1_14.1 rd ?_
    intro a h1 h2 h
    have := (hio _ a h (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])).1
    omega
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

/-- `E::sum`'s precondition from a frame vector's `VecT`. -/
theorem sum_vec {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    M.getMem (a + 16#64) = 0#64 ∨ env.Live M (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧
      InWin env (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) ∧ (M.getMem (a + 8#64)).toNat % 8 = 0 := by
  rcases vec_slice h hnx with h0 | h1
  · exact .inl (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  · exact .inr h1

set_option rv_sym.heap true in
/-- `kappa = E::sum(mu)` (instructions 178 to 183). -/
theorem p356 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 720 + needE ≤ need)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HM env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 368, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HM env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 356, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩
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
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu hsv)))
  clear hB hV hmu hsv
  rv_symT hp stop [368] with [hL, hlim] using [hes']
  · exact hX.down.2.2.2
  obtain ⟨hB, hV, hmu, -⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩, rfl⟩,
    vec_rd hmu (by decide) (by omega) hret1_14.1 rd⟩

/-- A frame vector's elements `OwnSlice`, for any stack pointer: they are live. -/
theorem own_vec {env : Env} {M : MachineState} {a sp : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Multilinear.OwnSliceT.OwnSlice env M sp (M.getMem (a + 8#64)) (M.getMem (a + 16#64)).toNat := by
  rcases vec_slice h hnx with h0 | ⟨hl, hw, ha⟩
  · exact .inl h0
  · exact .inr ⟨⟨.inl hl, hw.lt⟩, hw, ha⟩

set_option rv_sym.heap true in
/-- `poly_eval(product, s)` (instructions 184 to 192). -/
theorem p368 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HM env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HM env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 368, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hpe' := Multilinear.PolyEvalSafeT.polySafe hpe
  have hos := own_vec (sp := top + 18446744073709550896#64) hV hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hos
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu hos)))
  clear hB hV hmu hos
  rv_symT hp stop [386] with [hL, hlim] using [hpe']
  · exact hX.down.2.2.2
  obtain ⟨hB, hV, hmu, -⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_16 hret1_15 keep1_1 keep1_2
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, hB1, vec_rd hV (by decide) (by omega) hret1_14.1 rd⟩, rfl⟩,
    vec_rd hmu (by decide) (by omega) hret1_14.1 rd⟩

/-- A vector's elements as `from_iter`'s source `[ptr, ptr + len << 4)`. -/
theorem src_vec {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    Runtime.FromIterOptT.SrcT env (M.getMem (a + 8#64)) (M.getMem (a + 8#64) + M.getMem (a + 16#64) <<< 4) := by
  obtain ⟨-, hl, hc⟩ := Layout.FormReprT.vecT_buf h
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq] at hl
  rw [Runtime.VecHdrT.vecCap_eq] at hc
  have e4 : (M.getMem (a + 16#64) <<< 4).toNat = 16 * (M.getMem (a + 16#64)).toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rcases vec_slice h hnx with h0 | ⟨-, hw, ha⟩
  · have z : M.getMem (a + 16#64) <<< 4 = 0#64 := BitVec.eq_of_toNat_eq (by rw [e4, h0]; rfl)
    rw [z, BitVec.add_zero]
    exact ⟨Nat.le_refl _, by simp, .inl rfl⟩
  · have hlt := hw.lt
    have e : (M.getMem (a + 8#64) + M.getMem (a + 16#64) <<< 4).toNat =
        (M.getMem (a + 8#64)).toNat + 16 * (M.getMem (a + 16#64)).toNat := by
      rw [BitVec.toNat_add, e4]; omega
    unfold Runtime.FromIterOptT.SrcT
    rw [e]
    refine ⟨by omega, by omega, .inr ⟨?_, ha⟩⟩
    rw [show (M.getMem (a + 8#64)).toNat + 16 * (M.getMem (a + 16#64)).toNat - (M.getMem (a + 8#64)).toNat =
      16 * (M.getMem (a + 16#64)).toNat by omega]
    exact hw

/-- The claim's point as `from_iter`'s source. -/
theorem src_claim {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    Runtime.FromIterOptT.SrcT env (M.getMem (regs .x15 + 32#64))
      (M.getMem (regs .x15 + 32#64) + M.getMem (regs .x15 + 40#64) <<< 4) := by
  have h := src_vec (claim_keep hB hC hlim).2.2.2.1 hB.1.1.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
  exact h

set_option rv_sym.heap true in
/-- The point's length read (instructions 193 to 195). -/
theorem p386 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HM env ret top regs m R M ∧ R .x10 = M.getMem (regs .x15 + 40#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HM env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩
  have hc0 := hB.1.2.1
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV hmu))
  clear hB hV hmu
  rv_symT hp stop [392] with [hstk]
  obtain ⟨hB, hV, hmu⟩ := hX.down
  exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB, hV⟩, rfl⟩, hmu⟩, rfl⟩

set_option rv_sym.heap true in
/-- The equalities `claim.point.iter().copied().map(Some).collect()` into the frame (`sp + 0x58`, instructions 196
    to 201): `EqV`. -/
theorem p392 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 720 + needF ≤ need)
    (hfo : Runtime.FromIterOptT.FromIterSpecT env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, HE env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HM env ret top regs m R M ∧ R .x10 = M.getMem (regs .x15 + 40#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 392, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, h10⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hsrc := src_claim hB hC (by omega)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 (And.intro h8 h10))))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hmu hsrc)))
  clear hB hV hmu hsrc
  rv_symT hp stop [404] with [hL, hlim] using [hfo]
  · exact hX.down.2.2.2.1
  · exact hX.down.2.2.2.2.1
  · exact hX.down.2.2.2.2.2
  obtain ⟨hB, hV, hmu, -⟩ := hX.down
  have hso : ∀ r a, SretVecOut r M a → r .x10 = top + 18446744073709550984#64 →
      (top.toNat - 632 ≤ a.toNat ∧ a.toNat < top.toNat - 632 + 24) ∧
        (top.toNat - 720 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := fun r a ha h10 => by
    unfold SretVecOut at ha
    rw [h10] at ha
    exact slot_in (by decide) (by decide) (by decide) (by omega) ha
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_24 hret1_15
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
  exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hB1, hV1⟩, rfl⟩, hmu1⟩,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

/-- The equalities' elements as `sumcheck`'s `eq_factors`: none, or in the statement's windows and aligned. -/
theorem eq_vec {env : Env} {M : MachineState} {top : Word} (h : EqV env top M) (hW : Windows env top M)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    M.getMem (top + 18446744073709551000#64) = 0#64 ∨
      inWindow (M.getMem (top + 18446744073709550992#64)) (24 * (M.getMem (top + 18446744073709551000#64)).toNat)
        = true ∧ (M.getMem (top + 18446744073709550992#64)).toNat % 8 = 0 := by
  have hb := (Layout.FormReprT.vecT_buf h).1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hb
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb
  rcases hb with h0 | ⟨hge, hl, hal⟩
  · exact .inl (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  · unfold Env.Live at hl
    exact .inr ⟨Runtime.MemsetT.InWin.inWindow (.inl ⟨hge, by omega⟩) hW, hal⟩

set_option rv_sym.heap true in
/-- An `Err` (`-1`, `s2`, `s1`) of `sumcheck` into the result (instruction 280), to the return. -/
theorem e560 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩) :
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
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- The first `sumcheck(value, 3, &equalities)` into the frame (`sp + 0xa0`, instructions 202 to 210), then the
    branch on its tag: `Err` (instruction 280) or the point in `s10`, `s2`, `s1` (215). -/
theorem p404 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 720 + needC ≤ need)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550896#64 ∧ R .x23 = regs .x10) ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 560, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, G3 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HE env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 404, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨⟨h2, h23, h25, h27, hB, hV⟩, h8⟩, hmu⟩, heq⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hc0 hn0
  have hef := eq_vec heq hWM hnM
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h27 h8)))
  rv_introT hR
  have hX := PLift.up (And.intro hV hmu)
  clear hV hmu heq
  rv_symT hp stop [560, 430] with [hL, hlim] using [hsc]
  · exact hB.2.1.1.2.2.2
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
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      rcases hso _ a ha (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) with h | h | h
      · exact .inl h.2
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 hT1.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hmu1 : MuV env top m1 := by
      refine vec_rd' (k := 656) (c := 18446744073709550960#64) hmu (by decide) (by decide) (by omega)
        hret1_14.1 rd ?_
      intro a h1 h2 h
      have q1 : top.toNat - 720 ≤ a.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
      have q2 : a.toNat < top.toNat := by omega
      rcases hso _ a h (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) with h | h | h
      · omega
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inl h)
      · exact frame_not_tr hC.tO hlim hnx q1 q2 (.inr h)
  · exact herr _ _ ⟨⟨rfl, rfl⟩, hB1⟩
  · have hv := Transcript.SumcheckT.hdrV_at 18446744073709551056#64 (hret1_30 hc).1
    simp only [BitVec.reduceAdd] at hv
    exact hok _ _ ⟨rfl, rfl, rfl, rfl, hv, hB1, hmu1⟩

/-- **From the first grind (instruction 153) to the second `sumcheck` (215)**: the parts composed, every `Err`
    stored into the result and returned through `hret`. -/
theorem partsB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needI needE needP needF needC : Nat} (hnB : 720 + needB ≤ need)
    (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need) (hnI : 720 + needI ≤ need) (hnE : 720 + needE ≤ need)
    (hnP : 720 + needP ≤ need) (hnF : 720 + needF ≤ need) (hnC : 720 + needC ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hiw : InstanceWeightsT.specT env p L.instanceWeights.idx needI)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfo : Runtime.FromIterOptT.FromIterSpecT env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needF)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩)
    (hG3 : ∀ R M, G3 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 430, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, G1 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 306, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have k404 := p404 env p i L hp hL hnC hsc hstop hstk hal hW hC (e560 env p i L hp hlim hW hC hret) hG3
  have k386 := p386 env p i L hp hlim hal hW hC (p392 env p i L hp hL hnF hfo hstop hstk hal hW hC k404)
  have k344 := p344 env p i L hp hL hnI hiw hstop hstk hal hW hC
    (p356 env p i L hp hL hnE hes hstk hal hW hC (p368 env p i L hp hL hnP hpe hstk hal hW hC k386))
  exact p306 env p i L hp hL hnB hgb hstk hal hW hC (p314 env p i L hp hL hnG hgc hstop hstk hal hW hC
    (e328 env p i L hp hlim hW hC hret) (p336 env p i L hp hL hnS hsa hstop hstk hal hW hC k344))

end Rv64mc.Proof.Keccak.VerifyLayerT
