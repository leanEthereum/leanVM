/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyT

  `Transcript::sumcheck_round_poly(count, claim, eq_factor) -> Result<Vec<E>, VerifierError>` is total (`specT`): from
  `next_scalar`'s precondition (the transcript `TranscriptAtT` and owned with its proof, the result's slot owned, in a
  window, aligned, apart from both) and `eq_factor`'s `Option<E>` in the statement's windows (`inWindow`) and aligned,
  it returns with `next_scalars`' postcondition (the transcript `TranscriptAtT` and owned again, its proof's address
  kept, the slot a vector unless `Err`), writing at most the slot, the sponge and the stream offset besides what it
  allocates, or ends the run with `a0 = 2`. Safety only: the partial contract's polynomial
  (`Spec/Transcript/SumcheckRoundPoly.lean`) needs `next_scalars`' and `E::mul`'s functional contracts.

  The parts are in `SumcheckRoundPolyT.Parts`; this module adds the join after `concat` (`join`: `grinding_bits`,
  `grind_check`), the `Ok` return (`ok136`), and composes them (`kept`).

  ## Main definitions

  * `PreT`, `PostT`, `specT`

  ## Main results

  * `hdrV_sp`, `join`, `ok136`, `kept`, `total`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyT.Parts

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx OkVec PostK)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

/-- The total precondition: `next_scalar`'s (`NextScalarT.PreT`: the transcript (`a1`) `TranscriptAtT` and owned
    with its proof, the result's slot (`a0`) owned, in a window, 8-byte aligned, apart from both), and the
    `Option<E>` (`a5`) in the statement's windows (`inWindow`: the heap, the static data or the stack; at three of
    `sumcheck`'s eight call sites it is an element of a static `&[None; N]`) and 8-byte aligned. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  NextScalarT.PreT env regs m ∧ inWindow (regs .x15) 24 = true ∧ (regs .x15).toNat % 8 = 0

/-- The total postcondition: `next_scalars`' (`NextScalarsT.PostT`): the transcript `TranscriptAtT` and owned again,
    its proof's address kept, and, unless the slot holds `Err` (the niche `-1`), the slot a vector (`OkVec`). -/
abbrev PostT (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  NextScalarsT.PostT env regs m r' m'

/-- **The total contract of `Transcript::sumcheck_round_poly`**: `PreT` to `PostT`, writing at most the slot, the
    sponge and the stream offset (`NextScalar.Out`, the partial contract's), or ending the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) (NextScalar.Out Layouts.ResultVecE.byteSize) (Stop := AbortStop)

/-- **The header of a vector at `sp`** (`VecT`) read into `HdrV`. -/
theorem hdrV_sp {env : Env} {M : MachineState} {top : Word} (h : VecT env M (top + 18446744073709551440#64) 16) :
    HdrV env M (M.getMem (top + 18446744073709551440#64)) (M.getMem (top + 18446744073709551448#64))
      (M.getMem (top + 18446744073709551456#64)) := by
  obtain ⟨bc, bp, cc, -, cl⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 M
  obtain ⟨-, ⟨-, -, h3, h4⟩, h5⟩ := h
  rw [bc, bp] at h3
  rw [bc] at h4
  rw [cc, cl] at h5
  exact ⟨h3, h4, h5⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `BaseM` and the vector at `sp` across a call writing nothing outside its stack, the sponge kept. -/
theorem keep_none {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hB : BaseM env ret top regs m M) (hV : VecT env M (top + 18446744073709551440#64) 16)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551440#64) (fun _ => False) M X) (hc : X.code = M.code) (hs : env.Static X)
    (k1 : ∀ a : Word, top + 18446744073709551440#64 ≤ a → X.getMem a = M.getMem a)
    (k2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551440#64).toNat ≤ a.toNat →
      X.getMem a = M.getMem a) :
    BaseM env ret top regs m X ∧ VecT env X (top + 18446744073709551440#64) 16 := by
  refine ⟨(base_call hB hlim hf hc hs (fun _ h => h.elim) (fun a h _ => k1 a h)
    (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => k2 a h) fun _ h => h.elim)).1, ?_⟩
  have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  exact Layout.FormReprT.vecT_keep hV hf.1 fun b h1 _ => k1 b (Tactic.le_of_toNat (by omega))

set_option rv_sym.heap true in
/-- `grinding_bits` (instructions 117 to 121), to `grind_check`'s arguments (122). -/
theorem join_b (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 176 + needB ≤ need)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnext : ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hV hB)
  clear hV hB
  rv_symT hp stop [244] with [hL, hlim] using [hgb]
  obtain ⟨hV, hB⟩ := hX.down
  exact hnext _ _ ⟨⟨rfl, rfl, rfl⟩, keep_none hB hV hlim hret1_14 hret1_17 hret1_15 keep1_1 keep1_2⟩

/-- A word of the frame is neither the transcript's sponge nor its stream offset (`GrindCheck.Out`): the
    transcript is owned by the caller. -/
theorem frame_not_out {env : Env} {ret top a : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (h1 : top.toNat - 176 ≤ a.toNat) (h2 : a.toNat < top.toNat) :
    ¬ GrindCheck.Out (Lprog.updReg (fun _ => 0#64) .x10 (regs .x11)) M a := by
  obtain ⟨hM, hT, hO, -⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have ha := hT.2.1.lt
  obtain ⟨⟨hO1, hO2⟩, -⟩ := id hO
  simp only [Layouts.Transcript.byteSize] at ha hO1 hO2
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  simp only [GrindCheck.Out, Lprog.updReg_apply, ↓reduceIte, InRange, Layouts.Sponge.byteSize, not_or]
  refine ⟨by omega, fun h => ?_⟩
  have := congrArg BitVec.toNat h
  rw [h336] at this
  omega

set_option rv_sym.heap true in
/-- `grind_check` (instructions 122 to 125), then the branch on its result: `Err` (instruction 128) or `Ok`
    (136). -/
theorem join_c (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 176 + needG ≤ need)
    (hgc : GrindCheckT.specT env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (herr : ∀ R M, BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 256, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 244, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hX := PLift.up hV
  clear hV
  rv_symT hp stop [256, 272] with [hL, hlim] using [hgc]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB
                 assumption)
  all_goals
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_30 hret1_15 (fun a ha => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      exact Or.inr ha) keep1_1 hT1.1
    have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
    have hV1 := Layout.FormReprT.vecT_keep hX.down hret1_14.1 fun b h1 h2 =>
      rd1 b (by omega) (frame_not_out hB hlim (by omega) (by omega))
  · exact hok _ _ ⟨⟨rfl, rfl, rfl⟩, hB1, hV1⟩
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, hB1⟩

set_option rv_sym.heap true in
/-- `Ok` of the vector at `sp` into the slot (instruction 136), the return. -/
theorem ok136 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) (NextScalar.Out Layouts.ResultVecE.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 176 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, BRegs top regs R ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709551440#64) 16 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hV⟩
  obtain ⟨hb, hcV, hlV⟩ := hdrV_sp hV
  clear hV
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have o : ∀ k : Nat, k < 24 →
        NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) :=
      fun k hk => Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by
        simp only [Layouts.ResultVecE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 24 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : NextScalar.Out Layouts.ResultVecE.byteSize regs m (regs .x10) :=
      Or.inl ⟨Nat.le_refl _, by simp only [Layouts.ResultVecE.byteSize]; omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.1
  · exact (NextScalarsT.sret_spongeT hwS hsT hC.apST hlT).2.2.2
  · exact fun _ => NextScalarsT.vecT_stores hwS haS hb hcV hlV

set_option rv_sym.heap true in
/-- **`sumcheck_round_poly` returns `PostK`**: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NextScalarsT.specT env p L.nextScalars.idx needN) (hn1 : NextScalarT.specT env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcat : Runtime.ConcatVecET.SpecT env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GrindCheckT.specT env p L.grindCheck.idx needG) :
    HoldsT env p i need (PreT env) (PostK env) (NextScalar.Out Layouts.ResultVecE.byteSize)
      (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12,
    hpre_13, hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_23, hpre_24⟩,
    hpre_21, hpre_22⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24
  have hn : 176 ≤ need := by omega
  have hJ := join_b env p i L hp hL hnB hgb hpre_3 hpre_27 hpre_28
    (join_c env p i L hp hL hnG hgc hstop hpre_3 hpre_27 hpre_28 (err128 env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC)
      (ok136 env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC))
  have hE := err132 env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC
  have hA := a_ns env p i L hp hL hnN hns hstop hpre_3 hpre_27 hpre_28 hE
    (a_as env p i L hp hL hnA hnE hal hes hstop hpre_3 hpre_27 hpre_28
      (a_mul env p i L hp hL hnM hmul hpre_3 hpre_27 hpre_28 hC
        (a_cat env p i L hp hL hnC hcat hstop hpre_3 hpre_27 hpre_28 hJ)))
  have hB := b_n1 env p i L hp hL hnS hn1 hstop hpre_3 hpre_27 hpre_28
    (err74 env p i L hp hk hpre_3 hn hpre_27 hpre_28 hC)
    (b_ns env p i L hp hL hnN hns hstop hpre_3 hpre_27 hpre_28 hE
      (b_as env p i L hp hL hnA hnE hal hes hstop hpre_3 hpre_27 hpre_28 hC
        (b_cat env p i L hp hL hnC hcat hstop hpre_3 hpre_27 hpre_28 hJ)))
  have hrest := pro_ok env p i L hp hpre_3 hn hpre_27 hpre_25 hpre_26 hA hB
  rv_symT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  refine hrest _ _ ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 7 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2

/-- **`Transcript::sumcheck_round_poly` is total**, from `kept` and `NextScalar.Out`'s frame
    (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NextScalarsT.specT env p L.nextScalars.idx needN) (hn1 : NextScalarT.specT env p L.nextScalar.idx needS)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcat : Runtime.ConcatVecET.SpecT env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GrindCheckT.specT env p L.grindCheck.idx needG) : specT env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnN hnS hnA hnE hnM hnC hnB hnG hns hn1 hal hes hmul hcat hgb hgc)
    (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hV⟩, hc⟩ => by
      have hT := hP.1.1.1.frameS hK (he.2 ▸ hP.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1).1
        (NextScalarT.out_miss hP.1.1).2
      exact ⟨⟨ha, hf, hst', hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.SumcheckRoundPolyT

/-- info: 'Rv64mc.Proof.Transcript.SumcheckRoundPolyT.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckRoundPolyT.total
