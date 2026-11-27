/-
  Rv64mc.Proof.Transcript.SumcheckT

  `verifier::transcript::sumcheck(transcript, claim, count, eq_factors) -> Result<(Vec<E>, E), VerifierError>` is total
  (`specT`): from the transcript (`a1`) `TranscriptAtT` and owned with its proof, the 40-byte result (`a0`) in a window,
  aligned, owned, apart from both, and the `eq_factors` slice (`a5`, `a6` elements of 24 bytes) empty or in the
  statement's windows (`inWindow`) and aligned, it returns with the transcript `TranscriptAtT` and owned again, its
  proof's address kept, and, unless the result holds `Err` (the niche `-1`), the challenges a vector (`VecT`) of `a6`
  elements, writing at most the result, the sponge and the stream offset besides what it allocates, or ends the run with
  `a0 = 2`. Safety only: the partial contract's challenges and claim (`Spec/Transcript/Sumcheck.lean`) need its callees'
  functional contracts.

  The parts are in `SumcheckT.Parts` and `SumcheckT.Push`; the loop over the rounds is `Total.loop` with the rounds
  left as the measure (`loop`), and `kept` composes the prologue, `ent_ok`, the loop and the returns.

  ## Main definitions

  * `PreT`, `PostT`, `specT`

  ## Main results

  * `loop`, `kept`, `out_miss`, `total`
-/

import Rv64mc.Proof.Transcript.SumcheckT.Push

namespace Rv64mc.Proof.Transcript.SumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

/-- The total precondition: the transcript (`a1`) `TranscriptAtT` and owned with its proof, the 40-byte result
    (`a0`) in a window, 8-byte aligned, owned, apart from the transcript and its proof, and the `eq_factors` slice
    (`a5`, `a6` elements of 24 bytes) empty or in the statement's windows (`inWindow`: the heap, the static data or
    the stack; three callers pass a static `&[None; N]`) and 8-byte aligned. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAtT env m (regs .x11) ∧ OwnedT env m (regs .x2) (regs .x11) ∧
    InWin env (regs .x10) 40 ∧ (regs .x10).toNat % 8 = 0 ∧ env.Owned m (regs .x2) (regs .x10) 40 ∧
    Apart (regs .x10) 40 (regs .x11) Layouts.Transcript.byteSize ∧
    Apart (regs .x10) 40 (m.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize ∧
    (regs .x16 = 0#64 ∨ inWindow (regs .x15) (24 * (regs .x16).toNat) = true ∧ (regs .x15).toNat % 8 = 0)

/-- The total postcondition: the transcript `TranscriptAtT` and owned again, its proof's address kept, and, unless
    the result holds `Err`, the challenges at the result's start a vector of `a6` elements. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (regs .x11) ∧ OwnedT env m' (regs .x2) (regs .x11) ∧
    m'.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    (m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
      VecT env m' (regs .x10) 16 ∧ vecLen m' (regs .x10) = regs .x16)

/-- **The total contract of `sumcheck`**: `PreT` to `PostT`, writing at most the result, the sponge and the stream
    offset (`Out`), or ending the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

set_option rv_sym.heap true in
/-- **The loop over the rounds**, `k` left (`j = a6 - k` done): the round polynomial, the sample, the push, back to
    the head or to the final stores. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needS needP : Nat} (hnR : 160 + needR ≤ need) (hnS : 160 + needS ≤ need)
    (hnP : 160 + needP ≤ need) (hrp : SumcheckRoundPolyT.specT env p L.sumcheckRoundPoly.idx needR)
    (hsa : SampleT.specT env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, k ≤ (regs .x16).toNat ∧ LInv env ret top regs m ((regs .x16).toNat - k) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => k ≤ (regs .x16).toNat ∧ LInv env ret top regs m ((regs .x16).toNat - k) R M)
    fun k R M ⟨hk, hI⟩ ih => ?_
  have hj := hI.2.2.1
  have hn0 : regs .x16 ≠ 0#64 := fun h => by
    rw [h, show (0#64 : Word).toNat = 0 from rfl] at hj
    omega
  obtain ⟨hns, hw, ha⟩ := n_small hC hn0
  exact rp_ok env p i L hp hL hnR hrp hstop hstk h16 hW hw ha herr
    (smp_ok env p i L hp hL hnS hsa hstop hstk h16 hW hns
      (push_ok env p i L hp hL hnP hpe hstk h16 hW hC hns hfin fun R' M' h => ih (k - 1) R' M' (by omega)
        ⟨by omega, by rwa [show (regs .x16).toNat - (k - 1) = (regs .x16).toNat - k + 1 by omega]⟩)) R M hI

set_option rv_sym.heap true in
/-- **`sumcheck` returns `PostK`**: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hrp : SumcheckRoundPolyT.specT env p L.sumcheckRoundPoly.idx needR)
    (hsa : SampleT.specT env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP) :
    HoldsT env p i need (PreT env) (PostK env) Out (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12,
    hpre_13, hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩,
    hpre_23, hpre_24, hpre_25⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25
  have hn : 160 ≤ need := by omega
  have hfin := fin_ok env p i L hp hk hpre_3 hn hpre_26 hpre_27 hC
  have herr := err_ok env p i L hp hk hpre_3 hn hpre_26 hpre_27 hC
  have hlp := loop env p i L hp hL hnR hnS hnP hrp hsa hpe hstop hpre_3 hpre_26 hpre_27 hC hfin herr
  have hent := ent_ok env p i L hp hL hnA hal hstop hpre_3 hpre_26 hpre_27 hC hfin fun R M h =>
    hlp _ R M ⟨Nat.le_refl _, by rwa [Nat.sub_self]⟩
  rv_symT hp stop [34] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  refine hent _ _ ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  iterate 7 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · simp only [MachineState.getMem_setMem_eq]

/-- `Out` misses the proof's address and the stream's words, the result apart from the transcript and its proof. -/
theorem out_miss {env : Env} {regs : Reg → Word} {m : MachineState} (h : PreT env regs m) :
    ¬ Out regs m (regs .x11 + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ Out regs m (m.getMem (regs .x11 + 328#64) + BitVec.ofNat 64 k) := by
  obtain ⟨⟨_, hT, hA, _, hQ, _⟩, _, hW, _, _, hR, hP, -⟩ := h
  have ha := hT.lt
  have hq := hQ.lt
  have hw := hW.lt
  unfold Apart at hA hR hP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at *
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine ⟨?_, fun k hk => ?_⟩ <;>
    simp only [Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize, not_or] <;>
    refine ⟨?_, ?_, fun he => ?_⟩
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat (by omega), h336] at this; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · rw [toNat_add_ofNat (by omega)]; omega
  · have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat (by omega), h336] at this; omega

/-- **`sumcheck` is total**, from `kept` and `Out`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hrp : SumcheckRoundPolyT.specT env p L.sumcheckRoundPoly.idx needR)
    (hsa : SampleT.specT env p L.sample.idx needS) (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP) :
    specT env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnA hnR hnS hnP hal hrp hsa hpe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hV⟩, hc⟩ => by
      have hT := hP.1.frameS hK (he.2 ▸ hP.2.1) hf hn (by omega) (out_miss hP).1 (out_miss hP).2
      exact ⟨⟨ha, hf, hst', hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Transcript.SumcheckT

/-- info: 'Rv64mc.Proof.Transcript.SumcheckT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckT.total
