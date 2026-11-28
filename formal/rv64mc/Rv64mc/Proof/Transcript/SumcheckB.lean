/-
  Rv64mc.Proof.Transcript.SumcheckB

  `verifier::transcript::sumcheck(transcript, claim, count, eq_factors)` never aborts when no ground challenge waits,
  the count is at least `2` and the heap at entry holds its budget (`specB`): `SumcheckT`'s total contract with no
  stopping set, under `PreB`, `SumcheckT.PreT`, the ground state `none` (`TranscriptOkB.Ground`), the stream `Placed`,
  `2 ≤ count` (each round's `sumcheck_round_poly` asks it) and `Fits` of `scBudget`, returning `SumcheckT.PostT`.

  The budget `scBudget = 16 n + 7 + n S` (`n` the rounds, `S = srpS count` one round polynomial's,
  `SumcheckRoundPolyB.srpBudget`): the challenges' block (`alloc(16 n)`), then per round the round polynomial; the
  sample and `poly_eval` keep `NEXT` and the pushes never grow the block. Each round's sample leaves no ground
  challenge waiting (`SampleB`), which the next round's polynomial asks. The parts are in `SumcheckB.Parts`;
  `SumcheckT`'s returns (`err_ok`, `fin_ok`) are reused.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `loopB`, `kept`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Transcript.SumcheckB.Parts

namespace Rv64mc.Proof.Transcript.SumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyB (AllocW)
open Rv64mc.Proof.Transcript.SumcheckT (PreT PostT PostK Out Ctx FInv BaseM n_small fin_ok err_ok out_miss)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

/-- The precondition with no abort: `SumcheckT.PreT`, no ground challenge waiting, the stream `Placed`, the count
    (`a4`) at least `2`, `Fits` of `scBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x11) false ∧ StreamPlaced env m (regs .x11) ∧ 2 ≤ (regs .x14).toNat ∧
    Fits env scBudget regs m

/-- **`sumcheck` with no abort**: `PreB` to `SumcheckT.PostT`, writing at most the result, the sponge and the stream
    offset besides what it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) Out

set_option rv_sym.heap true in
/-- **The loop over the rounds**, `k` left: the round polynomial, the sample, the push, back to the head or to the
    final stores. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needS needP : Nat} (hnR : 160 + needR ≤ need) (hnS : 160 + needS ≤ need)
    (hnP : 160 + needP ≤ need) (hrp : SrpW env p L.sumcheckRoundPoly.idx needR)
    (hsa : SmpW env p L.sample.idx needS) (hpe : PolyW env p L.polyEval.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : Fits env scBudget regs m) (hc2 : 2 ≤ (regs .x14).toNat)
    (hSP : ∀ M, env.Frame top (Out regs m) m M → StreamPlaced env M (regs .x11))
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, k ≤ (regs .x16).toNat ∧ LInvB env ret top regs m ((regs .x16).toNat - k) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => k ≤ (regs .x16).toNat ∧ LInvB env ret top regs m ((regs .x16).toNat - k) R M)
    fun k R M ⟨hk, hI⟩ ih => ?_
  have hj := hI.1.2.2.1
  have hn0 : regs .x16 ≠ 0#64 := fun h => by
    rw [h, show (0#64 : Word).toNat = 0 from rfl] at hj
    omega
  obtain ⟨hns, hw, ha⟩ := n_small hC hn0
  exact rp_okB env p i L hp hL hnR hrp hstk h16 hW hw ha hfit hc2 hSP herr
    (smp_okB env p i L hp hL hnS hsa hstk h16 hW hns
      (push_okB env p i L hp hL hnP hpe hstk h16 hW hC hns hfin fun R' M' h => ih (k - 1) R' M' (by omega)
        ⟨by omega, by rwa [show (regs .x16).toNat - (k - 1) = (regs .x16).toNat - k + 1 by omega]⟩)) R M hI

set_option rv_sym.heap true in
/-- **`sumcheck` returns `PostK`** with no abort: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrp : SrpW env p L.sumcheckRoundPoly.idx needR) (hsa : SmpW env p L.sample.idx needS)
    (hpe : PolyW env p L.polyEval.idx needP) :
    HoldsT env p i need (PreB env) (PostK env) Out := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12,
    hpre_13, hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩,
    hpre_23, hpre_24, hpre_25⟩
  have hP : PreT env regs m := ⟨hC.tT, hpre_2 ▸ hC.tO, hC.wS, hC.aS, hpre_2 ▸ hC.oS, hC.apST, hC.apSP, hC.eq⟩
  have hSP : ∀ M, env.Frame top (Out regs m) m M → StreamPlaced env M (regs .x11) := fun _ hf =>
    TranscriptOkB.StreamPlaced.frame hpre_27 hC.tO hf hpre_5 (by omega) (out_miss hP).1 (out_miss hP).2
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hP
  have hn : 160 ≤ need := by omega
  have hfin := fin_ok env p i L hp hk hpre_3 hn hpre_30 hpre_31 hC
  have herr := err_ok env p i L hp hk hpre_3 hn hpre_30 hpre_31 hC
  have hlp := loopB env p i L hp hL hnR hnS hnP hrp hsa hpe hpre_3 hpre_30 hpre_31 hC hpre_29 hpre_28 hSP hfin herr
  have hent := ent_okB env p i L hp hL hnA hal hpre_3 hpre_30 hpre_31 hC hpre_29 hfin fun R M h =>
    hlp _ R M ⟨Nat.le_refl _, by rwa [Nat.sub_self]⟩
  have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
  rv_symT hp stop [34] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  refine hent _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?tg, ?nx⟩
  case tg =>
    simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 160)]
    exact hpre_26
  case nx =>
    have hlay := env.layout
    simp (disch := rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) only [Env.next_setMem_stack]
    omega
  iterate 8 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · simp only [MachineState.getMem_setMem_eq]

/-- **`sumcheck` never aborts with no ground challenge waiting, a count of at least `2` and the heap holding its
    budget**, from `kept` and `Out`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needS needP : Nat} (hnA : 160 + needA ≤ need) (hnR : 160 + needR ≤ need)
    (hnS : 160 + needS ≤ need) (hnP : 160 + needP ≤ need) (hal : AllocW env p L.alloc.idx needA)
    (hrp : SrpW env p L.sumcheckRoundPoly.idx needR) (hsa : SmpW env p L.sample.idx needS)
    (hpe : PolyW env p L.polyEval.idx needP) : specB env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnA hnR hnS hnP hal hrp hsa hpe) (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hV⟩, hc⟩ => by
      have hT := hP.1.1.frameS hK (he.2 ▸ hP.1.2.1) hf hn (by omega) (out_miss hP.1).1 (out_miss hP.1).2
      exact ⟨⟨ha, hf, hst', hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + scBudget`: the transcript and its proof owned, the stream `Placed`, the
    result owned; `inWindow` reads no heap end. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + scBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hw, ha, hos, hA1, hA2, heq⟩, hg, hsp, hc, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hos, hA1, hA2, heq⟩,
    hg, hsp, hc, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Transcript.SumcheckB

/-- info: 'Rv64mc.Proof.Transcript.SumcheckB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckB.total
