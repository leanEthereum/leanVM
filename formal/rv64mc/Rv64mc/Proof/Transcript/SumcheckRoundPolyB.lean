/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyB

  `Transcript::sumcheck_round_poly(count, claim, eq_factor)` never aborts when no ground challenge waits, the count is
  at least `2` and the heap at entry holds its budget (`specB`): `SumcheckRoundPolyT`'s total contract with no stopping
  set, under `PreB`, `SumcheckRoundPolyT.PreT`, the ground state `none` (`TranscriptOkB.Ground`: `next_scalar`,
  `next_scalars` and `grind_check` absorb), the stream `Placed` (`next_scalar`'s and `next_scalars`' `within`
  corollaries ask it), `2 ≤ count` and `Fits` of `srpBudget`, returning `SumcheckRoundPolyT.PostT`. The count's floor:
  the code computes `count - 2` (where `eq_factor` is `None`) and `count - 1` as words, so a smaller count asks
  `next_scalars` for about `2^64` elements, which no heap holds. No ground state is promised after it: a grind of
  nonzero bits leaves a ground challenge waiting, and `sumcheck`, its one caller, samples next (`SampleB` takes any
  ground state).

  The budget `srpBudget = ns c + 144 c + 583` (`c` the count): `next_scalars`' at a count at most `c`, the first
  coefficients' block (at most `39`) and `concat`'s at two lengths summing to at most `c`, the first block's (`1` or
  `2`) and `next_scalars`' result's (at most `c - 1` or `c - 2`, `NextScalarsB.specBL`). The parts are in
  `SumcheckRoundPolyB.Parts`; `SumcheckRoundPolyT`'s returns (`err74`, `err128`, `err132`, `ok136`) are reused.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `kept`, `total`, `preB_lower`, `preS_lower`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyB.Parts

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.NextScalarsT (Ctx PostK)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (PreT PostT err74 err128 err132 ok136)
open Rv64mc.Gen.Verifier.Transcript.Transcript.SumcheckRoundPoly (Link tmpl)

/-- The precondition with no abort: `SumcheckRoundPolyT.PreT`, no ground challenge waiting, the stream `Placed`, the
    count at least `2`, `Fits` of `srpBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x11) false ∧ StreamPlaced env m (regs .x11) ∧ 2 ≤ (regs .x12).toNat ∧
    Fits env srpBudget regs m

/-- **`Transcript::sumcheck_round_poly` with no abort**: `PreB` to `SumcheckRoundPolyT.PostT`, writing at most the
    slot, the sponge and the stream offset besides what it allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (NextScalar.Out Layouts.ResultVecE.byteSize)

set_option rv_sym.heap true in
/-- **`sumcheck_round_poly` returns `PostK`** with no abort: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NsW env p L.nextScalars.idx needN) (hn1 : N1W env p L.nextScalar.idx needS)
    (hal : AllocW env p L.alloc.idx needA) (hes : SumW env p L.sumCopiedIterE.idx needE)
    (hmul : MulW env p L.mul.idx needM) (hcat : CatW env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB) (hgc : GcB env p L.grindCheck.idx needG) :
    HoldsT env p i need (PreB env) (PostK env) (NextScalar.Out Layouts.ResultVecE.byteSize) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12,
    hpre_13, hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_23, hpre_24⟩,
    hpre_21, hpre_22⟩
  have hP : NextSafeT.PreT env regs m := ⟨hC.tT, hpre_2 ▸ hC.tO, hC.wS, hC.aS, hC.apST, hC.apSP⟩
  have hSP := NextScalarsB.sp_frame hP hC.tO hpre_28 hpre_5 (by omega)
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hP
  have hn : 176 ≤ need := by omega
  have hJ := join_bB env p i L hp hL hnB hgb hpre_3 hpre_31 hpre_32
    (join_cB env p i L hp hL hnG hgc hpre_3 hpre_31 hpre_32 (err128 env p i L hp hk hpre_3 hn hpre_31 hpre_32 hC)
      (ok136 env p i L hp hk hpre_3 hn hpre_31 hpre_32 hC))
  have hE := err132 env p i L hp hk hpre_3 hn hpre_31 hpre_32 hC
  have hA := a_nsB env p i L hp hL hnN hns hpre_3 hpre_31 hpre_32 hpre_30 hpre_29 hSP hE
    (a_asB env p i L hp hL hnA hnE hal hes hpre_3 hpre_31 hpre_32 hpre_30
      (a_mulB env p i L hp hL hnM hmul hpre_3 hpre_31 hpre_32 hC
        (a_catB env p i L hp hL hnC hcat hpre_3 hpre_31 hpre_32 hpre_30 hJ)))
  have hB := b_n1B env p i L hp hL hnS hn1 hpre_3 hpre_31 hpre_32 hSP
    (err74 env p i L hp hk hpre_3 hn hpre_31 hpre_32 hC)
    (b_nsB env p i L hp hL hnN hns hpre_3 hpre_31 hpre_32 hpre_30 hpre_29 hSP hE
      (b_asB env p i L hp hL hnA hnE hal hes hpre_3 hpre_31 hpre_32 hC hpre_30
        (b_catB env p i L hp hL hnC hcat hpre_3 hpre_31 hpre_32 hpre_30 hJ)))
  have hrest := pro_okB env p i L hp hpre_3 hn hpre_31 hpre_25 hpre_26 hA hB
  have hown := TranscriptOkB.owned_lt hC.tO.1 (by decide)
  rv_symT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 176 ≤ top.toNat)]
  refine hrest _ _ ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?tg, ?nx⟩
  case tg =>
    simp (disch := first | decide | assumption | omega) only [TranscriptOkB.getMem_setMem_frame (k := 176)]
    exact hpre_27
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

/-- **`Transcript::sumcheck_round_poly` never aborts with no ground challenge waiting, a count of at least `2` and the
    heap holding its budget**, from `kept` and `NextScalar.Out`'s frame (`TranscriptAtT.frameS`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needS needA needE needM needC needB needG : Nat} (hnN : 176 + needN ≤ need)
    (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need) (hnE : 176 + needE ≤ need) (hnM : 176 + needM ≤ need)
    (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need) (hnG : 176 + needG ≤ need)
    (hns : NsW env p L.nextScalars.idx needN) (hn1 : N1W env p L.nextScalar.idx needS)
    (hal : AllocW env p L.alloc.idx needA) (hes : SumW env p L.sumCopiedIterE.idx needE)
    (hmul : MulW env p L.mul.idx needM) (hcat : CatW env p L.concat.idx needC)
    (hgb : GrindingBitsT.specT env p L.grindingBits.idx needB) (hgc : GcB env p L.grindCheck.idx needG) :
    specB env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hnN hnS hnA hnE hnM hnC hnB hnG hns hn1 hal hes hmul hcat hgb hgc)
    (fun _ _ _ _ h => h)
    (fun _ top regs m _ _ ⟨⟨he, hs, _, hn, hP, _⟩, _⟩ ⟨⟨ha, hf, hst', hK, hV⟩, hc⟩ => by
      have hT := hP.1.1.1.1.frameS hK (he.2 ▸ hP.1.1.1.2.1) hf hn (by omega) (NextScalarT.out_miss hP.1.1.1).1
        (NextScalarT.out_miss hP.1.1.1).2
      exact ⟨⟨ha, hf, hst', hT.1, he.2 ▸ hT.2.1, hT.2.2, hV⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + srpBudget`: the transcript and its proof owned, the stream `Placed`, the slot
    owned; `inWindow` reads no heap end. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + srpBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨⟨hT, hO, hw, ha, hA1, hA2⟩, hos⟩, hiw, hal⟩, hg, hsp, hc, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨⟨⟨TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hA1, hA2⟩, hos⟩, hiw,
    hal⟩, hg, hsp, hc, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- `E::sum`'s `PreS` at a heap end no lower than `NEXT`: the slice is live, so `Placed`. -/
theorem preS_lower {len : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : Field.ESumCopiedSafeT.PreS env len regs m) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : Field.ESumCopiedSafeT.PreS (env.lowerHeap hE) len regs m := by
  obtain ⟨h1, h0 | ⟨hl, hw, ha⟩⟩ := h
  · exact ⟨h1, .inl h0⟩
  · exact ⟨h1, .inr ⟨hl, Runtime.WinB.InWin.lower hw (.inl hl) hn hle, ha⟩⟩

end Rv64mc.Proof.Transcript.SumcheckRoundPolyB

/-- info: 'Rv64mc.Proof.Transcript.SumcheckRoundPolyB.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.SumcheckRoundPolyB.total
