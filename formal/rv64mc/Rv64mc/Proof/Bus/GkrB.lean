/-
  Rv64mc.Proof.Bus.GkrB

  **`verify_gkr_grand_products` (index 152) never aborts** (`totalB`) under `PreB`: `GkrT.PreT`, no ground challenge
  waiting, the proof's stream `Placed` and the heap holding `gk depth` (quadratic in the depth, below `2^30` for
  every depth below `64`: `gk_lt`). It returns `GkrT.PostT` and, unless `Err`, no ground challenge waiting and the
  point of `depth` elements (`PostX`). The proof is `GkrT.total`'s: the entry (`ent_okBP`), the layer loop
  (`lp_loopB`: `hd_okB`, `ch_okB`, `prod_okB`, `val_okB`, `tl_okB`, the measure `layer`) and the epilogue
  (`fin_okB`), each part from its callees' second contracts. `preB_lower` re-establishes `PreB` at the heap end
  `NEXT + gk depth`, for `HoldsT.within`.

  ## Main results

  * `lp_loopB`, `totalB`, `preB_lower`
-/

import Rv64mc.Proof.Bus.GkrB.Tail
import Rv64mc.Proof.Bus.GkrB.Entry
import Rv64mc.Proof.Bus.GkrB.Head
import Rv64mc.Proof.Bus.GkrB.Children
import Rv64mc.Proof.Bus.GkrB.ProductsLoop
import Rv64mc.Proof.Bus.GkrB.ValuesLoop

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx next_slot)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- **The layer loop with no abort** (instruction 81), `layer` left; the measure is `layer`. -/
theorem lp_loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needS needP needF needC needN needA needR needM needB needS' needE needK : Nat}
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need)
    (hnC : 416 + needC ≤ need) (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need)
    (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnB : 416 + needB ≤ need) (hnS' : 416 + needS' ≤ need)
    (hnE : 416 + needE ≤ need) (hnK : 416 + needK ≤ need)
    (hgc : GcW env p L.grindCheck.idx needG) (hsa : SaW env p L.sample.idx needS)
    (hpe : PeW env p L.polyEval.idx needP) (hfi : FoW env p L.fromIter.idx needF)
    (hsc : ScW env p L.sumcheck.idx needC)
    (hss : SsW env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : AlW env p L.alloc.idx needA) (hrs : RsW env p L.reserve.idx needR) (hem : MuW env p L.mul.idx needM)
    (hgb : GbW env p L.grindingBits.idx needB) (hsm : SmW env p L.samples.idx needS')
    (hse : SeW env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hcc : CcW env p L.concat.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ layer, layer.toNat = n ∧ HInvB env ret top regs m layer R M ∧
      Runtime.WinB.Placed env M (R .x25) (16 * (R .x20).toNat)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun n R M ⟨layer, hln, hI, hpl⟩ ih => ?_
  have hT := fun N0 => tl_okB env p i L hp hL hnK hcc hstk h16 hW hC hfin layer N0 fun R M h h' =>
    ih _ R M (hln ▸ GkrT.step_lt hI.1.2.2.2.2.2.2.1) ⟨_, rfl, h, h'⟩
  have hG := fun N0 k => val_okB env p i L hp hL hnB hnG hnS' hnE hnA hgb hgc hsm hse hal hstk h16 hW hC hCB hfin
    layer N0 k (hT N0)
  have hD := fun N0 k => prod_okB env p i L hp hL hnA hnR hnM hnP hal hrs hem hpe hstk h16 hW hC hCB hfin layer N0
    k (hG N0 k)
  exact hd_okB env p i L hp hL hnG hnS hnP hnF hnC hgc hsa hpe hfi hsc hstk h16 hW hC hCB hfin layer
    (fun N0 => ch_okB env p i L hp hL hnN hnA hss hal hstk h16 hW hC hCB layer N0 (hD N0)) R M hI hpl

/-- **`verify_gkr_grand_products` never aborts**: `specB`, from its callees' second contracts. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needG needS needP needF needC needN needA needR needM needB needS' needE needK needT : Nat}
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need)
    (hnC : 416 + needC ≤ need) (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need)
    (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnB : 416 + needB ≤ need) (hnS' : 416 + needS' ≤ need)
    (hnE : 416 + needE ≤ need) (hnK : 416 + needK ≤ need) (hnT : 416 + needT ≤ need)
    (hgc : GcW env p L.grindCheck.idx needG) (hsa : SaW env p L.sample.idx needS)
    (hpe : PeW env p L.polyEval.idx needP) (hfi : FoW env p L.fromIter.idx needF)
    (hsc : ScW env p L.sumcheck.idx needC)
    (hss : SsW env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : AlW env p L.alloc.idx needA) (hrs : RsW env p L.reserve.idx needR) (hem : MuW env p L.mul.idx needM)
    (hgb : GbW env p L.grindingBits.idx needB) (hsm : SmW env p L.samples.idx needS')
    (hse : SeW env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hcc : CcW env p L.concat.idx needK) (hns : NsW env p L.nextScalar.idx needT) :
    specB env p i need := by
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24
  have hCB : CtxB env regs m := ⟨hpre_26, hpre_27⟩
  have hfin := fin_okB env p i L hp hk hpre_3 (by omega) hpre_28 hpre_29 hpre_2
  refine ent_okBP env p i L hp hL hnT hnA hnB hns hal hgb hpre_3 hpre_28 hpre_29 hC hCB hfin
    (fun R M h h' => lp_loopB env p i L hp hL hnG hnS hnP hnF hnC hnN hnA hnR hnM hnB hnS' hnE hnK hgc hsa hpe hfi
      hsc hss hal hrs hem hgb hsm hse hcc hpre_3 hpre_28 hpre_29 hC hCB hfin _ R M ⟨_, rfl, h, h'⟩) _ _
    ⟨⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · have hw := hC.tO.1.1
    have hlay := env.layout
    simp only [Layouts.Transcript.byteSize] at hw
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hpre_25
  · simp (disch := decide) only [next_slot (by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
    exact Nat.le_refl _

/-- **`PreB` at the heap end `NEXT + gk depth`**: the transcript, its proof and the result owned, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + gkBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hwS, haS, hoS, hap1, hap2⟩, hg, hsp, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨Transcript.TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hwS (Multilinear.OwnSliceB.placed_of_owned hoS hlim) hn hge, haS, hoS, hap1, hap2⟩,
    hg, hsp, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

end Rv64mc.Proof.Bus.GkrB

/-- info: 'Rv64mc.Proof.Bus.GkrB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrB.totalB
