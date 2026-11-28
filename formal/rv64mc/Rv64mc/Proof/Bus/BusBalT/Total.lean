/-
  Rv64mc.Proof.Bus.BusBalT.Total

  **`verify_bus_balance` (index 48) is total** (`total`, of `specTB`), given the statements of its two parts not
  yet proved: the framework and forms (`FwT`: from `BInv` at instruction 364 to `LInv 0` at the side loop's head,
  477) and the side loop (`SideStmt.SideLoopT`: from `LInv 0` to `OInv` at 843). The prologue's thirteen saved
  registers, then the parts in order: bus layouts (`bl_ok`), grind and GKR (`gk_ok`), scalars (`sc_ok`), the claims
  (`cl1_ok`, `cl2_ok`), the bytecode's share (`bs1_ok`, `bs2a_ok`, `bs2b_ok`), `FwT`, `SideLoopT`, the result's
  stores (`ok_ok`) and the epilogue (`fin_ok`); the error paths by `err_ok`.

  `specTB` is `specT` with the precondition `PreTB`: `PreT` and `BcApart` (the bytecode apart from the result and
  the transcript, which `Bytecode::evaluate`'s call needs, `Bs2b.lean`). `walk`'s one call satisfies it: the
  bytecode is `walk`'s argument, apart from `walk`'s frame, where the result and the transcript lie.

  ## Main definitions

  * `PreTB`, `specTB`, `FwT`

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Bus.BusBalT.Bs2b
import Rv64mc.Proof.Bus.BusBalT.Ok
import Rv64mc.Proof.Bus.BusBalT.SideStmt

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The precondition of the second contract**: `PreT`, and the bytecode apart from the result and the
    transcript (`BcApart`). -/
def PreTB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Ctx env (regs .x2) regs m ∧ BcApart regs m

/-- **The second total contract of `verify_bus_balance`**: `PreTB` to `PostT`, writing at most `Out`, or ending
    the run with `a0 = 2`. -/
def specTB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreTB env) (PostT env) Out (Stop := AbortStop)

/-- **The framework and forms part of `verify_bus_balance`**, function `i` of `p`, with `need` bytes of stack: from
    `BInv` at instruction 364 (pc 728), `LInv 0` at the side loop's head (pc 954) or the guest's abort. -/
def FwT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    (∀ R M, LInv env ret top regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, BInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩

/-- **`verify_bus_balance` is total**: `specTB`, from its callees' total contracts, the static `eq_factors`' window
    (`hst`), and the two parts' statements `FwT` and `SideLoopT`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needB needGB needGC needSa needSm needK needN needNs needF needT needFr needC needG needI needS needCc
      needEk needD needM needE : Nat}
    (hn : 1152 ≤ need) (hnB : 1152 + needB ≤ need) (hnGB : 1152 + needGB ≤ need) (hnGC : 1152 + needGC ≤ need)
    (hnSa : 1152 + needSa ≤ need) (hnSm : 1152 + needSm ≤ need) (hnK : 1152 + needK ≤ need)
    (hnN : 1152 + needN ≤ need) (hnNs : 1152 + needNs ≤ need) (hnF : 1152 + needF ≤ need)
    (hnT : 1152 + needT ≤ need) (hnFr : 1152 + needFr ≤ need) (hnC : 1152 + needC ≤ need)
    (hnG : 1152 + needG ≤ need) (hnI : 1152 + needI ≤ need) (hnS : 1152 + needS ≤ need)
    (hnCc : 1152 + needCc ≤ need) (hnEk : 1152 + needEk ≤ need) (hnD : 1152 + needD ≤ need)
    (hnM : 1152 + needM ≤ need) (hnE : 1152 + needE ≤ need)
    (hbl : BusLayoutT.SpecT env p L.busLayout.idx needB)
    (hgb : BusGrindingBitsT.specT env p L.busGrindingBits.idx needGB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needGC)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needSa)
    (hsm : Transcript.SampleT.specT env p L.sample.idx needSm)
    (hgk : GkrT.specT env p L.verifyGkrGrandProducts.idx needK)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needNs)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    (htm : TryMapT.SpecT env p L.tryMapNeverShortCircuitCH2be087e3.idx needT)
    (hfr : ClaimsFromT.FromSpecT env p L.«from».idx needFr)
    (hcc : ColumnClaimT.ClaimSpecT env p L.closure0.idx needC)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx needG)
    (hix : Multilinear.IndexMleOwnT.specT env p L.indexMle.idx needI)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needS)
    (hst : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx needCc)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needEk)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hev : Bytecode.EvaluateT.specT env p L.bytecode_Evaluate.idx needE)
    (hfw : FwT env p i need) (hside : SideLoopT env p i need) :
    specTB env p i need := by
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 1152 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hbc : BcApart regs m := ⟨hpre_7, hpre_8⟩
  have hfin := fin_ok env p i L hp hk hpre_3 hn hpre_9 hpre_10 hpre_2
  have herr := err_ok env p i L hp hpre_3 hn hpre_10 hC hfin
  refine bl_ok env p i L hp hL hnB hbl hstop hpre_3 hpre_9 hpre_10 hC hfin
    (gk_ok env p i L hp hL hnGB hnGC hnSa hnSm hnK hgb hgc hsa hsm hgk hstop hpre_3 hpre_9 hpre_10 hC hfin
    (sc_ok env p i L hp hL hnN hnNs hnF hns hnss hsf hstop hpre_3 hpre_9 hpre_10 hC hfin
    (cl1_ok env p i L hp hL hnT hnFr htm hfr hstop hpre_3 hpre_9 hpre_10 hC
    (cl2_ok env p i L hp hL hnC hnG hnI hcc hgo hix hstop hpre_3 hpre_9 hpre_10 hC
    (bs1_ok env p i L hp hL hnN hnS hns hsc hst hstop hpre_3 hpre_9 hpre_10 hC
      (fun pc R M h => herr pc (by omega) R M)
    (bs2a_ok env p i L hp hL hnN hnCc hns hcat hstop hpre_3 hpre_9 hpre_10 hC (herr 298 (by omega))
    (bs2b_ok env p i L hp hL hnEk hnD hnM hnE hek hdt hem hev hstop hpre_3 hpre_9 hpre_10 hC hbc
      (fun pc R M h => herr pc (by omega) R M)
    (hfw hstop hpre_3 hpre_9 hpre_10 hC
    (hside hstop hpre_3 hpre_9 hpre_10 hC
      (ok_ok env p i L hp hpre_3 hn hpre_9 hpre_10 hC hfin)))))))))) _ _
    ⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.total
