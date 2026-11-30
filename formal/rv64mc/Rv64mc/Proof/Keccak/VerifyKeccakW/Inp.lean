/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

  `verify_keccak` from the inputs' `sumcheck` (label 441) to the epilogue (label 65) with values (`inpW`):
  `VerifyKeccakT.p441` and `VerifyKeccakT.p512` composed again, each part with the mirror's run (`InpSc` to `InpTE`),
  every `Err` where the run fails and the `Ok` with the openings the run returns, at the epilogue `FInvW`. The code
  reads the shape's `log_steps` from `a5` (`instance`'s length) where the mirror reads `a2`: they are equal past the
  entry's check (`hls`).

  ## Main results

  * `inpW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpTE

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW.Inp
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **`verify_keccak` from the inputs' `sumcheck` to the epilogue with values** (label 441 to 65): the inputs'
    `sumcheck`, their `open`, the row's copy, the slices, the checked product and the openings into the result; every
    exit at the epilogue with `FInvW` (the contract's `Post`). -/
theorem inpW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needO needY needS needL needD needM needCc needF : Nat}
    (hnC : 2544 + needC ≤ need) (hnO : 2544 + needO ≤ need) (hnY : 2544 + needY ≤ need)
    (hnS : 2544 + needS ≤ need) (hnL : 2544 + needL ≤ need) (hnD : 2544 + needD ≤ need)
    (hnM : 2544 + needM ≤ need) (hnCc : 2544 + needCc ≤ need) (hnF : 2544 + needF ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC) (hop : OpenW.FnT env p L.«open».idx needO)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needS)
    (hml : Multilinear.MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needL)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needCc) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    (hzS : InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have h558 := p558W env p i L hp hlim h16 hW hC hP h2 hfin
  have h543 := pCW env p i L hp hL hnCc hnF hcc hsf hstop hstk h16 hW hC hP h2 hls h558
  have h573 := pDW env p i L hp hL hnD hnM hdt hmul hstop hstk h16 hW hC hP h2
    (e532W env p i L hp hlim hW hC hfin) h543
  have h512 := pAW env p i L hp hL hnL hml hstop hstk h16 hW hC hP h2 (e529W env p i L hp hlim h16 hW hC hfin)
    h543 h573
  have h488 := i488W env p i L hp hL hnY hnS hmc hns hnsP hstop hstk h16 hW hC hP h2 hfin h512
  have h480 := i480W env p i L hp hL hnO hop hstop hstk h16 hW hC hP h2 hls h488
  exact i441W env p i L hp hL hnC hsc heq hzS hstop hstk h16 hW hC hP h2 hfin h480

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.inpW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.inpW
