/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.Mid

  `verify_keccak`'s functional proof from label 114 (after the lanes' `eq_kernel`) to label 264 (after the first
  `verify_layer`), `midW`: the parts `paW` (`alloc`, the header, `reserve`), `wlW` (the weights' loop), `pkW` (the
  segment's kernel, the dispatch), `pdW` (`last`), `nsW` (`committed`, its `Err` to the epilogue), `lyW` (`mu`, the
  first claim, the first layer), composed as `VerifyKeccakT.p114`, `p214` and `p231` are. It takes `instance`'s
  length (`a5`) equal to `log_steps` (`a2`, `hls`), which the code checks at labels 16 to 19: the first layer is
  passed `a5` as its shape's `log_steps`.

  ## Main results

  * `midW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.MidLoop
import Rv64mc.Proof.Keccak.VerifyKeccakW.MidPk
import Rv64mc.Proof.Keccak.VerifyKeccakW.MidPd
import Rv64mc.Proof.Keccak.VerifyKeccakW.MidNs
import Rv64mc.Proof.Keccak.VerifyKeccakW.MidLy

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW.Mid
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **From the lanes' kernel to the first layer with values** (labels 114 to 264): to `J264W` (`hk`), or to the
    epilogue with `FInvW` where `committed`'s `next_scalar` fails (`hfin`), or to an abort. -/
theorem midW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needB needP needK needD needM needF needS needV : Nat}
    (hnA : 2544 + needA ≤ need) (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need)
    (hnB : 2544 + needB ≤ need) (hnP : 2544 + needP ≤ need) (hnK : 2544 + needK ≤ need)
    (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need) (hnF : 2544 + needF ≤ need)
    (hnS : 2544 + needS ≤ need) (hnV : 2544 + needV ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, J264W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I114W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h
  have hT : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  have hd12 : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  exact paW env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC (fun q R M h =>
    wlW env p i L hp hL hnB hnP hbm hpb hstop hstk h16 hW hC hT q
      (pkW env p i L hp hL hnK hnP hek hpb hstop hstk h16 hW hC hT hd12
        (pdW env p i L hp hL hnD hnM hnP hnF hdt hem hpb hsf hstop hstk h16 hW hC hP h2 hT
          (nsW env p i L hp hL hnS hns hnsP hstop hstk h16 hW hC hT hd12 hfin
            (lyW env p i L hp hL hnK hnV hek hvl hstop hstk h16 hW hC hP h2 hT hls hd12 hk))))
      1600 R M ⟨0, rfl, h⟩) R M h

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.midW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.midW
