/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.LayW

  `verify_keccak` with values from its first layer's result to the inputs' `sumcheck` (template labels 264 to 441,
  program counters 528 to 882): the parts of `LayLoop`, `LayOpen` and `LayOuts` composed as `VerifyKeccakT.total`
  composes `Layers` and `Outputs`. From `J264W` (the first layer's result, what is left `afterFirst`), every `Err`
  goes to the epilogue (label 65) with the run failing, and the outputs' `concat` returns at label 441 with `I441W`
  (what is left `inputsOf` the last claim and the outputs `some (instance ++ slot, word)`).

  The code passes `instance`'s length (`a5`) where the model reads `log_steps` (`a2`) as the layers' and the
  opening's shape: the entry checks they are equal (template label 16), so `layW` takes that check's outcome
  (`hls`), which `J264W` does not carry.

  ## Main results

  * `layW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.LayOuts

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **`verify_keccak` from the first layer's result to the inputs' `sumcheck`, with values**: the layers' loop,
    the segments' dispatch, the committed outputs' `open`, `next_scalar`, check and point, every `Err` where the run
    fails. -/
theorem layW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV needO needS needM needC : Nat} (hnV : 2544 + needV ≤ need) (hnO : 2544 + needO ≤ need)
    (hnS : 2544 + needS ≤ need) (hnM : 2544 + needM ≤ need) (hnC : 2544 + needC ≤ need)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV) (hop : OpenW.FnT env p L.«open».idx needO)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I441W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J264W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  have hd : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  have h428 := o428W env p i L hp hL hnC hcc hstop hstk hal hW hC hT hP h2 hk
  have h415 := o415W env p i L hp hL hnM hmul hstk hal hW hC hT hfin h428
  have h386 := o386W env p i L hp hL hnS hns hnsP hstop hstk hal hW hC hT hfin h415
  have h371 := o371W env p i L hp hL hnO hop hstop hstk hal hW hC hT hls hd hfin h386
  have hloop := ly_loopW env p i L hp hL hnV hvl hstop hstk hal hW hC hT hls hd hfin (p326W env p i L hp hd h371)
  exact p264W env p i L hp hlim hal hW hC hT hfin (fun R M h => hloop _ R M ⟨1#64, rfl, h⟩)
    (p370W env p i L hp h371)

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.layW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.layW
