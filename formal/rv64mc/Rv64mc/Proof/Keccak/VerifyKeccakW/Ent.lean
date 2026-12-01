/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

  `verify_keccak`'s functional proof from the prologue's stores (label 14) to the lanes' `eq_kernel` (label 114),
  `VerifyKeccakT/Entry.lean`'s `ent_ok`, `p81` and `p103` with values (`entW`): the shape's check and the grind
  (`Ent.entAW`, an `Err` to the epilogue where the model's `require` or `grind_check` fails), the segment's
  challenges and the point (`Ent.p81W`), the lanes' challenges and their kernel (`Ent.p103W`), to `I114W`.

  ## Main results

  * `entW`, `entW2`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.EntC

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **From the prologue's stores to the lanes' kernel, with values** (labels 14 to 114): from `EInv` and the
    transcript `t` at `a1`, to `I114W` with the entry's check `instance.len == log_steps` (`hk`), or an `Err` to the
    epilogue with `FInvW` (`hfin`) where the model's run fails. -/
theorem entW2 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needC needK : Nat} (hnB : 2544 + needB ≤ need)
    (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need) (hnC : 2544 + needC ≤ need)
    (hnK : 2544 + needK ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I114W env ret top regs m t inst output R M ∧ regs .x15 = regs .x12 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ :=
  Ent.entAW env p i L hp hL hnB hnG hgb hgc hstop hstk hal hW hC hP h2 hfin fun R M ⟨h, he⟩ =>
    Ent.p81W env p i L hp hL hnS hnC hsa hsP hcc hstop hstk hal hW hC hP h2
      (Ent.p103W env p i L hp hL hnS hnK hsa hsP hek hstop hstk hal hW hC hP h2 fun R M h' => hk R M ⟨h', he⟩) R M h

/-- **From the prologue's stores to the lanes' kernel, with values** (labels 14 to 114): from `EInv` and the
    transcript `t` at `a1`, to `I114W` (`hk`), or an `Err` to the epilogue with `FInvW` (`hfin`) where the model's run
    fails. -/
theorem entW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needC needK : Nat} (hnB : 2544 + needB ≤ need)
    (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need) (hnC : 2544 + needC ≤ need)
    (hnK : 2544 + needK ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hfin : ∀ R M, FInvW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hk : ∀ R M, I114W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ :=
  entW2 env p i L hp hL hnB hnG hnS hnC hnK hgb hgc hsa hsP hcc hek hstop hstk hal hW hC hP h2 hfin
    fun R M h => hk R M h.1

end Rv64mc.Proof.Keccak.VerifyKeccakW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.entW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.entW

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.entW2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.entW2
