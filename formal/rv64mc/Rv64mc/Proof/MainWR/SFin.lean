/-
  Rv64mc.Proof.MainWR.SFin

  `main`'s combined part `SFinWR` (labels 237 to 254), `MainB.sFinB`'s run with `MainW.sFinW`'s verdict: the leftover
  check passes (`MainB.done_len`), so `decodeInput words = some v`; the `Proof` stored; `verify_execution` (214)
  through `walk`'s contract with no abort (`WalkB.specB`) joined with the combined functional one (`specAlCWB`) by
  `HoldsT.of_holds`, sealed (`veSealedWR`); then `a0` the verdict, `0` exactly where `MainAcc words`.

  At the call, `specAlCWB`'s precondition: `PreAl` of the decoded proof, `Bytecode::new`'s result `bm` and the
  decoded public input from the `MainW` half (`MainW.preAl_of`); `PreT` from `MainT.ctx_of`; `CtxB` from the `MainB`
  half (`MainB.ctxB_of`: the stream `Placed`, `BcW.walk` for `BytecodeAt` and `PosW`, `NEXT + wB ≤ heapEnd` from the
  decoder's budget at `St.done` and `tb_wB`); `CtxF` (`bm.len < 2^64`) from `Bytecode::new`'s Model
  (`newRust_len_lt`).

  ## Main definitions

  * `VePreWR`

  ## Main results

  * `newRust_len_lt`, `veSealedWR`, `sFinWR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.SFin
import Rv64mc.Proof.MainB.SFin

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.WalkT (Inv Goes Ctx)
open Rv64mc.Proof.MainT (sp I237 st6P ctx_of x254_of veOut VePre)
open Rv64mc.Proof.MainW (X254W preAl_of ult_ok mainAcc_iff resultOkAt_iff)
open Rv64mc.Spec.Walk.Execution (PreAl PostC)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`CtxF` of what `Bytecode::new` makes**: its length is its words', at most `2^34`. -/
theorem newRust_len_lt {ws : List (BitVec 64)} {bc : Model.BytecodeRust} (h : Model.newRust ws = some bc) :
    bc.len < 2 ^ 64 := by
  have hl := Model.newRust_length h
  unfold Model.newRust at h
  split_ifs at h
  cases h
  exact lt_of_le_of_lt hl (by norm_num)

/-- `verify_execution`'s arguments at step 250, sealed: the stack pointer, `walk`'s `Ctx` and `CtxB`, and the
    functional precondition with `CtxF`. -/
@[irreducible] def VePreWR (env : Env) (top : Word) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = sp top ∧ Ctx env (sp top) r M ∧ WalkB.CtxB env (sp top) r M ∧ PreAl env bc pi pf r M ∧ bc.len < 2 ^ 64

/-- **`verify_execution`'s combined contract at step 250**: no abort, and the result `Ok` exactly where the Model's
    `verifyExecutionRust` succeeds. -/
theorem veSealedWR {p : Lprog (Op Reg) Reg} {j needV : Nat} (hveB : WalkB.specB env p j needV)
    (hve : WalkC.specAlCWB env p j needV) {top : Word} (bc : Model.BytecodeRust) (pi : List (BitVec 8))
    (pf : Proof) :
    HoldsT env p j needV (VePreWR env top bc pi pf) (PostC bc pi pf) WalkT.Out := by
  refine Isa.TContract.mono (HoldsT.of_holds hveB (hve bc pi pf))
    (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ => ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' M'' _ ⟨⟨ha, hf, hst, ⟨_, hq, _⟩⟩, hc⟩ => ⟨⟨ha, hf, hst, hq⟩, hc⟩)
    (fun _ _ _ _ _ _ _ h => h)
  unfold VePreWR at hcp
  obtain ⟨h2, hc, hb, ha, hf⟩ := hcp
  have hT : WalkT.PreT env r M' := by unfold WalkT.PreT; rw [h2]; exact hc
  have hB : WalkB.CtxB env (r .x2) r M' := by rw [h2]; exact hb
  refine ⟨?_, ⟨ha, hT, hB, hf⟩, by rw [he.2]; exact hW'⟩
  unfold WalkB.PreB
  exact ⟨hT, hB⟩

/-- **`SFinWR`**: the leftover check passed, the `Proof` stored, `verify_execution` with no abort and functionally,
    the verdict, `X254W`. -/
theorem sFinWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV : Nat} (hnV : 416 + needV ≤ need) (hveB : WalkB.specB env p L.verifyExecution.idx needV)
    (hve : WalkC.specAlCWB env p L.verifyExecution.idx needV) (words : List Word) : SFinWR env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gX : Goes env p i Q ret top rest regs m 508 (X254W words) := houts (508, X254W words) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hCT := hC.mctx
  obtain ⟨hnm, hheap⟩ := hCT.numsS
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨hIW, hIB⟩ := hI
  obtain ⟨M0, ⟨hF, h8M, hbS, hbP, hD⟩, v, ⟨⟨bm, hnew, hbm⟩, hdig⟩, ⟨pos, hDA⟩, hS, hlen, hPh, hc1, hc2, hLv⟩ :=
    id hIW
  have hIT : I237 env ret top regs m R M := ⟨M0, hF, h8M, hbS, hbP, hD⟩
  have h8 : R .x8 = 0#64 := MainB.done_len hDA hC.2.2.1
  have hdec : decodeInput words = some v := by
    have ht := hDA.2.2.2.2
    rw [hDA.len_eq_zero.1 h8] at ht
    exact Tracks.done_nil ht
  have hpre : ∀ r : Reg → Word, r .x2 = sp top → r .x10 = top + 18446744073709551432#64 →
      r .x11 = top + 18446744073709551288#64 → r .x12 = top + 18446744073709551352#64 →
      r .x13 = top + 18446744073709551384#64 → VePreWR env top bm (Model.digestBits v.2.1) v.2.2 r
        (st6P M top (R .x19) (R .x20) (R .x18) (R .x11) (M.getMem (top + 18446744073709551248#64)) (R .x9)) :=
    fun r h2 h10 h11 h12 h13 => by
      have hc := ctx_of hIT hlim hW hCT hal h2 h10 h11 h12 h13
      unfold VePre at hc
      unfold VePreWR
      exact ⟨hc.1, hc.2, MainB.ctxB_of hIB hlim hC h11 h13,
        preAl_of hF hlim hW hCT hal hbm hdig hS hlen hPh hc1 hc2 hLv h2 h10 h11 h12 h13, newRust_len_lt hnew⟩
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x8 = 0#64 := ⟨hF.1, h8⟩
  have hMem := hF.2.1
  have hst : env.Static M := hMem.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hMem.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
  have hcode : M.code = m.code := hMem.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hMem.2.1 hMem.1.1).callee (by omega)
  have hve' := veSealedWR hveB hve (top := top) bm (Model.digestBits v.2.1) v.2.2
  clear hF h8M hbS hbP hD hDA hS hlen hPh hc1 hc2 hLv hbm hdig hIW hIB
  rv_introT hR
  rv_symT hp stop [508] with [hL, hlim] using [hve']
  · exact absurd rfl hc
  · exact hpre _ rfl rfl rfl rfl rfl
  · refine gX _ _ ⟨x254_of hIT hlim hret2_14 (fun a ha => veOut (by omega) rfl ha) hret2_17 hret2_15
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..), ?_⟩
    rw [Tactic.rf_get_x10]
    exact (ult_ok _).trans (by rw [mainAcc_iff hdec hnew, ← hret2_16, resultOkAt_iff])

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.newRust_len_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.newRust_len_lt

/-- info: 'Rv64mc.Proof.MainWR.veSealedWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.veSealedWR

/-- info: 'Rv64mc.Proof.MainWR.sFinWR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.sFinWR
