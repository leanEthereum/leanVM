/-
  Rv64mc.Proof.Bus.TableSumcheckT.RL

  `rows`' loop in `table_sumcheck` (instructions 241 to 301, `l5`): from the head with `j` rows, every pass
  (`ra_ok`, `rb1_ok`, `rb2_ok`) ends at the head with `j + 1` rows, past the last pair (481, `S481`), or with
  `next_scalars`' `Err` (473, `E473`), which `err473_ok` stores into `sret` (`Err`, the niche `-1`) before the epilogue.

  ## Main results

  * `base_out3'`, `err473_ok`, `l5`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.RB
import Rv64mc.Proof.Bus.TableSumcheckT.Ent

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`BaseM` across three stores into `sret`**, at `+8`, `+16`, then `+0` (`v0`). -/
theorem base_out3' {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {v0 v1 v2 : Word}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) :
    BaseM env ret top regs m (((M.setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2).setMem
      (regs .x10) v0) ∧
    (((M.setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2).setMem (regs .x10) v0).getMem (regs .x10) =
      v0 := by
  obtain ⟨hl1, -, -⟩ := hC.lts (by omega)
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by tn
  obtain ⟨b1, -⟩ := base_out (a := regs .x10 + 8#64) (v := v1) hC hB hlim ⟨by omega, by omega⟩
  obtain ⟨b2, -⟩ := base_out (a := regs .x10 + 16#64) (v := v2) hC b1 hlim ⟨by omega, by omega⟩
  obtain ⟨b3, -⟩ := base_out (a := regs .x10) (v := v0) hC b2 hlim ⟨Nat.le_refl _, by omega⟩
  exact ⟨b3, MachineState.getMem_setMem_eq⟩

set_option rv_sym.heap true in
/-- **`next_scalars`' `Err` into `sret`** (instruction 473), then the epilogue. -/
theorem err473_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, h38⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_introT hR
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [152] with [hlim]
  rw [h38]
  obtain ⟨b, h0⟩ := base_out3' (v0 := 18446744073709551615#64) (v1 := R .x26) (v2 := R .x21) hC hX.down hlim
  exact ret_ok env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b, fun h => absurd h0 h⟩

/-- **`rows`' loop** (instructions 241 to 301), from the head with `j` rows: past the last pair with
    some rows (`S481`), or `next_scalars`' `Err`. -/
theorem l5 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needH needC needS needP needN : Nat} (hnA : 336 + needA ≤ need) (hnH : 336 + needH ≤ need)
    (hnC : 336 + needC ≤ need) (hnS : 336 + needS ≤ need) (hnP : 336 + needP ≤ need)
    (hnN : 336 + needN ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word}
    (hend : ∀ n R M, S481 env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧ L5 env L ret top regs m P N W RP j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧ L5 env L ret top regs m P N W RP j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  have hj := hI.2.2.2.2.2.2.1
  refine ra_ok env p i L hp hL hnA hnH hnC hnS hal hhe hcp hsf hstop hstk h16 hW hC hx2 (fun Qp R M h => ?_) R M hI
  refine rb1_ok env p i L hp hL hdata hnP hpb hstop hstk h16 hW hC (fun R M h' => ?_) R M h
  refine rb2_ok env p i L hp hL hnN hns hstop hstk h16 hW hC hx2
    (fun R M h'' => ih (k - 1) R M (by omega) ⟨j + 1, by omega, h''⟩) (hend (j + 1)) herr R M h'

end Rv64mc.Proof.Bus.TableSumcheckT
