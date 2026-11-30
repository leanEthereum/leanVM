/-
  Rv64mc.Proof.Bus.TableSumcheckB.RL

  `rows` in `table_sumcheck` with no abort (instructions 203 to 301): the set-up (`r0_okB`), then the loop (`l5B`,
  by `Total.loop` with the pairs left) whose every pass (`ra_okB`, `rb1_okB`, `rb2_okB`) ends at the head with one
  more row, past the last pair (481, `S481B`), or with `next_scalars`' `Err` (473, `E473`), which `err473_okB` stores
  into `sret` (`Err`, the niche `-1`) before the epilogue.

  ## Main results

  * `err473_okB`, `l5B`, `rows_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.RB

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

set_option rv_sym.heap true in
/-- **`next_scalars`' `Err` into `sret` with no abort** (instruction 473), then the epilogue. -/
theorem err473_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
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
  exact ret_okB env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b, fun h => absurd h0 h, fun h => absurd h0 h⟩

/-- **`rows`' loop with no abort** (instructions 241 to 301), from the head with `j` rows: past the last pair
    (`S481B`), or `next_scalars`' `Err`. -/
theorem l5B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needC needN : Nat} (hnA : 336 + needA ≤ need) (hnC : 336 + needC ≤ need)
    (hnN : 336 + needN ≤ need) (hal : AlW env p L.alloc.idx needA) (hcp : CpW env p L.memcpy.idx needC)
    (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word}
    (hend : ∀ n R M, S481B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧ L5B env L ret top regs m P N W RP j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧ L5B env L ret top regs m P N W RP j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  have hj := hI.1.2.2.2.2.2.2.1
  refine ra_okB env p i L hp hL hnA hnC hal hcp hstk h16 hW hC hCB hx2 (fun Qp R M h => ?_) R M hI
  refine rb1_okB env p i L hp hdata hstk h16 hW hC hCB hx2 (by omega) (fun R M h' => ?_) R M h
  refine rb2_okB env p i L hp hL hnN hns hstk h16 hW hC hCB hx2
    (fun R M h'' => ih (k - 1) R M (by omega) ⟨j + 1, by omega, h''⟩) (hend (j + 1)) herr R M h'

/-- **`rows` with no abort** (instructions 203 to 301): from the weights computed to the rows collected (`S481B`),
    none (`S312B`), or `next_scalars`' `Err` (`E473`). -/
theorem rows_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needC needN : Nat} (hnA : 336 + needA ≤ need) (hnC : 336 + needC ≤ need)
    (hnN : 336 + needN ≤ need) (hal : AlW env p L.alloc.idx needA) (hcp : CpW env p L.memcpy.idx needC)
    (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hend : ∀ RP n R M, S481B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (hnone : ∀ RP R M, S312B env ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S203B env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ :=
  r0_okB env p i L hp hL hnA hal hstk h16 hW hC hCB hx2
    (fun RP R M h => l5B env p i L hp hL hdata hnA hnC hnN hal hcp hns hstk h16 hW hC hCB hx2 (hend RP) herr
      (min (regs .x12).toNat (regs .x14).toNat) R M ⟨0, (Nat.sub_zero _).symm, h⟩) hnone

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.rows_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.rows_okB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.err473_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.err473_okB

end Rv64mc.Proof.Bus.TableSumcheckB
