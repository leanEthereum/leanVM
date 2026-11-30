/-
  Rv64mc.Proof.Bus.TableSumcheckW.Rows.RL

  `rows`' loop with values (instructions 241 to 301, `l5F`): `TableSumcheckT.l5` carrying `RowsW`, every pass
  (`ra_okF`, `rb1_okF`, `rb2_okF`) ending at the head with one more row, past the last pair (481, `S481F`), or with
  `next_scalars`' `Err` (473, `E473F`, the run `none`), which `err473_okF` stores into `sret` (`Err`, the niche `-1`)
  before the epilogue with the spec's `none` arm (`post_none`).

  ## Main results

  * `post_none`, `err473_okF`, `l5F`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Rows.RB

namespace Rv64mc.Proof.Bus.TableSumcheckW.Rows

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx BaseM base_out3')
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

/-- **The spec's `none` arm**: the run fails and `sret` holds `Err`'s niche. -/
theorem post_none {env : Env} {a : Arg} {regs R : Reg → Word} {m M : MachineState} (hG : a.G = none)
    (h0 : M.getMem (regs .x10) = 18446744073709551615#64) :
    TableSumcheck.Post env a.tables a.heights a.forms a.cps a.fps a.eqp a.target a.t regs m R M := by
  unfold TableSumcheck.Post
  have e : (Model.tableSumcheckRust a.tables a.heights a.forms a.cps a.fps a.eqp a.target).run a.t = none := hG
  rw [e]
  show M.getMem (regs .x10 + BitVec.ofNat 64 Layouts.ResultTableEvaluations.tagOffset) =
    BitVec.ofNat 64 Layouts.ResultTableEvaluations.Err.tag
  rw [show regs .x10 + BitVec.ofNat 64 Layouts.ResultTableEvaluations.tagOffset = regs .x10 from BitVec.add_zero _]
  exact h0

set_option rv_sym.heap true in
/-- **`next_scalars`' `Err` into `sret` with values** (instruction 473), then the epilogue. -/
theorem err473_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (hp : p[i]? = some (tmpl L)) {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) TableSumcheckT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, E473F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, h38⟩, hG⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_introT hR
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up hB
  have hY := PLift.up hG
  clear hB hG
  rv_symT hp stop [152] with [hlim]
  rw [h38]
  obtain ⟨b, h0⟩ := base_out3' (v0 := 18446744073709551615#64) (v1 := R .x26) (v2 := R .x21) hC hX.down hlim
  exact ret_okF env a p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b, fun h => absurd h0 h, post_none hY.down h0⟩

/-- **`rows`' loop with values** (instructions 241 to 301), from the head with `j` rows: past the last pair
    (`S481F`), or `next_scalars`' `Err` (`E473F`). -/
theorem l5F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {P N W RP : Word}
    (hend : ∀ n R M, S481F env a ret top regs m P N W RP (n + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩)
    (herr : ∀ R M, E473F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧
      L5F env a L ret top regs m P N W RP j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ j, k = min (regs .x12).toNat (regs .x14).toNat - j ∧
      L5F env a L ret top regs m P N W RP j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  have hj := hI.1.2.2.2.2.2.2.1
  refine ra_okF env a p i L hp hL hnA hnH hnC hnS hal hhe hcp hsf hstop hstk h16 hW hC hA hx2
    (fun Qp R M h => ?_) R M hI
  refine rb1_okF env a p i L hp hL hdata hnP hpb hstop hstk h16 hW hC hA hx2 (fun R M h' => ?_) R M h
  refine rb2_okF env a p i L hp hL hnN hns hnsP hstop hstk h16 hW hC hA hx2
    (fun R M h'' => ih (k - 1) R M (by omega) ⟨j + 1, by omega, h''⟩) (hend j) herr R M h'

end Rv64mc.Proof.Bus.TableSumcheckW.Rows

/--
info: 'Rv64mc.Proof.Bus.TableSumcheckW.Rows.err473_okF' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Rows.err473_okF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Rows.l5F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Rows.l5F
