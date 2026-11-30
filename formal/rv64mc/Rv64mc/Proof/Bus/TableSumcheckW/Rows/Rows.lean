/-
  Rv64mc.Proof.Bus.TableSumcheckW.Rows.Rows

  `rows` in `table_sumcheck` with values (instructions 203 to 312 and 473 to 481, `rows_okF`): from the weights
  computed (`S203F`) to the rows collected (`S481F`), none (`S312F`), or `next_scalars`' `Err` through the epilogue.
  The set-up (`r0_okF`) then the loop (`l5F`), the run carried as `rowsFrom` at the pair reached. With no tables the
  rows' buffer is the dangling `8`, below `NEXT`; past the last pair the tables are not none.

  ## Main results

  * `rows_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Rows.RL

namespace Rv64mc.Proof.Bus.TableSumcheckW.Rows

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

/-- **`rows` with values** (instructions 203 to 312 and 473 to 481). -/
theorem rows_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) TableSumcheckT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (h312 : ∀ P N W RP R M, S312F env a ret top regs m P N W RP 0 R M ∧
      (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩)
    (h481 : ∀ P N W RP n R M, S481F env a ret top regs m P N W RP n R M ∧
      (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩) :
    ∀ P N W R M, S203F env a ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ := fun P N W =>
  r0_okF env a p i L hp hL hnA hnH hal hhe hstop hstk h16 hW hC hA hx2
    (fun RP R M h => l5F env a p i L hp hL hdata hnA hnH hnC hnS hnP hnN hal hhe hcp hsf hpb hns hnsP hstop hstk
      h16 hW hC hA hx2
      (fun n R M h' => h481 P N W RP (n + 1) R M ⟨h', fun h0 => by
        obtain ⟨⟨⟨-, -, -, -, -, -, -, -, hle, -⟩, -⟩, -⟩ := h'
        rw [h0] at hle
        simp at hle⟩)
      (err473_okF env a p i L hp hk hstk (by omega) h16 hW hC hx2)
      (min (regs .x12).toNat (regs .x14).toNat) R M ⟨0, (Nat.sub_zero _).symm, h⟩)
    (h312 P N W)

end Rv64mc.Proof.Bus.TableSumcheckW.Rows

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Rows.rows_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Rows.rows_okF
