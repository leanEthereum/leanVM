/-
  Rv64mc.Proof.Bus.TableSumcheckT

  `verifier::bus::table_sumcheck` is total (`specT`, stated in `TableSumcheckT.Base`): from `Ctx` (`sret`, the
  transcript and its proof, the tables, the heights, `bus_forms`, the constraint and form powers, the equality point),
  it returns with the transcript `TranscriptAtT` and owned again, its proof's address kept, and unless `sret` holds
  `Err` (the niche `-1`), the rows `RowsT` there, writing at most `sret`, the sponge and the stream offset besides
  what it allocates, or ends the run with `a0 = 2`. Safety only.

  The parts are the modules `TableSumcheckT.*`; `tail_ok` composes those from `sumcheck`'s `Ok` on (the point, the
  weights, the rows, the terminal loop, the result), and `kept` runs the prologue (instructions 0 to 29) to `E29`,
  then the maximum, `sumcheck` and `tail_ok`. Beside its callees' contracts, the proof needs the widths' table in
  the static data (`hdata`, read by the rows' loop).

  ## Main results

  * `tail_ok`, `kept`, `total`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.TE

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl d_c48_a47cc263_words)

/-- **From `sumcheck`'s `Ok` to the return** (instruction 65 on): the point, the weights, the rows, the terminal
    loop and the result. -/
theorem tail_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needA needR needH needE needM needP needC needN needS needK needT needD needF : Nat}
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnH : 336 + needH ≤ need) (hnE : 336 + needE ≤ need)
    (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need) (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need)
    (hnS : 336 + needS ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need) (hnD : 336 + needD ≤ need)
    (hnF : 336 + needF ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.e_AsSpecFromElem_FromElemGlobal.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hcs : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needT)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hev : Layout.FormEvaluateT.specT env p L.evaluate.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, S65 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  have hn : 336 ≤ need := by omega
  have hfin : ∀ (RP : Word) (n : Nat) R M, SF env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩ := fun RP n =>
    fin_ok env p i L hp hk hstk hn h16 hW hC hx2 (RP := RP) (n := n)
  have hok : ∀ (RP : Word) (n : Nat) R M, SF env ret top regs m RP n R M ∧ R .x13 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 928, ret, top⟩ :: rest, R, M⟩ := fun RP n =>
    ok928_ok env p i L hp hk hstk hn h16 hW hC hx2 (RP := RP) (n := n)
  have h630 : ∀ (P N W RP : Word) (n : Nat) R M, S315 env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := fun P N W RP n =>
    z630_ok env p i L hp hstk hn h16 hW hC (P := P) (N := N)
      (fun Z R M h => l6 env p i L hp hL hnK hnS hnT hnD hnA hnR hnH hnF hnM hnc hsf hcs hdot hal hres hhe hev hmul
        hstop hstk h16 hW hC hx2 (Z := Z) (hfin RP n) _ R M ⟨0, rfl, h⟩) (hfin RP n) (hok RP n)
  have h203 : ∀ (P N W : Word) R M, S203 env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ := fun P N W =>
    r0_ok env p i L hp hL hnA hnH hal hhe hstop hstk h16 hW hC hx2
      (fun RP R M h => l5 env p i L hp hL hdata hnA hnH hnC hnS hnP hnN hal hhe hcp hsf hpb hns hstop hstk h16 hW hC
        hx2 (fun n R M h => z481_ok env p i L hp hstk hn h16 hW hC hx2 (h630 P N W RP n) R M h)
        (err473_ok env p i L hp hk hstk hn h16 hW hC hx2) _ R M ⟨0, rfl, h⟩)
      (fun RP R M h => z312_ok env p i L hp hstk hn h16 hW hC hx2 (h630 P N W RP 0) R M h)
  have h142 : ∀ (P N : Word) R M, S142 env ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := fun P N =>
    w0_ok env p i L hp hL hnE hfe hstop hstk h16 hW hC hx2
      (fun W R M h => l3 env p i L hp hL hnM hnP hmul hpb hstop hstk h16 hW hC hx2 (h203 P N W) _ R M ⟨0, rfl, h⟩)
      (h203 P N)
  exact pt1_ok env p i L hp hL hnA hnR hnH hal hres hhe hstop hstk h16 hW hC hx2 fun C n =>
    pt2_ok env p i L hp hstk hn h16 hW hC (fun P R M h => l2 env p i L hp hstk hn h16 hW hC (h142 P n) _ R M
      ⟨0, rfl, h⟩) (h142 · n)

set_option rv_sym.heap true in
/-- **`table_sumcheck` returns `PostK`**: the prologue, then the parts. -/
theorem kept (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needO needQ needA needR needH needE needM needP needC needN needS needK needT needD needF : Nat}
    (hnO : 336 + needO ≤ need) (hnQ : 336 + needQ ≤ need)
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnH : 336 + needH ≤ need) (hnE : 336 + needE ≤ need)
    (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need) (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need)
    (hnS : 336 + needS ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need) (hnD : 336 + needD ≤ need)
    (hnF : 336 + needF ≤ need)
    (hfo : Runtime.FromElemOptT.FromElemOptSpecT env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needO)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needQ)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.e_AsSpecFromElem_FromElemGlobal.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hcs : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needT)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hev : Layout.FormEvaluateT.specT env p L.evaluate.idx needF) :
    HoldsT env p i need (PreT env) (PostK env) Out (Stop := AbortStop) := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 336 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hn : 336 ≤ need := by omega
  have hmax := max_ok env p i L hp hpre_3 hn hpre_7 hpre_8 hC
    (sc_ok env p i L hp hL hnO hnQ hfo hsc hstop hpre_3 hpre_7 hpre_8 hC hpre_2
      (err_ok env p i L hp hk hpre_3 hn hpre_7 hpre_8 hC hpre_2)
      (tail_ok env p i L hp hL hdata hnA hnR hnH hnE hnM hnP hnC hnN hnS hnK hnT hnD hnF hal hres hhe hfe hmul hpb
        hcp hns hsf hnc hcs hdot hev hstop hk hpre_3 hpre_7 hpre_8 hC hpre_2))
  clear hpre_6
  obtain ⟨-, -, hlt⟩ := hC.lts (by omega)
  rv_symT hp stop [58] with [hL, hwith_1]
  refine hmax _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [Tactic.rf_get_x8],
    by rw [Tactic.rf_get_x18], by rw [Tactic.rf_get_x20], rfl, rfl, rfl, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]

/-- **`table_sumcheck` is total**, from `kept`: the transcript owned again by `OwnedT.of_next`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)])
    {need needO needQ needA needR needH needE needM needP needC needN needS needK needT needD needF : Nat}
    (hnO : 336 + needO ≤ need) (hnQ : 336 + needQ ≤ need)
    (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnH : 336 + needH ≤ need) (hnE : 336 + needE ≤ need)
    (hnM : 336 + needM ≤ need) (hnP : 336 + needP ≤ need) (hnC : 336 + needC ≤ need) (hnN : 336 + needN ≤ need)
    (hnS : 336 + needS ≤ need) (hnK : 336 + needK ≤ need) (hnT : 336 + needT ≤ need) (hnD : 336 + needD ≤ need)
    (hnF : 336 + needF ≤ need)
    (hfo : Runtime.FromElemOptT.FromElemOptSpecT env p L.optionE_AsSpecFromElem_FromElemGlobal.idx needO)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needQ)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.e_AsSpecFromElem_FromElemGlobal.idx needE)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hcs : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needT)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hev : Layout.FormEvaluateT.specT env p L.evaluate.idx needF) :
    specT env p i need :=
  Isa.TContract.mono (kept env p i L hp hL hdata hnO hnQ hnA hnR hnH hnE hnM hnP hnC hnN hnS hnK hnT hnD hnF hfo hsc
      hal hres hhe hfe hmul hpb hcp hns hsf hnc hcs hdot hev) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hC, _⟩, _⟩ ⟨⟨ha, hf, hs, hT, hP, hR⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, hT, hC.tO.of_next hf.1 hP, hP, hR⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.TableSumcheckT

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckT.total
