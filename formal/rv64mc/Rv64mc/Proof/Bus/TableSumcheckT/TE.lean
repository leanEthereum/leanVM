/-
  Rv64mc.Proof.Bus.TableSumcheckT.TE

  A pass of `table_sumcheck`'s terminal loop, its end (instructions 427 to 449): `dot` of the form powers with the
  forms' values, `E::mul` by the weight, the reloads, back to the loop's head (`L6` at `t + 1`) or to the terminal check
  (`SF`) (`te_ok`); and the loop itself (`l6`, by `Total.loop` with the tables left), each pass `ta_ok`, `tb_ok`,
  `tc_ok`, `l7`, `x426_ok`, `te_ok`.

  ## Main results

  * `esl_owned`, `te_ok`, `l6`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.TD

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A slice of `Ctx` (`ESl`), owned from any lower stack pointer in any later memory. -/
theorem esl_owned {env : Env} {m X : MachineState} {top q sp : Word} {N : Nat} (h : ESl env m top q N)
    (hn : (env.next m).toNat ≤ (env.next X).toNat) (hsp : sp.toNat ≤ top.toNat) :
    env.Owned X sp q (16 * N) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  exact ⟨h1.imp (fun h => by omega) (fun h => by omega), h2⟩

set_option rv_sym.heap true in
/-- **A pass's end** (instructions 427 to 449). -/
theorem te_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needM : Nat} (hnD : 336 + needD ≤ need) (hnM : 336 + needM ≤ need)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat} {B : Word} {c : Nat}
    (hnext : ∀ R M, L6 env ret top regs m W RP n Z (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, SF env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S427 env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h22, h27, htZ, hZL, hZn, hZf, h50, hBo, hP⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hdot' := Multilinear.DotSafe2T.dotSafe2 hdot
  have hmul' := Field.KInvT.dropPost hmul
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have h10 : M.getMem (top + 18446744073709551296#64) = regs .x29 := hP.2.1.2.2.2.2.2.1
  have h18 : M.getMem (top + 18446744073709551304#64) = regs .x30 := hP.2.1.2.2.2.2.2.2.1
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hX := PLift.up hP
  clear hP
  rv_introT hR
  rv_symT hp stop [660, 914] with [hL, hlim] using [hdot', hmul']
  have hge := hW.next_ge
  · rcases hBo with ⟨h0, hB8⟩ | ⟨-, -, -, -, hB3⟩
    · left; rw [hB8, h27, h0]; simp only [BitVec.toNat_ofNat]; omega
    · left; rw [h27]; omega
  · rcases hBo with ⟨h0, hB8⟩ | ⟨-, -, -, -, hB3⟩
    · rw [hB8, h27, h0]; decide
    · rw [h27]; omega
  · rcases hBo with ⟨h0, -⟩ | ⟨hBw, hBa, -, -, -⟩
    · left; rw [h27, h0]
    · right; rw [h27]; exact ⟨hBw, hBa⟩
  all_goals
    have hP := hX.down
    obtain ⟨P1, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC hP hlim hret1_14 hret1_16 hret1_15
      (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hx2
    obtain ⟨P2, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC P1 hlim hret2_14 hret2_16 hret2_15
      (fun _ h => h.elim) (fun a h _ => keep2_1 a h) hx2
    have h50' : m2.getMem (top + 18446744073709551360#64) = M.getMem (top + 18446744073709551360#64) := by
      have e : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
      rw [keep2_1 _ (Tactic.le_of_toNat (by rw [e, hsp]; omega)),
        keep1_1 _ (Tactic.le_of_toNat (by rw [e, hsp]; omega))]
  · have ht1 : t + 1 < Z := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega), h22, h50]; omega
    refine hnext _ _ ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ht1, hZL, hZn, hZf, P2⟩
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x11]; exact hP.2.1.2.1
    · rw [Tactic.rf_get_x12]; exact hP.2.1.1
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22, toNat_add_ofNat (by omega), h22]
    · rw [Tactic.rf_get_x27]; exact h50
  · exact hfin _ _ ⟨rfl, P2.1, P2.2.1.2.2.2.2.2.2.2.1, P2.2.2.1, P2.2.2.2.1⟩

/-- **The terminal loop**, from its head: a pass, back to the head with the next table or on to the terminal check. -/
theorem l6 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needS needK needD needA needR needH needF needM : Nat} (hnC : 336 + needC ≤ need)
    (hnS : 336 + needS ≤ need) (hnK : 336 + needK ≤ need) (hnD : 336 + needD ≤ need) (hnA : 336 + needA ≤ need)
    (hnR : 336 + needR ≤ need) (hnH : 336 + needH ≤ need) (hnF : 336 + needF ≤ need) (hnM : 336 + needM ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hcs : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needK)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hfe : Layout.FormEvaluateT.specT env p L.evaluate.idx needF)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z : Nat}
    (hfin : ∀ R M, SF env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ t, k = Z - t ∧ L6 env ret top regs m W RP n Z t R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ t, k = Z - t ∧ L6 env ret top regs m W RP n Z t R M)
    fun k R M ⟨t, hk, hI⟩ ih => ?_
  have htZ := hI.2.2.2.1
  have hnext : ∀ R M, L6 env ret top regs m W RP n Z (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ :=
    fun R' M' h' => ih (k - 1) _ _ (by omega) ⟨t + 1, by omega, h'⟩
  refine ta_ok env p i L hp hL hnC hnS hnc hsf hstop hstk h16 hW hC hx2 ?_ R M hI
  refine tb_ok env p i L hp hL hnK hnD hcs hdot hstop hstk h16 hW
    hC hx2 ?_
  refine tc_ok env p i L hp hL hnA hnR hnH hal hres hhe hstop hstk h16 hW hC hx2 (fun FP B c R M h => ?_)
    (fun _ => te_ok env p i L hp hL hnD hnM hdot hmul hstop hstk h16 hW hC hx2 hnext hfin)
  exact l7 env p i L hp hL hnF hfe hstop hstk h16 hW hC hx2 (x426_ok env p i L hp hstk (by omega) h16 hW
    (te_ok env p i L hp hL hnD hnM hdot hmul hstop hstk h16 hW hC hx2 hnext hfin)) _ R M ⟨0, rfl, h⟩

end Rv64mc.Proof.Bus.TableSumcheckT
