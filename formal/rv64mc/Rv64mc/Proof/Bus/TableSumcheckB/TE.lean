/-
  Rv64mc.Proof.Bus.TableSumcheckB.TE

  A pass of `table_sumcheck`'s terminal loop with no abort, its end (instructions 427 to 449, `TableSumcheckT.TE`'s
  `te_ok`): `dot(form_powers, form_values)` of one length, the forms' count being the form powers' (`S427B`), then
  `E::mul` by the weight, back to the loop's head (`L6B` at `t + 1`, the cursor the first `t + 1` tables'
  `n_constraints`) or to the terminal check (`SFB`). The loop itself (`l6B`, by `Total.loop`), each pass `ta_okB`, the
  middle `MidOk` (a hypothesis) and `te_okB`; and around it the zip's length, `checked()` and the returns
  (`z481_okB`, `z312_okB`).

  ## Main results

  * `te_okB`, `l6B`, `z481_okB`, `z312_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.TA

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **A pass's end with no abort** (instructions 427 to 449). -/
theorem te_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needM : Nat} (hnD : 336 + needD ≤ need) (hnM : 336 + needM ≤ need)
    (hdot : DtW env p L.dot.idx needD) (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat} {B : Word} {c : Nat}
    (hnext : ∀ R M, L6B env ret top regs m W RP n Z (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, SFB env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S427B env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h22, h27, htZ, hZL, hZn, hZf, h50, hBo, hP⟩, hTX, hRX, hnm, hZ, h18, hcF⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have h10 : M.getMem (top + 18446744073709551296#64) = regs .x29 := hP.2.1.2.2.2.2.2.1
  have h18' : M.getMem (top + 18446744073709551304#64) = regs .x30 := hP.2.1.2.2.2.2.2.2.1
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hc' : (regs .x30).toNat = c := hcF.symm
  have hX := PLift.up (And.intro hP (And.intro hTX hRX))
  clear hP hTX hRX
  rv_introT hR
  rv_symT hp stop [660, 914] with [hL, hlim] using [hdot, hmul]
  · rw [h18', hc']
    rcases hBo with ⟨h0, hB8⟩ | ⟨-, -, -, -, hB3⟩
    · left; rw [hB8, h0]; have := hW.next_ge; simp only [BitVec.toNat_ofNat]; omega
    · left; omega
  · rw [h18', hc']
    rcases hBo with ⟨h0, hB8⟩ | ⟨hBw, -, -, -, -⟩
    · rw [hB8, h0]; decide
    · exact hBw.lt
  · rw [h18', h10, hc']
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · exact .inl h0
    · obtain ⟨hFw, hFa⟩ := hC.fp.2.resolve_left (by omega)
      rw [hc'] at hFw
      rcases hBo with ⟨h0, -⟩ | ⟨hBw, hBa, -⟩
      · omega
      · exact .inr ⟨hFw, hFa, hBw, hBa⟩
  all_goals
    obtain ⟨hP, hTX, hRX⟩ := hX.down
    obtain ⟨P1, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC hP hlim hret1_14 hret1_17 hret1_15
      (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hx2
    obtain ⟨P2, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC P1 hlim hret2_14 hret2_19 hret2_15
      (fun _ h => h.elim) (fun a h _ => keep2_1 a h) hx2
    have htr := hC.hT
    have htl := (hC.lts (by omega)).2.1
    have hG : Ground m2 (tr m top) false := by
      show MachineState.getMem m2 _ = 0#64
      rw [keep2_1 _ (Tactic.le_of_toNat (by rw [hsp]; omega)), keep1_1 _ (Tactic.le_of_toNat (by rw [hsp]; omega))]
      exact hTX.1
  · have ht1 : t + 1 < Z := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega), h22, h50]; omega
    have hRX2 := rowsX_keep (rowsX_keep hRX hP.2.2.2.1 hret1_14.1 fun b hb => keep1_2 b (.inl hb)) P1.2.2.2.1
      hret2_14.1 fun b hb => keep2_2 b (.inl hb)
    have hs : (t + 1) * pT (nF regs) = t * pT (nF regs) + pT (nF regs) := Nat.succ_mul _ _
    refine hnext _ _ ⟨⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ht1, hZL, hZn, hZf, P2⟩, ⟨hG, ?_⟩, hRX2, hnm, hZ, ?_⟩
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x11]; exact hP.2.1.2.1
    · rw [Tactic.rf_get_x12]; exact hP.2.1.1
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22, toNat_add_ofNat (by omega), h22]
    · rw [Tactic.rf_get_x27]; exact h50
    · have := hTX.2; omega
    · rw [Tactic.rf_get_x20]; exact h18
  · exact hfin _ _ ⟨⟨rfl, P2.1, P2.2.1.2.2.2.2.2.2.2.1, P2.2.2.1, P2.2.2.2.1⟩, hG⟩

/-- **The terminal loop with no abort**, from its head: a pass (`ta_okB`, the middle `hmid`, `te_okB`), back to the
    head with the next table or on to the terminal check. -/
theorem l6B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needM : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hnM : 336 + needM ≤ need) (hnc : NcW env p L.nConstraints.idx needC) (hdot : DtW env p L.dot.idx needD)
    (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n : Nat}
    (hmid : ∀ t, MidOk env p i Q ret top rest regs m W RP n (zN regs) t)
    (hfin : ∀ R M, SFB env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ t, k = zN regs - t ∧ L6B env ret top regs m W RP n (zN regs) t R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ t, k = zN regs - t ∧ L6B env ret top regs m W RP n (zN regs) t R M)
    fun k R M ⟨t, hk, hI⟩ ih => ?_
  have htZ := hI.1.2.2.2.1
  have hnext : ∀ R M, L6B env ret top regs m W RP n (zN regs) (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ :=
    fun R' M' h' => ih (k - 1) _ _ (by omega) ⟨t + 1, by omega, h'⟩
  exact ta_okB env p i L hp hL hnC hnc hstk h16 hW hC hCB hx2
    (hmid t fun B c => te_okB env p i L hp hL hnD hnM hdot hmul hstk h16 hW hC hx2 (B := B) (c := c) hnext hfin) R M
    hI

/-- **From the rows (instruction 481) to the return with no abort**: the zip's length, `checked()`, the terminal
    loop and the result. -/
theorem z481_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needM : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hnM : 336 + needM ≤ need) (hnc : NcW env p L.nConstraints.idx needC) (hdot : DtW env p L.dot.idx needD)
    (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {n : Nat}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hmid : ∀ t, MidOk env p i Q ret top rest regs m W RP n (zN regs) t) :
    ∀ R M, S481B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩ := by
  have hn : 336 ≤ need := by omega
  have hfin := fin_okB env p i L hp hk hstk hn h16 hW hC hx2 (RP := RP) (n := n)
  exact z481_toB env p i L hp hstk hn h16 hW hC hx2 (z630_okB env p i L hp hstk hn h16 hW hC
    (fun R M h => l6B env p i L hp hL hnC hnD hnM hnc hdot hmul hstk h16 hW hC hCB hx2 hmid hfin _ R M ⟨0, rfl, h⟩)
    hfin (ok928_okB env p i L hp hk hstk hn h16 hW hC hx2))

/-- **From no rows (instruction 312) to the return with no abort**: the zip's length `0`, `checked()` and the
    result (the loop is not entered). -/
theorem z312_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needM : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hnM : 336 + needM ≤ need) (hnc : NcW env p L.nConstraints.idx needC) (hdot : DtW env p L.dot.idx needD)
    (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {n : Nat}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hmid : ∀ t, MidOk env p i Q ret top rest regs m W RP n (zN regs) t) :
    ∀ R M, S312B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩ := by
  have hn : 336 ≤ need := by omega
  have hfin := fin_okB env p i L hp hk hstk hn h16 hW hC hx2 (RP := RP) (n := n)
  exact z312_toB env p i L hp hstk hn h16 hW hC hx2 (z630_okB env p i L hp hstk hn h16 hW hC
    (fun R M h => l6B env p i L hp hL hnC hnD hnM hnc hdot hmul hstk h16 hW hC hCB hx2 hmid hfin _ R M ⟨0, rfl, h⟩)
    hfin (ok928_okB env p i L hp hk hstk hn h16 hW hC hx2))

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.te_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.te_okB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.l6B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.l6B

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.z481_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.z481_okB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.z312_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.z312_okB
