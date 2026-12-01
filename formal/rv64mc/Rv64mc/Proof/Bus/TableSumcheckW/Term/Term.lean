/-
  Rv64mc.Proof.Bus.TableSumcheckW.Term.Term

  The terminal of `table_sumcheck` with values (instructions 312 to 348 and 427 to 488), from the rows (`S312F` with
  no rows, `S481F` after them) to the epilogue: the zip's length, `transcript.checked()`, the terminal loop (`l6F`,
  by `Total.loop` with the tables left, each pass `ta_okF`, the middle `MidOkF` taken as a hypothesis, `te_okF`), the
  check against the claim and `Ok(rows)` or `Err`, matched with the mirror's `afterRows` on every path.

  ## Main results

  * `l6F`, `term_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Term.TF
import Rv64mc.Proof.Bus.TableSumcheckW.Term.TA
import Rv64mc.Proof.Bus.TableSumcheckW.Term.TE

namespace Rv64mc.Proof.Bus.TableSumcheckW.Term

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx PostK Out)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **The terminal loop with values**, from its head: a pass, back to the head with the next table or on to the
    terminal check. -/
theorem l6F (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needS needD needM : Nat} (hnC : 336 + needC ≤ need) (hnS : 336 + needS ≤ need)
    (hnD : 336 + needD ≤ need) (hnM : 336 + needM ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z : Nat}
    (hZ : Z = min (min (regs .x12).toNat n) (regs .x16).toNat)
    (hmid : ∀ W RP n Z t, MidOkF env a p i Q ret top rest regs m W RP n Z t)
    (hfin : ∀ R M, FinF env a ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ t, k = Z - t ∧ L6F env a ret top regs m W RP n Z t R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ t, k = Z - t ∧ L6F env a ret top regs m W RP n Z t R M)
    fun k R M ⟨t, hk, hI⟩ ih => ?_
  have htZ := hI.1.2.2.2.1
  have hnext : ∀ R M, L6F env a ret top regs m W RP n Z (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ :=
    fun R' M' h' => ih (k - 1) _ _ (by omega) ⟨t + 1, by omega, h'⟩
  refine ta_okF env a p i L hp hL hnC hnS hnc hsf hstop hstk h16 hW hC hx2 hA ?_ R M hI
  exact hmid W RP n Z t fun B c R M h =>
    te_okF env a p i L hp hL hnD hnM hdot hmul hstop hstk h16 hW hC hx2 hA (B := B) (c := c) hZ hnext hfin R M h

/-- **The terminal with values** (instructions 312 to 348 and 427 to 488), from the rows collected, none
    (instruction 312) or some (instruction 481), with the rows' pointer below `NEXT` where there is no table. -/
theorem term_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needS needD needM : Nat} (hnC : 336 + needC ≤ need) (hnS : 336 + needS ≤ need)
    (hnD : 336 + needD ≤ need) (hnM : 336 + needM ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (PostKF env a) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hA : PreA env a regs m) (hx2 : regs .x2 = top)
    (hmid : ∀ W RP n Z t, MidOkF env a p i Q ret top rest regs m W RP n Z t) :
    (∀ P N W RP R M, S312F env a ret top regs m P N W RP 0 R M ∧
        (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩) ∧
    (∀ P N W RP n R M, S481F env a ret top regs m P N W RP n R M ∧
        (regs .x12 = 0#64 → RP.toNat ≤ (env.next M).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩) := by
  have hn : 336 ≤ need := by omega
  have h630 : ∀ P N W RP n R M, S315F env a ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := fun P N W RP n =>
    z630_okF env a p i L hp hk hstk hn h16 hW hC hx2 hA fun R M h =>
      l6F env a p i L hp hL hnC hnS hnD hnM hnc hsf hdot hmul hstop hstk h16 hW hC hA hx2 rfl hmid
        (fin_okF env a p i L hp hk hstk hn h16 hW hC hx2) _ R M ⟨0, rfl, h⟩
  exact ⟨fun P N W RP => z312_okF env a p i L hp hstk hn h16 hW hC hx2 (h630 P N W RP 0),
    fun P N W RP n => z481_okF env a p i L hp hstk hn h16 hW hC hx2 (h630 P N W RP n)⟩

end Rv64mc.Proof.Bus.TableSumcheckW.Term

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.l6F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.l6F

/--
info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.term_okF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.term_okF
