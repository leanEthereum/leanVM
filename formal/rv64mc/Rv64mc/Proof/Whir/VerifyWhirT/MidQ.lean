/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidQ

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6b5: the row at level `0`, the inline `lanes_of`'s
  allocation (template steps 432 to 456, program counters 864 to 912): the capacity check (`handle_error` above
  `isize`), `alloc(16 len)` unless the row is empty (`handle_error` when it fails) (`lo_ok`), the header at
  `sp + 0x1e8` (`hs_ok`), `reserve(len)`, which finds the room and moves nothing (`rs_ok`).

  ## Main definitions

  * `L1`, `L1b`, `L2`

  ## Main results

  * `lo_ok`, `hs_ok`, `rs_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidP
import Rv64mc.Proof.Runtime.ReserveT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After the allocation** (step 448): `A3`'s registers, the row's length `x23` below `2^59`, and either the row
    empty, capacity `x11 = 0` and the dangling pointer `x10 = 8`, or capacity `x23` and a block `x10` of `16 x23`
    bytes allocated in this iteration, aligned. -/
def L1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x25 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) ∧ R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X ∧ 16 * (R .x23).toNat < 2 ^ 63 ∧
    ((R .x23).toNat = 0 ∧ R .x11 = 0#64 ∧ R .x10 = 8#64 ∨
      R .x11 = R .x23 ∧ (env.next X0).toNat ≤ (R .x10).toNat ∧
        (R .x10).toNat + 16 * (R .x23).toNat ≤ (env.next X).toNat ∧ (R .x10).toNat % 8 = 0)

set_option rv_sym.heap true in
/-- **The allocation** (steps 432 to 447). -/
theorem lo_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 704 + needA ≤ need) (hnH : 704 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hok : ∀ R X, L1 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 896, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A3 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, X⟩ := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rintro R X ⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have ha8 : X.getMem (top + 18446744073709551080#64) = 9223372036854775800#64 := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]
    exact hD.2.2.2.2.2.2.2.1.lv.w.2.2.2.2.2.2.2.2.2.2.2.2
  have hR := And.intro h2 (And.intro h23 ha8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 h25)))))))
  clear hD hI h26 h22 h9 h18 h27 h25
  rv_symT hp stop [896] with [hL, hlim] using [hac, hhe]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25⟩ := hX.down
    have hlay := env.layout
    rw [ha8] at hc_1
    obtain ⟨e4, b4⟩ := Runtime.CloneT.shl_ok (s := 4) (by decide) hc_1
    simp only [show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl, Nat.reducePow] at b4 e4
  · have h0 : (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat = 0 := by
      rw [hc] at e4; simp only [BitVec.toNat_ofNat] at e4; omega
    refine hok _ _ ⟨rfl, h9, h18, h27, h25, rfl, h26, h22, hjw, hjg, hD, hI, ?_, .inl ⟨?_, rfl, rfl⟩⟩
    all_goals simp only [Tactic.rf]; omega
  · omega
  · have := hI.2.2.1
    refine hok _ _ ⟨rfl, h9, h18, h27, h25, rfl, h26, h22, hjw, hjg, hD,
      it_call hI hO0 hlim hret2_14 hret2_19 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha), ?_,
      .inr ⟨rfl, ?_, ?_, ?_⟩⟩
    all_goals simp only [Tactic.rf]
    all_goals omega

/-- **After `reserve`** (step 456): `A3`'s registers, the row's length below `2^59`, the header at `sp + 0x1e8` a
    vector of `E`s of capacity `x23` and length `0`, its buffer allocated in this iteration unless it has no
    capacity. -/
def L2 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    R .x9 = X0.getMem (top + 18446744073709550936#64) + BitVec.ofNat 64 (8 * j) ∧
    R .x18 = wp + BitVec.ofNat 64 (16 * j) ∧
    R .x27 = X0.getMem (top + 18446744073709551496#64) + BitVec.ofNat 64 (16 * j) ∧
    R .x25 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) ∧ R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) ∧
    R .x26 = vecPtr X0 (top + 18446744073709551344#64) ∧ R .x22 = vecLen X0 (top + 18446744073709551344#64) ∧
    j < nw ∧ j < (X0.getMem (top + 18446744073709551504#64)).toNat ∧ QD env ret top regs m lv j nw wp X0 ∧
    IT env ret top regs m X0 X ∧ 16 * (R .x23).toNat < 2 ^ 63 ∧
    VecT env X (top + 18446744073709551400#64) 16 ∧ vecCap X (top + 18446744073709551400#64) = R .x23 ∧
    vecLen X (top + 18446744073709551400#64) = 0#64 ∧
    (vecCap X (top + 18446744073709551400#64) = 0#64 ∨
      (env.next X0).toNat ≤ (vecPtr X (top + 18446744073709551400#64)).toNat)

/-- **Before `reserve`'s call** (step 454): `L2`, and its two arguments. -/
def L1b (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv j nw : Nat) (wp : Word)
    (X0 : MachineState) (R : Reg → Word) (X : MachineState) : Prop :=
  L2 env ret top regs m lv j nw wp X0 R X ∧ R .x10 = top + 18446744073709551400#64 ∧ R .x11 = R .x23

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- **The header** (steps 448 to 453) at `sp + 0x1e8`, the pointer also spilled at `sp + 0x8`. -/
theorem hs_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word}
    {X0 : MachineState}
    (hok : ∀ R X, L1b env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 908, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L1 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 896, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hcase⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := h2
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro h63 hcase))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 h63 hcase
  rv_symT hp stop [908] with [hlim]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, h63, hcase⟩ := hX.down
  have hlay := env.layout
  have I1 := it_st (c := 18446744073709551400#64) (v := R .x11) hI hO0 hlim (by decide) (by decide)
  have I2 := it_st (c := 18446744073709550920#64) (v := R .x10) I1 hO0 hlim (by decide) (by decide)
  have I3 := it_st (c := 18446744073709551408#64) (v := R .x10) I2 hO0 hlim (by decide) (by decide)
  have I4 := it_st (c := 18446744073709551416#64) (v := 0#64) I3 hO0 hlim (by decide) (by decide)
  gen_mem
  rw [hXe] at I4
  have hnx : env.next X = env.next M := by
    rw [← hXe]
    repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 X
  simp only [BitVec.reduceAdd] at cX pX lX
  have ec : X.getMem (top + 18446744073709551400#64) = R .x11 := by rw [← hXe]; rd
  have ep : X.getMem (top + 18446744073709551408#64) = R .x10 := by rw [← hXe]; rd
  have el : X.getMem (top + 18446744073709551416#64) = 0#64 := by rw [← hXe]; rd
  have h11 : R .x11 = R .x23 := by
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    · exact h1
  refine hok _ _ ⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, I4, h63, ?_, by rw [cX, ec, h11]; rfl,
    by rw [lX, el], ?_⟩, rfl, rfl⟩
  · refine hdr_vecT hlim hW.top_le (by tn) (by tn) (by tn) ?_ (by rw [cX, ec, h11]; omega)
      (by rw [cX, lX, el]; simp)
    rw [cX, pX, ec, ep]
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, hlo, hhi, hal⟩
    · exact .inl (by rw [h1]; rfl)
    · refine .inr ⟨by have := hW.next_ge; have := hI.2.1; omega, ?_, hal⟩
      unfold Env.Live; rw [hnx, h1]; have := hI.2.2.1; omega
  · rw [cX, pX, ec, ep]
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h1, hlo, -⟩
    · exact .inl h1
    · exact .inr hlo

set_option rv_sym.heap true in
/-- **`reserve(len)`** (steps 454, 455) of the header at `sp + 0x1e8`. -/
theorem rs_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 704 + needR ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv j nw : Nat} {wp : Word} {X0 : MachineState}
    (hok : ∀ R X, L2 env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 912, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, L1b env ret top regs m lv j nw wp X0 R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 908, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩, h10, h11⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h10 h11)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro h63 (And.intro hcap (And.intro hlen hfr))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 h63 hcap hlen hfr
  rv_symT hp stop [912] with [hL, hlim] using [hres]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, h63, hcap, hlen, hfr⟩ := hX.down
    have hlay := env.layout
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hV.2.2
  obtain ⟨c1, p1⟩ := hret1_17 (by rw [hcap, hlen]; simp)
  refine hok _ _ ⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD,
    it_call hI hO0 hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl ?_) keep1_1, h63,
    ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩, c1.trans hcap, hret1_16.trans hlen,
    by rw [c1, p1]; exact hfr⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Runtime.GrowOne.rvCapAt_eq,
    Runtime.GrowOne.rvPtrAt_eq] at ha
  rcases ha with rfl | rfl
  · rw [e400]; unfold QW; omega
  · rw [BitVec.toNat_add, e400]; simp only [BitVec.toNat_ofNat]; unfold QW; omega

end Rv64mc.Proof.Whir.VerifyWhirT
