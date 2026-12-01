/-
  Rv64mc.Proof.Layout.FlushesJumpTailAb

  `FlushesJumpTailF` at the builder's entry `NEXT`: the second half of `flushes_jump` (function 191) with `self`
  holding its value at `N0 = NEXT` at the entry (`FlushesAbove.FlushesAb`, `FlAb`), `bytecode` and `memory_cols`
  taken by their contracts at a bound (`FlushesBuildAb`). The `Flushes` holding `fl` at `N0` before the block holds
  `tailV fl` at `N0` at `sret` (`PostVN`). The parts that never touch the value (`FlushesSetT`'s steps, `fl_keepP`,
  `fl_call`, `fv_call`, `FlushesSetF.SetVals`) are reused; the five parts are copied with their values at `N0`.

  ## Main definitions

  * `PostVN`

  ## Main results

  * `mc_preN1`, `p172N`, `p158N`, `p144N`, `p104N`, `p79N`
-/

import Rv64mc.Proof.Layout.FlushesJumpTailF
import Rv64mc.Proof.Layout.FlushesBuildAb

namespace Rv64mc.Proof.Layout.FlushesJumpTailAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi Above Above.mono fstep fin_ok pstep cpb_ok cpb fnat)
open Rv64mc.Proof.Layout.FlushesBuildF (fv_call)
open Rv64mc.Proof.Layout.FlushesBuildAb (fl_keepP fl_call BCPreN BCPostN cpb_valsN MCPreN MCPostN mcPostN_elim
  mc_preN fin_flushesN)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb)
open Rv64mc.Proof.Layout.FlushesSetF (ops z SetVals)
open Rv64mc.Proof.Layout.FlushesJumpTailT (mc_pre1 At prod48)
open Rv64mc.Proof.Layout.FlushesJumpTailF (bcV addrC addrD addrF mc1V mc2V tailV PostV Col1)
open Rv64mc.Gen.Verifier.Layout.FlushesJump (Link tmpl d_c8_f13ee6ed_words d_c8_23d7f42b_words d_c8_aae89fc0_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- `PostV`, `sret` holding `V` at `NEXT` at the entry. -/
def PostVN (env : Env) (V : Flushes) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PostV env V regs m r' m' ∧ FlushesAb env (env.next m).toNat m' (regs .x10) V

/-- **`memory_cols`' precondition at a bound** at a call with one static column. -/
theorem mc_preN1 {m M : MachineState} {top : Word} {R' : Reg → Word} {N N0 : Nat} {D : DataRef} {ws : List Word}
    {fl : Flushes} {addr : Form} {c : Nat}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hF : FInv env m (top + 18446744073709551448#64) N M) (hD : FormT env M (top + 18446744073709551568#64))
    (hC : Col1 env D ws) (hst : env.Static M) (hv : FlushesAb env N0 M (top + 18446744073709551448#64) fl)
    (hN0 : N0 ≤ (env.next M).toNat)
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr)
    (r2 : R' .x2 = top + 18446744073709551440#64) (r10 : R' .x10 = top + 18446744073709551448#64)
    (r11 : R' .x11 = top + 18446744073709551568#64) (r12 : (R' .x12).toNat = c) (r13 : R' .x13 = D.hi + D.lo)
    (r14 : R' .x14 = 1#64) : MCPreN env N0 fl addr c ws R' M := by
  obtain ⟨hcw, hca, hdw, hl, hc1, hc2⟩ := hC
  have hc := inWindow_iff.1 hcw
  have h0 := mc_pre1 hW h16 hlim hF hD hcw hca r2 r10 r11 r13 r14
  unfold FlushesSetT.MCPre at h0
  exact mc_preN h0 hdw (by rw [hl]; omega) ⟨hc1, by rw [hl]; omega⟩ hst hv hN0 hA r10 r11 r12 r13
    (by rw [r14, hl]; rfl)

set_option rv_sym.heap true in
/-- **From label 172** (pc 345), at the entry's `NEXT`: `FlushesJumpTailF.p172F`. -/
theorem p172N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 176 + needM ≤ need) {fl V : Flushes} (hV : tailV fl = V)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hmc : HoldsT env p L.memoryCols.idx needM
      (MCPreN env (env.next m).toNat (mc2V fl) addrF 10 d_c8_aae89fc0_words)
      (MCPostN env (env.next m).toNat (mc2V fl) addrF d_c8_aae89fc0_words) PairT.OutT AbortStop)
    (hC : Col1 env L.d_c8_aae89fc0 d_c8_aae89fc0_words)
    (hk : ∀ r' m', HoldsT.post env (PostVN env V) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N, At env top ret regs m R M N →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (mc2V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrF →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 345, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA0 hv hA
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA0
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hN0 : (env.next m).toNat ≤ (env.next M).toNat := hF.2.2.1.trans hF.2.2.2
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (mc2V fl) := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrF := fun _ => hA
  replace hN0 : True → (env.next m).toNat ≤ (env.next M).toNat := fun _ => hN0
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_preN1 hW h16 hlim (hF trivial) (hD trivial) hC (hM trivial).2.2.1 (hv trivial) (hN0 trivial)
      (hA trivial) rfl rfl rfl rfl rfl rfl
  all_goals
    obtain ⟨hv1, hP1, hg1⟩ := mcPostN_elim hret1_16
    obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 M1 F1
    have hvo : FlushesAb env (env.next m).toNat (FlushesSetT.cpo m1 (regs .x10) top) (regs .x10) V := by
      rw [← hV]; exact fin_flushesN hW hlim hpre h2 M1 F1 hv1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, ⟨hPo _, hvo.toIn⟩, hvo⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact k18
    · rw [Tactic.rf_get_x19]; exact k19
    · rw [Tactic.rf_get_x20]; exact k20
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_17]; exact (hM trivial).2.1

set_option rv_sym.heap true in
/-- **From label 158** (pc 317), at the entry's `NEXT`: `FlushesJumpTailF.p158F`. -/
theorem p158N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 176 + needM ≤ need) (hnP : 176 + needP ≤ need) {fl : Flushes}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hmc : HoldsT env p L.memoryCols.idx needM
      (MCPreN env (env.next m).toNat (mc1V fl) addrD 9 d_c8_23d7f42b_words)
      (MCPostN env (env.next m).toNat (mc1V fl) addrD d_c8_23d7f42b_words) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP) (hC : Col1 env L.d_c8_23d7f42b d_c8_23d7f42b_words)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h345 : ∀ R M N, At env top ret regs m R M N →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (mc2V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrF →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 345, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, At env top ret regs m R M N →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (mc1V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrD →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 317, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA0 hv hA
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA0
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hN0 : (env.next m).toNat ≤ (env.next M).toNat := hF.2.2.1.trans hF.2.2.2
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (mc1V fl) := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrD := fun _ => hA
  replace hN0 : True → (env.next m).toNat ≤ (env.next M).toNat := fun _ => hN0
  rv_introT r2
  rv_symT hp stop [345] with [hL, hnM, hnP] using [hmc, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_preN1 hW h16 hlim (hF trivial) (hD trivial) hC (hM trivial).2.2.1 (hv trivial) (hN0 trivial)
      (hA trivial) rfl rfl rfl rfl rfl rfl
  obtain ⟨hv1, hP1, hg1⟩ := mcPostN_elim hret1_16
  have hv1' : FlushesAb env (env.next m).toNat m1 (top + 18446744073709551448#64) (mc2V fl) := hv1
  obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
  obtain ⟨M2, F2, D2⟩ := prod48 hW h16 hlim M1 F1 hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
  have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F1.1 hv1'
  have hA2 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addrF := formIn_lo hret2_16 (by simp)
  exact h345 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M2, F2, D2⟩ hv2 hA2

set_option rv_sym.heap true in
/-- **From label 144** (pc 289), at the entry's `NEXT`: `FlushesJumpTailF.p144F`. -/
theorem p144N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 176 + needM ≤ need) (hnP : 176 + needP ≤ need) {fl : Flushes}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hmc : HoldsT env p L.memoryCols.idx needM
      (MCPreN env (env.next m).toNat (bcV fl) addrC 8 d_c8_f13ee6ed_words)
      (MCPostN env (env.next m).toNat (bcV fl) addrC d_c8_f13ee6ed_words) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP) (hC : Col1 env L.d_c8_f13ee6ed d_c8_f13ee6ed_words)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h317 : ∀ R M N, At env top ret regs m R M N →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (mc1V fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrD →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 317, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, At env top ret regs m R M N →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (bcV fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrC →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 289, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N hA0 hv hA
  obtain ⟨r2, r8, hH, hM, hF, hD⟩ := hA0
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hN0 : (env.next m).toNat ≤ (env.next M).toNat := hF.2.2.1.trans hF.2.2.2
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (bcV fl) := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrC := fun _ => hA
  replace hN0 : True → (env.next m).toNat ≤ (env.next M).toNat := fun _ => hN0
  rv_introT r2
  rv_symT hp stop [317] with [hL, hnM, hnP] using [hmc, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact mc_preN1 hW h16 hlim (hF trivial) (hD trivial) hC (hM trivial).2.2.1 (hv trivial) (hN0 trivial)
      (hA trivial) rfl rfl rfl rfl rfl rfl
  obtain ⟨hv1, hP1, hg1⟩ := mcPostN_elim hret1_16
  have hv1' : FlushesAb env (env.next m).toNat m1 (top + 18446744073709551448#64) (mc1V fl) := hv1
  obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
  obtain ⟨M2, F2, D2⟩ := prod48 hW h16 hlim M1 F1 hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
  have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F1.1 hv1'
  have hA2 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addrD := formIn_lo hret2_16 (by simp)
  exact h317 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M2, F2, D2⟩ hv2 hA2

set_option rv_sym.heap true in
/-- **From label 104** (pc 209), at the entry's `NEXT`: `FlushesJumpTailF.p104F`, `self` holding `fl` at `N0` as of
    `NEXT = N`. -/
theorem p104N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 176 + needB ≤ need) (hnP : 176 + needP ≤ need) {fl : Flushes}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreN env (env.next m).toNat fl ops)
      (BCPostN env (env.next m).toNat fl ops) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h289 : ∀ R M N, At env top ret regs m R M N →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) (bcV fl) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addrC →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 289, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl → (R .x9).toNat + 120 ≤ lo.toNat →
      SetVals env M (R .x9) top lo →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 209, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N lo r2 r8 hH hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4 hfl hlo hV
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨M1, F1, BC⟩ := cpb_ok hW h16 hlim hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have BCF := cpb_valsN hW hlim hM hF b1 b3 hlo hfl (hF.2.2.1.trans hF.2.2.2) hV BC
  clear BC hfl hV f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  replace M1 : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (cpb M (R .x9) top) := fun _ => M1
  replace F1 : True → FInv env m (top + 18446744073709551448#64) N (cpb M (R .x9) top) := fun _ => F1
  replace BCF : True → ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 →
      R' .x10 = top + 18446744073709551448#64 → R' .x13 = top + 18446744073709551544#64 →
      BCPreN env (env.next m).toNat fl ops R' (cpb M (R .x9) top) := fun _ => BCF
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  rv_introT r2
  rv_symT hp stop [289] with [hL, hnB, hnP] using [hbc, hprod]
  · exact (M1 trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact BCF trivial _ rfl rfl rfl
  · unfold BCPostN BytecodeAb.PostN BytecodeF.PostF at hret1_16
    obtain ⟨⟨hPT, -⟩, hv1⟩ := hret1_16
    have hv1' : FlushesAb env (env.next m).toNat m1 (top + 18446744073709551448#64) (bcV fl) := hv1
    obtain ⟨M2, F2⟩ := fstep hW hlim (M1 trivial) (F1 trivial) hret1_14 rfl hret1_17 hret1_15 hPT.1.1 hPT.2
    have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
    obtain ⟨M3, F3, D3, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M2 F2
      (.inl ⟨by rw [t48]; omega, by rw [t48]; omega⟩) (by rw [t48]; omega) hret2_14 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F2.1 hv1'
    have hA : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addrC := formIn_lo hret2_16 (by simp)
    obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
    exact h289 _ _ _ ⟨rfl, r8, ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩, M3, F3, D3⟩ hv2 hA

set_option rv_sym.heap true in
/-- **From label 79** (pc 159), at the entry's `NEXT`: `FlushesJumpTailF.p79F`, `self` holding `fl` at `N0` as of
    `NEXT = N` (`fl_call`). -/
theorem p79N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) {fl : Flushes}
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h209 : ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl → (R .x9).toNat + 120 ≤ lo.toNat →
      SetVals env M (R .x9) top lo →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 209, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 159, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3 hfl
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hFN := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hfl : True → FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl := fun _ => hfl
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [209] with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have := b3 trivial; simp only [Layouts.Form.byteSize]; omega
  obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
  have b3 := b3 trivial
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n3 := hret3_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  obtain ⟨M1, F1, G0, A0, -⟩ := pstep (d := R .x10) hW h16 hlim (hM trivial) (hF trivial) (.inr ⟨b1, by omega⟩) b2
    hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
  obtain ⟨M2, F2, G1, A1, K2⟩ := pstep (d := top + 18446744073709551496#64) hW h16 hlim M1 F1
    (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  obtain ⟨G0, A0⟩ := K2 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨M3, F3, G2, A2, K3⟩ := pstep (d := top + 18446744073709551520#64) hW h16 hlim M2 F2
    (.inl ⟨by omega, by omega⟩) (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 hret3_19
  obtain ⟨G0, A0⟩ := K3 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K3 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨M4, F4, G3, A3, K4⟩ := pstep (d := top + 18446744073709551544#64) hW h16 hlim M3 F3
    (.inl ⟨by omega, by omega⟩) (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_19
  obtain ⟨G0, A0⟩ := K4 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K4 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K4 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨M5, F5, G4, A4, K5⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M4 F4
    (.inl ⟨by omega, by omega⟩) (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩ hret5_15 hret5_19
  obtain ⟨G0, A0⟩ := K5 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K5 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K5 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨G3, A3⟩ := K5 _ _ (by omega) G3 A3 (by omega) (.inl (by omega))
  have fl1' := fl_call (d := R .x10) hlim hret1_14 rfl (.inr ⟨b1, by omega⟩) hFN (hfl trivial)
  have fl2' := fl_call (d := top + 18446744073709551496#64) hlim hret2_14 rfl (.inl (by omega)) (by omega) fl1'
  have fl3' := fl_call (d := top + 18446744073709551520#64) hlim hret3_14 rfl (.inl (by omega)) (by omega) fl2'
  have fl4' := fl_call (d := top + 18446744073709551544#64) hlim hret4_14 rfl (.inl (by omega)) (by omega) fl3'
  have fl5' := fl_call (d := top + 18446744073709551568#64) hlim hret5_14 rfl (.inl (by omega)) (by omega) fl4'
  have V0 : FormIn (env.next M) (env.next m1) m1 (R .x10) (Model.colRust 2 0) := hret1_16
  have V1 : FormIn (env.next M) (env.next m2) m2 (top + 18446744073709551496#64) (Model.colRust 3 0) :=
    formIn_lo hret2_16 n1
  have V2 : FormIn (env.next M) (env.next m3) m3 (top + 18446744073709551520#64) (Model.colRust 4 0) :=
    formIn_lo hret3_16 (by omega)
  have V3 : FormIn (env.next M) (env.next m4) m4 (top + 18446744073709551544#64) (Model.constantRust z) :=
    formIn_lo hret4_16 (by omega)
  have V4 : FormIn (env.next M) (env.next m5) m5 (top + 18446744073709551568#64) (Model.constantRust z) :=
    formIn_lo hret5_16 (by omega)
  have V0 := fv_call (d := top + 18446744073709551496#64) hlim htl hret2_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega) (.inr (by omega)) V0
  have V1 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V2 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V2 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V3 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V3
  refine h209 _ _ _ (env.next M) rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M5 F5 ?_ ?_ ?_ G0 G1 G2 G3
    G4 ?_ ?_ ?_ ?_ ?_ fl5' ?_ ?_
  all_goals rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega), by omega, ⟨V0, V1, V2, V3, V4⟩]

end Rv64mc.Proof.Layout.FlushesJumpTailAb

/-- info: 'Rv64mc.Proof.Layout.FlushesJumpTailAb.p79N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesJumpTailAb.p79N
