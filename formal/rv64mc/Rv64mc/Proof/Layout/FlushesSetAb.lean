/-
  Rv64mc.Proof.Layout.FlushesSetAb

  `flushes_set` (function 189) keeps a lower bound on its value's regions: `FlushesSetF`'s functional contract with
  the `Flushes` at `sret` holding `Model.flushesSetRust` at `NEXT` at the entry (`FlushesAbove.FlushesAb`). The run
  is `FlushesSetF`'s, with the callees that change the `Flushes` taken at that bound: `state_step` (`StateStepAb`,
  at `NEXT` at its call, no lower), `bytecode` (`BytecodeAb`) and `memory_cols` (`MemoryColsAb`). The value is
  carried as `FlushesAbove.FlAb` from `state_step` to `bytecode`, with `FlushesBuildAb`'s `fl_call`, `cpb_valsN`,
  `fl_keepP`, `mc_preN` and `fin_flushesN` in place of `FlushesBuildF`'s; the operands reach the `Flushes` only
  through `bytecode`'s copy, so need no bound.

  ## Main definitions

  * `PostN`, `SpecN`, `SSPreN`, `SSPostN`

  ## Main results

  * `ss_specN`, `ent_flushesN`, `p84N`, `p44N`, `p19N`, `totalN`
-/

import Rv64mc.Proof.Layout.FlushesSetF
import Rv64mc.Proof.Layout.FlushesBuildAb
import Rv64mc.Proof.Layout.StateStepAb

namespace Rv64mc.Proof.Layout.FlushesSetAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.FlushesInBuild (keep_call)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi self_nat fstep cpo fin_ok cpb fnat cpb_ok pstep Above
  Above.mono ent ent_ok alloc_step)
open Rv64mc.Gen.Verifier.Layout.FlushesSet (Link tmpl d_c16_fd223b85_words)
open Rv64mc.Proof.Layout.FlushesBuildF (fv_call)
open Rv64mc.Proof.Layout.FlushesBuildAb (fl_keepP fl_call BCPreN BCPostN bc_specN cpb_valsN MCPreN MCPostN mc_specN
  mcPostN_elim mc_preN fin_flushesN)
open Rv64mc.Proof.Layout.FlushesSetF (z ops fl0 fl1 addr SetVals fl_eq)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The postcondition at the entry's `NEXT`**: `FlushesSetF.PostF`, `sret` holding `Model.flushesSetRust` at
    `NEXT` at the entry. -/
def PostN (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FlushesSetF.PostF env regs m r' m' ∧ FlushesAb env (env.next m).toNat m' (regs .x10) Model.flushesSetRust

/-- **`flushes_set`'s functional total contract at its entry's `NEXT`.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostN env) OutT AbortStop

/-! ## `memory_cols` and the return -/

set_option rv_sym.heap true in
/-- **From label 84** (pc 169), at a bound: `FlushesSetF.p84F`, `self` holding `fl1` at the entry's `NEXT`. -/
theorem p84N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 176 + needM ≤ need)
    (hcw : inWindow (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) 16 = true)
    (hca : (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat % 8 = 0)
    (hdw : DataRef.Words env L.d_c16_fd223b85 d_c16_fd223b85_words)
    (hck : env.heapEnd.toNat ≤ (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat ∧
      (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPreN env (env.next m).toNat fl1 addr 5 d_c16_fd223b85_words)
      (MCPostN env (env.next m).toNat fl1 addr d_c16_fd223b85_words) PairT.OutT AbortStop)
    (hk : ∀ r' m', HoldsT.post env (PostN env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF hD hv hA
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hN0 : (env.next m).toNat ≤ (env.next M).toNat := by have := hF.2.2.1; have := hF.2.2.2; omega
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) fl1 := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr := fun _ => hA
  replace hN0 : True → (env.next m).toNat ≤ (env.next M).toNat := fun _ => hN0
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have hc := inWindow_iff.1 hcw
    refine mc_preN ?_ hdw (by simp only [d_c16_fd223b85_words, List.length_cons, List.length_nil]; omega)
      (by simp only [d_c16_fd223b85_words, List.length_cons, List.length_nil]; omega) (hM trivial).2.2.1 (hv trivial)
      (hN0 trivial) (hA trivial) rfl rfl rfl rfl rfl
    rw [show MemoryColsT.PreT env = FlushesSetT.MCPre env from by unfold FlushesSetT.MCPre; rfl]
    exact FlushesSetT.mc_pre hW h16 hlim (hF trivial) (hD trivial) hcw hca rfl rfl rfl rfl rfl
  all_goals
    obtain ⟨hv1, hP1, hg1⟩ := mcPostN_elim hret1_16
    obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 M1 F1
    have hvo : FlushesAb env (env.next m).toNat (cpo m1 (regs .x10) top) (regs .x10) Model.flushesSetRust := by
      rw [← fl_eq]; exact fin_flushesN hW hlim hpre h2 M1 F1 hv1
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
/-- **From label 44** (pc 89), at a bound: `FlushesSetF.p44F`, `self` holding `fl0` at the entry's `NEXT`
    (`FlAb`), `bytecode` taken at that bound, then `p84N`. -/
theorem p44N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 176 + needB ≤ need) (hnP : 176 + needP ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreN env (env.next m).toNat fl0 ops)
      (BCPostN env (env.next m).toNat fl0 ops) PairT.OutT AbortStop)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h84 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551448#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩) :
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
      FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat →
      SetVals env M (R .x9) top lo →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N lo r2 r8 hH hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4 hfl hlo hV
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hN0 : (env.next m).toNat ≤ (env.next M).toNat := by have := hF.2.2.1; have := hF.2.2.2; omega
  obtain ⟨M1, F1, BC⟩ := cpb_ok hW h16 hlim hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have BCF := cpb_valsN hW hlim hM hF b1 b3 hlo hfl hN0 hV BC
  clear BC hfl hV f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  replace M1 : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (cpb M (R .x9) top) := fun _ => M1
  replace F1 : True → FInv env m (top + 18446744073709551448#64) N (cpb M (R .x9) top) := fun _ => F1
  replace BCF : True → ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 →
      R' .x10 = top + 18446744073709551448#64 → R' .x13 = top + 18446744073709551544#64 →
      BCPreN env (env.next m).toNat fl0 ops R' (cpb M (R .x9) top) := fun _ => BCF
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  clear hN0
  rv_introT r2
  rv_symT hp stop [169] with [hL, hnB, hnP] using [hbc, hprod]
  · exact (M1 trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact BCF trivial _ rfl rfl rfl
  · unfold BCPostN BytecodeAb.PostN BytecodeF.PostF at hret1_16
    obtain ⟨⟨hPT, -⟩, hv1⟩ := hret1_16
    have hv1' : FlushesAb env (env.next m).toNat m1 (top + 18446744073709551448#64) fl1 := hv1
    obtain ⟨M2, F2⟩ := fstep hW hlim (M1 trivial) (F1 trivial) hret1_14 rfl hret1_17 hret1_15 hPT.1.1 hPT.2
    have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
    obtain ⟨M3, F3, D3, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M2 F2
      (.inl ⟨by rw [t48]; omega, by rw [t48]; omega⟩) (by rw [t48]; omega) hret2_14 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F2.1 hv1'
    have hA : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addr := formIn_lo hret2_16 (by simp)
    obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
    exact h84 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M3 F3 D3 hv2 hA

set_option rv_sym.heap true in
/-- **From label 19** (pc 39), at a bound: `FlushesSetF.p19F`, `self` holding `fl0` at the entry's `NEXT` (`FlAb`,
    kept by `fl_call`), then `p44N`. -/
theorem p19N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (h44 : ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat →
      SetVals env M (R .x9) top lo →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 39, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3 hfl
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hFN := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hfl : True → FlAb env (env.next m).toNat N M (top + 18446744073709551448#64) fl0 := fun _ => hfl
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [89] with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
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
  refine h44 _ _ _ (env.next M) rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M5 F5 ?_ ?_ ?_ G0 G1 G2 G3
    G4 ?_ ?_ ?_ ?_ ?_ fl5' ?_ ?_
  all_goals rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega), by omega, ⟨V0, V1, V2, V3, V4⟩]

/-! ## The entry and `state_step` -/

/-- `state_step`'s precondition at a bound at `{}` and its total one, sealed so that the executor leaves them as one
    goal. -/
@[irreducible] def SSPreN (env : Env) (N : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateStepAb.PreN env N {} regs m ∧ StateStepT.PreT env regs m

/-- `state_step`'s postcondition at a bound at `{}` and its footprint one, sealed so that the executor keeps them as
    one hypothesis. -/
@[irreducible] def SSPostN (env : Env) (N : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  StateStepAb.PostN env N {} regs m r' m' ∧ StateStepFootT.PostF env regs m r' m'

theorem ss_specN {p : Lprog (Op Reg) Reg} {i need : Nat} (h : StateStepAb.SpecN env p i need)
    (h' : StateStepFootT.SpecF env p i need) (N : Nat) :
    HoldsT env p i need (SSPreN env N) (SSPostN env N) PairT.OutT AbortStop := by
  unfold SSPreN SSPostN; exact (h N {}).and_both h'

/-- **The entry's `Flushes::default()`** holds `{}` at a bound at most the call's `NEXT`, and `state_step`'s
    precondition at that bound. -/
theorem ent_flushesN {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat)
    (hSS : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      FlushesSetT.SSPre env R' (ent m top ret regs)) {N : Nat} (hN : N ≤ (env.next (ent m top ret regs)).toNat) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 → R' .x10 = top + 18446744073709551448#64 →
      SSPreN env N R' (ent m top ret regs) := by
  intro R' r2 r10
  have h := FlushesSetF.ent_flushes hW hlim hSS R' r2 r10
  unfold FlushesSetF.SSPreF StateStepF.PreF at h
  obtain ⟨⟨h0, hv⟩, h1⟩ := h
  unfold SSPreN StateStepAb.PreN
  exact ⟨⟨⟨h0, hv⟩, ⟨hv.1, hv.2.1, fun i hi => by simp at hi, fun i hi => by simp at hi⟩, hN⟩, h1⟩

set_option rv_sym.heap true in
/-- **`flushes_set` returns `Model.flushesSetRust` at its entry's `NEXT`**, total, with 176 bytes of stack beyond
    its callees'. -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : DataRef.InData env [(L.d_c16_fd223b85, d_c16_fd223b85_words)])
    (hck : env.heapEnd.toNat ≤ (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat ∧
      (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {need needS needA needC needB needP needM : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need)
    (hnP : 176 + needP ≤ need) (hnM : 176 + needM ≤ need)
    (hss : StateStepAb.SpecN env p L.stateStep.idx needS) (hssF : StateStepFootT.SpecF env p L.stateStep.idx needS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hbc : BytecodeAb.SpecN env p L.bytecode.idx needB) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hmc : MemoryColsAb.SpecN env p L.memoryCols.idx needM)
    (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecN env p i need := by
  have hss' : HoldsT env p L.stateStep.idx needS (fun r m => SSPreN env (env.next m).toNat r m)
      (fun r m r' m' => SSPostN env (env.next m).toNat r m r' m') PairT.OutT AbortStop :=
    fun Q ret top rest regs m hpre hstop hk =>
      ss_specN hss hssF (env.next m).toNat Q ret top rest regs m hpre hstop hk
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hdw := hd.words (List.mem_singleton_self _)
  rv_autoT hp stop [39] with [hL, hnS, hnA] using [hss', hal', hpanic]
  all_goals
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
    obtain ⟨M0, F0, SS⟩ := ent_ok (ret := ret) (regs := regs) hpre_10 hpre_9 hlim hpre_4 hpre_5
  · exact ent_flushesN hpre_10 hlim SS F0.2.2.2 _ rfl rfl
  · unfold SSPostN StateStepAb.PostN StateStepFootT.PostF at hret1_16
    obtain ⟨⟨-, hv⟩, ⟨hS1, -⟩, hg⟩ := hret1_16
    obtain ⟨M1, F1⟩ := fstep hpre_10 hlim M0 F0 hret1_14 rfl hret1_17 hret1_15 hS1 hg
    have fl1' := FlAb.of (env := env) (a := top + 18446744073709551448#64) hv F1.1.1 F1.1.2.1
    obtain ⟨M2, F2⟩ := alloc_step hpre_10 hpre_9 hlim M1 F1 hret2_14 hret2_19 hret2_15
    have fl2' : FlAb env (env.next m).toNat (env.next m1).toNat m2 (top + 18446744073709551448#64) fl0 := by
      have hlay := env.layout
      obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
      exact fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
        fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
    have hcw : inWindow (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) 16 = true ∧
        (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat % 8 = 0 := by
      have d0 := hpre_10.data_ok _ (hd _ (List.mem_singleton_self _) 0 (by simp [d_c16_fd223b85_words]))
      have d1 := hpre_10.data_ok _ (hd _ (List.mem_singleton_self _) 1 (by simp [d_c16_fd223b85_words]))
      simp only [Nat.mul_zero, BitVec.add_zero] at d0
      have hlt := inWindow_iff.1 d1.1
      have hl0 := inWindow_iff.1 d0.1
      have e8 : (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo + BitVec.ofNat 64 (8 * 1)).toNat =
          (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 8 := toNat_add_ofNat (by omega)
      rw [e8] at hlt
      exact ⟨inWindow_iff.2 (by omega), d0.2⟩
    have hmc' := mc_specN hmc hmcF (env.next m).toNat fl1 addr 5 d_c16_fd223b85_words
    have hbc' := bc_specN hbc (env.next m).toNat fl0 ops
    have h84 := p84N hp hL hnM hcw.1 hcw.2 hdw hck hmc' hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
    have h44 := p44N hp hL hnB hnP hprod hbc' hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h84
    refine p19N hp hL hnK hnC hconst hcol hstop hpre_3 hpre_10 hpre_9 hP hpre_2 h44 _ _ _ rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ M2 F2 hret2_16 hret2_17 ?_ fl2'
    rw [Tactic.rf_get_x10, ← hret2_18]; rfl

end Rv64mc.Proof.Layout.FlushesSetAb

/-- info: 'Rv64mc.Proof.Layout.FlushesSetAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesSetAb.totalN
