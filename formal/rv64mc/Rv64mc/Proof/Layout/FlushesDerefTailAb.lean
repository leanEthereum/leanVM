/-
  Rv64mc.Proof.Layout.FlushesDerefTailAb

  `FlushesDerefTailF` at a bound: the parts of `flushes_deref` (function 190) after `alloc`, with the `Flushes`'
  value carried at the entry's `NEXT` (`FlushesAbove.FlushesAb`, `FlAb`) and `bytecode`, `memory_cols` and `memory`
  taken by their contracts at a bound (`BytecodeAb`, `MemoryColsAb`, `MemoryAb`). The values (`fl0` to `fl3`,
  `ops`, `OpVals`, `fl_eq`) are `FlushesDerefTailF`'s.

  ## Main results

  * `p193N`, `p181N`, `p167N`, `p128N`, `p103N`
-/

import Rv64mc.Proof.Layout.FlushesDerefTailF
import Rv64mc.Proof.Layout.FlushesDerefValsAb

namespace Rv64mc.Proof.Layout.FlushesDerefTailAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.FlushesSetT (Above Above.mono BCPre)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb)
open Rv64mc.Proof.Layout.FlushesBuildAb (BCPreN BCPostN MCPreN MCPostN mcPostN_elim mc_preN)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT PostT OutT cs Hi Sums fstep pstep fin_ok mem_pre)
open Rv64mc.Proof.Layout.FlushesDerefTailT (At cpb cpb_ok)
open Rv64mc.Proof.Layout.FlushesDerefVals (SV tout fv_call sv_fl sv_b DVals5)
open Rv64mc.Proof.Layout.FlushesDerefValsAb (fl_callN fl_keepPN cpb_valsN MPreN MPostN mPostN_elim mem_preN
  fin_flushesN)
open Rv64mc.Proof.Layout.FlushesDerefTailF (fs1 fs2 s0 s1 fl0 ops fl1 fl2 fl3 fl_eq OpVals)
open Rv64mc.Gen.Verifier.Layout.FlushesDeref (Link tmpl d_c8_aae89fc0_words d_c16_5ec0616d_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## `memory_cols` over `V3` and the return -/

set_option rv_sym.heap true in
/-- **From label 193** (pc 387): `memory_cols` over the two static columns, the copy to `sret`, the return, with
    `self` holding `fl3` and the product at `top - 192` holding `prod(FP, O3, 0)`. -/
theorem p193N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 480 + needM ≤ need)
    (hmc : ∀ N, HoldsT env p L.memoryCols.idx needM
      (MCPreN env N fl3 (Model.prodRust 1 4 0) 12 d_c16_5ec0616d_words)
      (MCPostN env N fl3 (Model.prodRust 1 4 0) d_c16_5ec0616d_words) PairT.OutT AbortStop)
    (hcw : inWindow (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo) 16 = true)
    (hca : (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat % 8 = 0)
    (hdw : DataRef.Words env L.d_c16_5ec0616d d_c16_5ec0616d_words)
    (hck : env.heapEnd.toNat ≤ (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat ∧
      (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => (PostT env regs m r' m' ∧
      FlushesIn env m' (regs .x10) Model.flushesDerefRust) ∧
      FlushesAb env (env.next m).toNat m' (regs .x10) Model.flushesDerefRust) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M N m0, (env.next m).toNat ≤ (env.next m0).toNat → R .x2 = top + 18446744073709551136#64 →
      R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FInv env m0 (top + 18446744073709551184#64) N M → Sums env top (env.next m0).toNat M →
      FormT env M (top + 18446744073709551424#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl3 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 1 4 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 387, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 hm0 r2 r8 hH hM hF hS hD hv hA
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k21, k22, k23, k24, k25, k26, k27⟩ := hH
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  replace hD : True → FormT env M (top + 18446744073709551424#64) := fun _ => hD
  replace hv : True → FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl3 := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 1 4 0) :=
    fun _ => hA
  replace hmc := hmc (env.next m).toNat
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have hc := inWindow_iff.1 hcw
    refine mc_preN ?_ hdw (by simp only [d_c16_5ec0616d_words, List.length_cons, List.length_nil]; omega)
      (by simp only [d_c16_5ec0616d_words, List.length_cons, List.length_nil]; omega)
      (hM trivial).2.2.1 (hv trivial) (by have := (hF trivial).2.2; omega) (hA trivial) rfl rfl rfl rfl rfl
    rw [show MemoryColsT.PreT env = FlushesSetT.MCPre env from by unfold FlushesSetT.MCPre; rfl]
    exact FlushesDerefBaseT.mc_pre (w := 2#64) hWM h16 hlim (hF trivial) (hD trivial) (by decide)
      (by simpa using hcw) hca rfl rfl rfl rfl rfl
  all_goals
    obtain ⟨hv1, hP1, hg1⟩ := mcPostN_elim hret1_16
    obtain ⟨M1, F1, -⟩ := fstep hW hlim hm0 (hM trivial) (hF trivial) (hS trivial) hret1_14 rfl hret1_17 hret1_15
      hP1 hg1
    obtain ⟨-, -, -, t1, t2, t3, t4, t5, t6, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 hm0 M1 F1
    have hvo : FlushesAb env (env.next m).toNat (FlushesDerefBaseT.cpo m1 (regs .x10) top) (regs .x10)
        Model.flushesDerefRust := by
      rw [← fl_eq]; exact fin_flushesN hW hlim hpre h2 M1 F1 hv1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, ⟨hPo _, hvo.toIn⟩, hvo⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_17]; exact (hM trivial).2.1

/-! ## `memory` and the first `memory_cols` -/

set_option rv_sym.heap true in
/-- **From label 181** (pc 363): `memory` over the two sums, `prod` into `top - 192`, then `p193N`. -/
theorem p181N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 480 + needM ≤ need) (hnP : 480 + needP ≤ need)
    (hmem : ∀ N, HoldsT env p L.memory.idx needM (MPreN env N fl2 (Model.prodRust 7 3 0) 11 [s0, s1])
      (MPostN env N fl2 (Model.prodRust 7 3 0) [s0, s1]) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h193 : ∀ R M N m0, (env.next m).toNat ≤ (env.next m0).toNat → R .x2 = top + 18446744073709551136#64 →
      R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FInv env m0 (top + 18446744073709551184#64) N M → Sums env top (env.next m0).toNat M →
      FormT env M (top + 18446744073709551424#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl3 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 1 4 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 387, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl2 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 7 3 0) →
      SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 363, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 ⟨hm0, r2, r8, hH, hM, hF, hS⟩ hD hv hA hV
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have htl := hW.top_le
  have hn : (env.next m0).toNat ≤ (env.next M).toNat := by have := hF.2.2; omega
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  replace hD : True → FormT env M (top + 18446744073709551424#64) := fun _ => hD
  replace hv : True → FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl2 := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 7 3 0) :=
    fun _ => hA
  replace hV : True → SV top (env.next m0) M s0 s1 := fun _ => hV
  replace hmem := hmem (env.next m).toNat
  rv_introT r2
  rv_symT hp stop [387] with [hL, hnM, hnP] using [hmem, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · refine mem_preN (by omega) htl ?_ (hv trivial) (by omega) (hA trivial) (hV trivial) hn rfl rfl rfl rfl
    rw [show MemoryT.PreT env = FlushesArithPartsT.MPre env from by unfold FlushesArithPartsT.MPre; rfl]
    exact mem_pre hWM h16 hlim (hF trivial) (hS trivial) (hD trivial) rfl rfl rfl rfl
  · obtain ⟨hv1, hP1, hg1⟩ := mPostN_elim hret1_16
    obtain ⟨M2, F2, S2⟩ := fstep hW hlim hm0 (hM trivial) (hF trivial) (hS trivial) hret1_14 rfl hret1_17 hret1_15
      hP1 hg1
    have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
    obtain ⟨M3, F3, S3, D3, -, -⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M2 F2 S2
      (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    have hv2 := fl_keepPN (d := top + 18446744073709551424#64) hlim hret2_14 rfl (by omega) F2.1 hv1
    exact h193 _ _ _ _ hm0 rfl r8 hH M3 F3 S3 D3 hv2 (formIn_lo hret2_16 (by simp))

set_option rv_sym.heap true in
/-- **From label 167** (pc 335): `memory_cols` over one static column, `prod` into `top - 192`, then `p181N`. -/
theorem p167N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needP : Nat} (hnM : 480 + needM ≤ need) (hnP : 480 + needP ≤ need)
    (hmc : ∀ N, HoldsT env p L.memoryCols.idx needM
      (MCPreN env N fl1 (Model.prodRust 1 2 0) 10 d_c8_aae89fc0_words)
      (MCPostN env N fl1 (Model.prodRust 1 2 0) d_c8_aae89fc0_words) PairT.OutT AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hcw : inWindow (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) 8 = true)
    (hca : (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat % 8 = 0)
    (hdw : DataRef.Words env L.d_c8_aae89fc0 d_c8_aae89fc0_words)
    (hck : env.heapEnd.toNat ≤ (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat + 8 ≤ env.nextAddr.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h181 : ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl2 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 7 3 0) →
      SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 363, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 1 2 0) →
      SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 335, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 ⟨hm0, r2, r8, hH, hM, hF, hS⟩ hD hv hA hV
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have htl := hW.top_le
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  replace hD : True → FormT env M (top + 18446744073709551424#64) := fun _ => hD
  replace hv : True → FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl1 := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 1 2 0) :=
    fun _ => hA
  replace hV : True → SV top (env.next m0) M s0 s1 := fun _ => hV
  replace hmc := hmc (env.next m).toNat
  rv_introT r2
  rv_symT hp stop [363] with [hL, hnM, hnP] using [hmc, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have hc := inWindow_iff.1 hcw
    refine mc_preN ?_ hdw (by simp only [d_c8_aae89fc0_words, List.length_cons, List.length_nil]; omega)
      (by simp only [d_c8_aae89fc0_words, List.length_cons, List.length_nil]; omega)
      (hM trivial).2.2.1 (hv trivial) (by have := (hF trivial).2.2; omega) (hA trivial) rfl rfl rfl rfl rfl
    rw [show MemoryColsT.PreT env = FlushesSetT.MCPre env from by unfold FlushesSetT.MCPre; rfl]
    exact FlushesDerefBaseT.mc_pre (w := 1#64) hWM h16 hlim (hF trivial) (hD trivial) (by decide)
      (by simpa using hcw) hca rfl rfl rfl rfl rfl
  · obtain ⟨hv1, hP1, hg1⟩ := mcPostN_elim hret1_16
    have hV1 := sv_fl hlim (hM trivial).1.2.1 hret1_14 rfl (hF trivial) (hV trivial)
    obtain ⟨M2, F2, S2⟩ := fstep hW hlim hm0 (hM trivial) (hF trivial) (hS trivial) hret1_14 rfl hret1_17 hret1_15
      hP1 hg1
    have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
    have hn2 : (env.next m0).toNat ≤ (env.next m1).toNat := by have := F2.2.2; omega
    obtain ⟨M3, F3, S3, D3, -, -⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M2 F2 S2
      (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    have hv2 := fl_keepPN (d := top + 18446744073709551424#64) hlim hret2_14 rfl (by omega) F2.1 hv1
    have hV2 := sv_b (d := top + 18446744073709551424#64) hlim hn2 hret2_14 rfl (.inl (by omega)) hV1
    exact h181 _ _ _ _ ⟨hm0, rfl, r8, hH, M3, F3, S3⟩ D3 hv2 (formIn_lo hret2_16 (by simp)) hV2

/-! ## The block, `bytecode` and the five operands -/

set_option rv_sym.heap true in
/-- **From label 128** (pc 257): the five operands copied into the block (`cpb_vals`), `bytecode`, `prod` into
    `top - 192`, then `p167N`. -/
theorem p128N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 480 + needB ≤ need) (hnP : 480 + needP ≤ need)
    (hbc : ∀ N, HoldsT env p L.bytecode.idx needB (BCPreN env N fl0 ops) (BCPostN env N fl0 ops) PairT.OutT
      AbortStop)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h167 : ∀ R M N m0, At env top ret regs m m0 N R M → FormT env M (top + 18446744073709551424#64) →
      FlushesAb env (env.next m).toNat M (top + 18446744073709551184#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) (Model.prodRust 1 2 0) →
      SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 335, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0 lo, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551352#64) →
      FormT env M (top + 18446744073709551376#64) → FormT env M (top + 18446744073709551400#64) →
      FormT env M (top + 18446744073709551424#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551352#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551376#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551400#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551424#64) ((R .x9).toNat + 120) →
      FlAb env (env.next m).toNat N M (top + 18446744073709551184#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat →
      OpVals env M (R .x9) top lo → SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 257, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 lo ⟨hm0, r2, r8, hH, hM, hF, hS⟩ r18 b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4 hfl hlo hVo hV
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := hF.2.2.1; have := hM.1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  have hB120 : (R .x9).toNat + 120 < 2 ^ 64 := by omega
  obtain ⟨-, -, -, -, -, -, t216, -, -, t192, -, -⟩ := FlushesDerefTailT.fnat (top := top) (by omega)
  obtain ⟨-, q480⟩ := FlushesDerefBaseT.self_nat (top := top) (by omega)
  have hN0 := hF.2.2.1
  have hxM := hM.1.2.1
  obtain ⟨M1, F1, S1, BC⟩ := cpb_ok hW h16 hlim hm0 r18 hM hF hS b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have BCF := cpb_valsN r18 hW hlim hM hF b1 b3 hlo hfl (by have := hF.2.2; omega) hVo BC
  have hV1 : SV top (env.next m0) (cpb M (R .x9) top (R .x18)) s0 s1 :=
    hV.keep (by omega) fun x hx => FlushesDerefTailT.cpb_keep hB120 (by omega) (by rcases hx with h | h <;> omega)
  replace M1 := fun (_ : True) => M1
  replace F1 := fun (_ : True) => F1
  replace S1 := fun (_ : True) => S1
  replace BCF := fun (_ : True) => BCF
  replace hV1 := fun (_ : True) => hV1
  replace hM := fun (_ : True) => hM
  clear hF hS f0 f1 f2 f3 f4 a0 a1 a2 a3 a4 BC hfl hVo hV
  replace hbc := hbc (env.next m).toNat
  rv_introT r2
  rv_symT hp stop [335] with [hL, hnB, hnP] using [hbc, hprod]
  · exact (M1 trivial).2.2.1
  · exact BCF trivial _ rfl rfl rfl
  · unfold BCPostN BytecodeAb.PostN BytecodeF.PostF at hret1_16
    obtain ⟨⟨hPT, -⟩, hv1⟩ := hret1_16
    have hv1' : FlushesAb env (env.next m).toNat m1 (top + 18446744073709551184#64) fl1 := hv1
    have hV2 := sv_fl hlim (M1 trivial).1.2.1 hret1_14 rfl (F1 trivial) (hV1 trivial)
    obtain ⟨M2, F2, S2⟩ := fstep hW hlim hm0 (M1 trivial) (F1 trivial) (S1 trivial) hret1_14 rfl hret1_17 hret1_15
      hPT.1.1 hPT.2
    have q192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
    have hn2 : (env.next m0).toNat ≤ (env.next m1).toNat := by have := F2.2.2; omega
    obtain ⟨M3, F3, S3, D3, -, -⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M2 F2 S2
      (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
    have hv2 := fl_keepPN (d := top + 18446744073709551424#64) hlim hret2_14 rfl (by omega) F2.1 hv1'
    have hV3 := sv_b (d := top + 18446744073709551424#64) hlim hn2 hret2_14 rfl (.inl (by omega)) hV2
    exact h167 _ _ _ _ ⟨hm0, rfl, r8, hH, M3, F3, S3⟩ D3 hv2 (formIn_lo hret2_16 (by simp)) hV3

set_option rv_sym.heap true in
/-- **From label 103** (pc 207): `col` into the block `B`, then four `col`s into `top - 264` to `top - 192`, each
    operand's value from its builder's post kept across the later ones (`fv_call`), then `p128N`. -/
theorem p103N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 480 + needC ≤ need) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h128 : ∀ R M N m0 lo, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551352#64) →
      FormT env M (top + 18446744073709551376#64) → FormT env M (top + 18446744073709551400#64) →
      FormT env M (top + 18446744073709551424#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551352#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551376#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551400#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551424#64) ((R .x9).toNat + 120) →
      FlAb env (env.next m).toNat N M (top + 18446744073709551184#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat →
      OpVals env M (R .x9) top lo → SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 257, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlAb env (env.next m).toNat N M (top + 18446744073709551184#64) fl0 → SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 207, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N m0 ⟨hm0, r2, r8, hH, hM, hF, hS⟩ r18 b1 b2 b3 hfl hV
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hFN := hF.2.2.2
  have hN0 := hF.2.2.1
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hF : True → FInv env m0 (top + 18446744073709551184#64) N M := fun _ => hF
  replace hS : True → Sums env top (env.next m0).toNat M := fun _ => hS
  replace hfl : True → FlAb env (env.next m).toNat N M (top + 18446744073709551184#64) fl0 := fun _ => hfl
  replace hV : True → SV top (env.next m0) M s0 s1 := fun _ => hV
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [257] with [hL, hnC] using [hcol]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · have := b3 trivial; simp only [Layouts.Form.byteSize]; omega
  have t264 := top_sub (top := top) (c := 18446744073709551352#64) (k := 264) rfl (by omega)
  have t240 := top_sub (top := top) (c := 18446744073709551376#64) (k := 240) rfl (by omega)
  have t216 := top_sub (top := top) (c := 18446744073709551400#64) (k := 216) rfl (by omega)
  have t192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  have b3 := b3 trivial
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n3 := hret3_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  obtain ⟨M1, F1, S1, G0, A0, -⟩ := pstep (d := R .x10) hW h16 hlim hm0 (hM trivial) (hF trivial) (hS trivial)
    (.inr ⟨b1, by omega⟩) b2 hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_19
  obtain ⟨M2, F2, S2, G1, A1, K2⟩ := pstep (d := top + 18446744073709551352#64) hW h16 hlim hm0 M1 F1 S1
    (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_19
  obtain ⟨G0, A0⟩ := K2 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨M3, F3, S3, G2, A2, K3⟩ := pstep (d := top + 18446744073709551376#64) hW h16 hlim hm0 M2 F2 S2
    (.inl ⟨by omega, by omega⟩) (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 hret3_19
  obtain ⟨G0, A0⟩ := K3 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K3 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨M4, F4, S4, G3, A3, K4⟩ := pstep (d := top + 18446744073709551400#64) hW h16 hlim hm0 M3 F3 S3
    (.inl ⟨by omega, by omega⟩) (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_19
  obtain ⟨G0, A0⟩ := K4 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K4 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K4 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨M5, F5, S5, G4, A4, K5⟩ := pstep (d := top + 18446744073709551424#64) hW h16 hlim hm0 M4 F4 S4
    (.inl ⟨by omega, by omega⟩) (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩ hret5_15 hret5_19
  obtain ⟨G0, A0⟩ := K5 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K5 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K5 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨G3, A3⟩ := K5 _ _ (by omega) G3 A3 (by omega) (.inl (by omega))
  have fl1' := fl_callN (d := R .x10) hlim hret1_14 rfl (.inr ⟨b1, by omega⟩) hFN (hfl trivial)
  have fl2' := fl_callN (d := top + 18446744073709551352#64) hlim hret2_14 rfl (.inl (by omega)) (by omega) fl1'
  have fl3' := fl_callN (d := top + 18446744073709551376#64) hlim hret3_14 rfl (.inl (by omega)) (by omega) fl2'
  have fl4' := fl_callN (d := top + 18446744073709551400#64) hlim hret4_14 rfl (.inl (by omega)) (by omega) fl3'
  have fl5' := fl_callN (d := top + 18446744073709551424#64) hlim hret5_14 rfl (.inl (by omega)) (by omega) fl4'
  have hv1 := sv_b (d := R .x10) hlim (by omega) hret1_14 rfl (.inr ⟨by omega, by omega⟩) (hV trivial)
  have hv2 := sv_b (d := top + 18446744073709551352#64) hlim (by omega) hret2_14 rfl (.inl (by omega)) hv1
  have hv3 := sv_b (d := top + 18446744073709551376#64) hlim (by omega) hret3_14 rfl (.inl (by omega)) hv2
  have hv4 := sv_b (d := top + 18446744073709551400#64) hlim (by omega) hret4_14 rfl (.inl (by omega)) hv3
  have hv5 := sv_b (d := top + 18446744073709551424#64) hlim (by omega) hret5_14 rfl (.inl (by omega)) hv4
  have V0 : FormIn (env.next M) (env.next m1) m1 (R .x10) (Model.colRust 2 0) := hret1_16
  have V1 : FormIn (env.next M) (env.next m2) m2 (top + 18446744073709551352#64) (Model.colRust 3 0) :=
    formIn_lo hret2_16 n1
  have V2 : FormIn (env.next M) (env.next m3) m3 (top + 18446744073709551376#64) (Model.colRust 4 0) :=
    formIn_lo hret3_16 (by omega)
  have V3 : FormIn (env.next M) (env.next m4) m4 (top + 18446744073709551400#64) (Model.colRust 5 0) :=
    formIn_lo hret4_16 (by omega)
  have V4 : FormIn (env.next M) (env.next m5) m5 (top + 18446744073709551424#64) (Model.colRust 6 0) :=
    formIn_lo hret5_16 (by omega)
  have V0 := fv_call (d := top + 18446744073709551352#64) hlim htl hret2_14 (tout rfl) (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551376#64) hlim htl hret3_14 (tout rfl) (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551400#64) hlim htl hret4_14 (tout rfl) (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551424#64) hlim htl hret5_14 (tout rfl) (by omega) (.inr (by omega)) V0
  have V1 := fv_call (d := top + 18446744073709551376#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551400#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551424#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V2 := fv_call (d := top + 18446744073709551400#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V2 := fv_call (d := top + 18446744073709551424#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V3 := fv_call (d := top + 18446744073709551424#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V3
  refine h128 _ _ _ _ (env.next M) ⟨hm0, rfl, r8, hH, M5, F5, S5⟩ r18 ?_ ?_ ?_ G0 G1 G2 G3 G4 ?_ ?_ ?_ ?_ ?_ fl5' ?_
    ?_ hv5
  all_goals rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega), by omega, ⟨V0, V1, V2, V3, V4⟩]

end Rv64mc.Proof.Layout.FlushesDerefTailAb

/-- info: 'Rv64mc.Proof.Layout.FlushesDerefTailAb.p103N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesDerefTailAb.p103N
