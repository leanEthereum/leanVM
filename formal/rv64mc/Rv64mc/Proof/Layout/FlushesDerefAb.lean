/-
  Rv64mc.Proof.Layout.FlushesDerefAb

  `flushes_deref` (function 190) at its entry `NEXT`: `FlushesDerefF`'s functional contract with `sret` holding
  `Model.flushesDerefRust` in regions at or above `NEXT` at the entry (`FlushesAbove.FlushesAb`). The value starts
  from `Flushes::default()` (`flushesAb_default`, any bound), and `state_step`, `bytecode`, `memory_cols` and
  `memory` are taken by their contracts at that bound (`StateStepAb`, `BytecodeAb`, `MemoryColsAb`, `MemoryAb`).
  The parts before `Flushes::default()` (`p86F`, `p65F`, `p41F`) never touch the value and are `FlushesDerefF`'s;
  the tail is `FlushesDerefTailAb`'s.

  ## Main definitions

  * `PostN`, `SpecN`

  ## Main results

  * `ssPreD_ds`, `p90N`, `totalN`
-/

import Rv64mc.Proof.Layout.FlushesDerefF
import Rv64mc.Proof.Layout.FlushesDerefTailAb

namespace Rv64mc.Proof.Layout.FlushesDerefAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (keep_call)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb flushesAb_default)
open Rv64mc.Proof.Layout.FlushesBuildAb (bc_specN mc_specN)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT PostT OutT cs Hi Sums self_nat fstep alloc_step)
open Rv64mc.Proof.Layout.FlushesDerefTailT (At)
open Rv64mc.Proof.Layout.FlushesDerefT (ds ds_ok fr_step col_form pro_ok)
open Rv64mc.Proof.Layout.FlushesDerefVals (SV tout fv_call sv_fl sv_alloc)
open Rv64mc.Proof.Layout.FlushesDerefValsAb (SSPreD SSPostD ss_specD mem_specN)
open Rv64mc.Proof.Layout.FlushesDerefTailF (s0 s1 fl0 fl1 fl2 fl3 ops)
open Rv64mc.Proof.Layout.FlushesDerefTailAb (p103N p128N p167N p181N p193N)
open Rv64mc.Proof.Layout.FlushesDerefF (ssPreF_ds p86F p65F p41F)
open Rv64mc.Gen.Verifier.Layout.FlushesDeref (Link tmpl d_c8_aae89fc0_words d_c16_5ec0616d_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The postcondition at the entry `NEXT`**: `FlushesDerefF.PostF`, `sret` holding the value at `NEXT` at the
    entry. -/
def PostN (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  FlushesDerefF.PostF env regs m r' m' ∧ FlushesAb env (env.next m).toNat m' (regs .x10) Model.flushesDerefRust

/-- **`flushes_deref`'s functional total contract at its entry `NEXT`.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostN env) OutT AbortStop

/-! ## `Flushes::default()`, `state_step`, `alloc` -/

/-- **`Flushes::default()` holds `{}`** at any bound, and `state_step`'s precondition at that bound. -/
theorem ssPreD_ds {M : MachineState} {top v : Word} {N : Nat} (ht : 480 ≤ top.toNat)
    (hN : N ≤ (env.next (ds M top v)).toNat)
    (hSS : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      FlushesSetT.SSPre env R' (ds M top v)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      SSPreD env N R' (ds M top v) := by
  intro R' r2 r10
  have h := ssPreF_ds ht hSS R' r2 r10
  obtain ⟨q432, -⟩ := self_nat (top := top) ht
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have q400 := top_sub (top := top) (c := 18446744073709551216#64) (k := 400) rfl (by omega)
  have q392 := top_sub (top := top) (c := 18446744073709551224#64) (k := 392) rfl (by omega)
  unfold FlushesSetF.SSPreF StateStepF.PreF at h
  unfold SSPreD StateStepAb.PreN
  refine ⟨⟨h.1, ?_, hN⟩, h.2⟩
  rw [r10]
  refine flushesAb_default ?_ ?_
  · rw [show top + 18446744073709551184#64 + 16#64 = top + 18446744073709551200#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ds; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
  · rw [show top + 18446744073709551184#64 + 40#64 = top + 18446744073709551224#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ds; rw [MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **From label 90** (pc 181): `Flushes::default()`, `state_step` (its value `fl0`, carried as `FlIn`), `alloc`, the
    sums' values kept, then `p103N`. -/
theorem p90N {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA : Nat} (hnS : 480 + needS ≤ need) (hnA : 480 + needA ≤ need)
    (hss : ∀ N, HoldsT env p L.stateStep.idx needS (SSPreD env N) (SSPostD env N) PairT.OutT AbortStop)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h103 : ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlAb env (env.next m).toNat N M (top + 18446744073709551184#64) fl0 → SV top (env.next m0) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 207, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      Sums env top (env.next M).toNat M → SV top (env.next M) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 181, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 hM hS hV
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have hxM := hM.1.2.1
  obtain ⟨M0, F0, S0, hn0, SS⟩ := ds_ok (v := R .x9) hW h16 hlim hM hS
  have hm0 : (env.next m).toNat ≤ (env.next (ds M top (R .x9))).toNat := by rw [hn0]; exact hM.1.1
  have hV0 : SV top (env.next (ds M top (R .x9))) (ds M top (R .x9)) s0 s1 := by
    have q424 := top_sub (top := top) (c := 18446744073709551192#64) (k := 424) rfl (by omega)
    have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
    have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
    have q400 := top_sub (top := top) (c := 18446744073709551216#64) (k := 400) rfl (by omega)
    have q392 := top_sub (top := top) (c := 18446744073709551224#64) (k := 392) rfl (by omega)
    rw [hn0]
    exact hV.keep (by omega) fun x hx => by
      have : x.toNat < top.toNat - 432 := by rcases hx with h | h <;> omega
      unfold ds; repeat rw [get_ne (by omega)]
  have SSF := ssPreD_ds (v := R .x9) (by omega) hm0 SS
  replace M0 := fun (_ : True) => M0
  replace F0 := fun (_ : True) => F0
  replace S0 := fun (_ : True) => S0
  replace SSF := fun (_ : True) => SSF
  replace hm0 := fun (_ : True) => hm0
  replace hV0 := fun (_ : True) => hV0
  clear hS hV SS
  replace hss := hss (env.next m).toNat
  rv_introT r2
  rv_symT hp stop [207] with [hL, hnS, hnA] using [hss, halloc, hpanic]
  · exact (M0 trivial).2.2.1
  · exact SSF trivial _ rfl rfl
  unfold SSPostD StateStepAb.PostN StateStepF.PostF StateStepFootT.PostF at hret1_16
  obtain ⟨⟨⟨-, -⟩, hv⟩, ⟨hS1, -⟩, hg⟩ := hret1_16
  have hV1 := sv_fl hlim (M0 trivial).1.2.1 hret1_14 rfl (F0 trivial) (hV0 trivial)
  obtain ⟨M1, F1, S1⟩ := fstep hW hlim (hm0 trivial) (M0 trivial) (F0 trivial) (S0 trivial) hret1_14 rfl hret1_17
    hret1_15 hS1 hg
  have fl1' := FlAb.of (env := env) (a := top + 18446744073709551184#64) hv F1.1.1 F1.1.2.1
  obtain ⟨M2, F2, S2⟩ := alloc_step hW h16 hlim M1 F1 S1 hret2_14 hret2_19 hret2_15
  have fl2' : FlAb env (env.next m).toNat (env.next m1).toNat m2 (top + 18446744073709551184#64) fl0 :=
    fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  have hV2 := sv_alloc hlim (by have := F1.2.2; omega) hret2_14 hV1
  refine h103 _ _ _ _ ⟨hm0 trivial, rfl, r8, hH, M2, F2, S2⟩ r18 hret2_16 hret2_17 ?_ fl2' hV2
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-! ## The entry -/

set_option rv_sym.heap true in
/-- **`flushes_deref` returns `Model.flushesDerefRust` at its entry `NEXT`**, total, with 480 bytes of stack beyond its
    callees'. -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)])
    (hck8 : env.heapEnd.toNat ≤ (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat + 8 ≤ env.nextAddr.toNat)
    (hck16 : env.heapEnd.toNat ≤ (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat ∧
      (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {need needC needP needM needS needT needSS needA needB needMC needMM : Nat} (hnC : 480 + needC ≤ need)
    (hnP : 480 + needP ≤ need) (hnM : 480 + needM ≤ need) (hnS : 480 + needS ≤ need) (hnT : 480 + needT ≤ need)
    (hnSS : 480 + needSS ≤ need) (hnA : 480 + needA ≤ need) (hnB : 480 + needB ≤ need)
    (hnMC : 480 + needMC ≤ need) (hnMM : 480 + needMM ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hsc : SumChainF.SpecF env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS)
    (hs3 : SumArr3F.SpecF env p L.sumArrFormN3.idx needT)
    (hss : StateStepAb.SpecN env p L.stateStep.idx needSS) (hssF : StateStepFootT.SpecF env p L.stateStep.idx needSS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hbc : BytecodeAb.SpecN env p L.bytecode.idx needB)
    (hmc : MemoryColsAb.SpecN env p L.memoryCols.idx needMC)
    (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needMC)
    (hmem : MemoryAb.SpecN env p L.memory.idx needMM) (hmemF : MemoryFootT.SpecF env p L.memory.idx needMM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecN env p i need := by
  have hss' := ss_specD hss hssF
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hbc' := fun N => bc_specN hbc N fl0 ops
  have hmc1 := fun N => mc_specN hmc hmcF N fl1 (Model.prodRust 1 2 0) 10 d_c8_aae89fc0_words
  have hmc2 := fun N => mc_specN hmc hmcF N fl3 (Model.prodRust 1 4 0) 12 d_c16_5ec0616d_words
  have hmem' := fun N => mem_specN hmem hmemF N fl2 (Model.prodRust 7 3 0) 11 [s0, s1]
  have hm8 : (L.d_c8_aae89fc0, d_c8_aae89fc0_words) ∈
      [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)] := List.mem_cons_self ..
  have hm16 : (L.d_c16_5ec0616d, d_c16_5ec0616d_words) ∈
      [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)] :=
    List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hdw8 := hd.words hm8
  have hdw16 := hd.words hm16
  rv_autoT hp stop [83] with [hL, hnC, hnP] using [hcol, hprod]
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hP : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8⟩
  have htl := hpre_10.top_le
  have t168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have M0 := pro_ok (ret := ret) (regs := regs) hpre_10 hlim hpre_4 hpre_5
  obtain ⟨F0, o1⟩ := col_form (d := top + 18446744073709551448#64) hpre_10.next_ge (hpre_10.after M0.2.1 M0.1.1) hlim
    hpre_9 ⟨by omega, by omega⟩ (by omega) hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩
  obtain ⟨M1, -⟩ := fr_step (d := top + 18446744073709551448#64) hpre_10 hlim M0 hret1_14 ⟨by omega, by omega⟩ o1
    hret1_19 hret1_15
  obtain ⟨F1, o2⟩ := col_form (d := top + 18446744073709551472#64) (hpre_10.after M1.2.1 M1.1.1).next_ge
    (hpre_10.after M1.2.1 M1.1.1) hlim hpre_9
    ⟨by omega, by omega⟩ (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩
  obtain ⟨M2, K2⟩ := fr_step (d := top + 18446744073709551472#64) hpre_10 hlim M1 hret2_14 ⟨by omega, by omega⟩ o2
    hret2_19 hret2_15
  have F0 := K2 _ F0 (by omega) (.inl (by omega))
  obtain ⟨F2, o3⟩ := col_form (d := top + 18446744073709551496#64) (hpre_10.after M2.2.1 M2.1.1).next_ge
    (hpre_10.after M2.2.1 M2.1.1) hlim hpre_9
    ⟨by omega, by omega⟩ (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
  obtain ⟨M3, K3⟩ := fr_step (d := top + 18446744073709551496#64) hpre_10 hlim M2 hret3_14 ⟨by omega, by omega⟩ o3
    hret3_19 hret3_15
  have F0 := K3 _ F0 (by omega) (.inl (by omega))
  have F1 := K3 _ F1 (by omega) (.inl (by omega))
  obtain ⟨F3, o4⟩ := col_form (d := top + 18446744073709551520#64) (hpre_10.after M3.2.1 M3.1.1).next_ge
    (hpre_10.after M3.2.1 M3.1.1) hlim hpre_9
    ⟨by omega, by omega⟩ (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩
  obtain ⟨M4, K4⟩ := fr_step (d := top + 18446744073709551520#64) hpre_10 hlim M3 hret4_14 ⟨by omega, by omega⟩ o4
    hret4_19 hret4_15
  have F0 := K4 _ F0 (by omega) (.inl (by omega))
  have F1 := K4 _ F1 (by omega) (.inl (by omega))
  have F2 := K4 _ F2 (by omega) (.inl (by omega))
  obtain ⟨F4, o5⟩ := col_form (d := top + 18446744073709551544#64) (hpre_10.after M4.2.1 M4.1.1).next_ge
    (hpre_10.after M4.2.1 M4.1.1) hlim hpre_9
    ⟨by omega, by omega⟩ (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩
  obtain ⟨M5, K5⟩ := fr_step (d := top + 18446744073709551544#64) hpre_10 hlim M4 hret5_14 ⟨by omega, by omega⟩ o5
    hret5_19 hret5_15
  have F0 := K5 _ F0 (by omega) (.inl (by omega))
  have F1 := K5 _ F1 (by omega) (.inl (by omega))
  have F2 := K5 _ F2 (by omega) (.inl (by omega))
  have F3 := K5 _ F3 (by omega) (.inl (by omega))
  have V0 : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551448#64) (Model.colRust 8 0) :=
    formIn_lo hret1_16 (by simp)
  have V1 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551472#64) (Model.prodRust 5 8 0) :=
    formIn_lo hret2_16 (by simp)
  have V2 : FormIn 0#64 (env.next m3) m3 (top + 18446744073709551496#64) (Model.prodRust 6 8 0) :=
    formIn_lo hret3_16 (by simp)
  have V3 : FormIn 0#64 (env.next m4) m4 (top + 18446744073709551520#64) (Model.prodRust 5 0 2) :=
    formIn_lo hret4_16 (by simp)
  have V4 : FormIn 0#64 (env.next m5) m5 (top + 18446744073709551544#64) (Model.prodRust 6 1 0) :=
    formIn_lo hret5_16 (by simp)
  have V0 := fv_call (d := top + 18446744073709551472#64) hlim htl hret2_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551496#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551520#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V1 := fv_call (d := top + 18446744073709551496#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551520#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V2 := fv_call (d := top + 18446744073709551520#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V2 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V3 := fv_call (d := top + 18446744073709551544#64) hlim htl hret5_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V3
  have hcw8 : inWindow (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) 8 = true ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat % 8 = 0 := by
    have d0 := hpre_10.data_ok _ (hd _ hm8 0 (by simp [d_c8_aae89fc0_words]))
    simp only [Nat.mul_zero, BitVec.add_zero] at d0
    exact d0
  have hcw16 : inWindow (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo) 16 = true ∧
      (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat % 8 = 0 := by
    have d0 := hpre_10.data_ok _ (hd _ hm16 0 (by simp [d_c16_5ec0616d_words]))
    have d1 := hpre_10.data_ok _ (hd _ hm16 1 (by simp [d_c16_5ec0616d_words]))
    simp only [Nat.mul_zero, BitVec.add_zero] at d0
    have hlt := inWindow_iff.1 d1.1
    have hl0 := inWindow_iff.1 d0.1
    have e8 : (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo + BitVec.ofNat 64 (8 * 1)).toNat =
        (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat + 8 := toNat_add_ofNat (by omega)
    rw [e8] at hlt
    exact ⟨inWindow_iff.2 (by omega), d0.2⟩
  have h193 := p193N hp hL hnMC hmc2 hcw16.1 hcw16.2 hdw16 hck16 hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
  have h181 := p181N hp hL hnMM hnP hmem' hprod hstop hpre_3 hpre_10 hpre_9 h193
  have h167 := p167N hp hL hnMC hnP hmc1 hprod hcw8.1 hcw8.2 hdw8 hck8 hstop hpre_3 hpre_10 hpre_9 h181
  have h128 := p128N hp hL hnB hnP hbc' hprod hstop hpre_3 hpre_10 hpre_9 h167
  have h103 := p103N hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 h128
  have h90 := p90N hp hL hnSS hnA hss' hal' hpanic hstop hpre_3 hpre_10 hpre_9 h103
  have h86 := p86F hp hL hnT hs3 hstop hpre_3 hpre_10 hpre_9 h90
  have h65 := p65F hp hL hnS hnC hnP hsc hcol hprod hstop hpre_3 hpre_10 hpre_9 h86
  exact p41F hp hL hnM hcp hpre_3 hpre_10 hpre_9 h65 _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl M5
    F0 F1 F2 F3 F4 V0 V1 V2 V3 V4

end Rv64mc.Proof.Layout.FlushesDerefAb

/-- info: 'Rv64mc.Proof.Layout.FlushesDerefAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesDerefAb.totalN
