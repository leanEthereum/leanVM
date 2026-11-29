/-
  Rv64mc.Proof.Layout.FlushesDerefF

  `flushes_deref` (function 190) returns `Model.flushesDerefRust`: the `Flushes` at `sret` holds the Model's value
  (`PairW.FlushesIn`). The run is `FlushesDerefT`'s with its callees taken by their functional contracts. The five
  `Form`s of the first sum are built into the frame (their values from `col`'s and `prod`'s posts, kept across the
  later builders by `fv_call`); three are copied by `memcpy` and two stored into the chain's arrays, which moves their
  values (`mvA`, `mvB`: the copied headers, the heap below `NEXT` kept by `cp_mem`); the sum over the chain
  (`SumChainF`) then sums both arrays whole (`chain_eq`: both tags `1`, the ranges `0..3` and `0..2`). The second
  sum's three `Form`s are built into the chain's place and summed by `SumArr3F` (`p86F`, split from `p65F` so that
  the array's region ends at `NEXT` at the call). From `Flushes::default()` on, the run is `FlushesDerefTailF`'s.

  ## Main definitions

  * `PostF`, `SpecF`, `specW`, `At131`

  ## Main results

  * `ssPreF_ds`, `p90F`, `s3_preF`, `p86F`, `p65F`, `tag1`, `tag2`, `chain_eq`, `mvA`, `mvB`, `sc_preF`, `p41F`,
    `totalF`
-/

import Rv64mc.Proof.Layout.FlushesDerefT
import Rv64mc.Proof.Layout.FlushesDerefTailF
import Rv64mc.Proof.Layout.FlushesSetF
import Rv64mc.Proof.Layout.SumChainF
import Rv64mc.Proof.Layout.SumArr3F

namespace Rv64mc.Proof.Layout.FlushesDerefF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FormInKeep (formIn_move)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call flushesIn_default)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF BCPostF bc_specF MCPreF MCPostF mc_specF hw3)
open Rv64mc.Proof.Layout.FlushesSetF (SSPreF SSPostF ss_specF)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT PostT OutT cs Hi Sums self_nat fstep alloc_step)
open Rv64mc.Proof.Layout.FlushesDerefTailT (At)
open Rv64mc.Proof.Layout.FlushesDerefT (ds ds_ok fr_step col_form sum_out sums_of st1 st2 cp_mem st2_rd pro pro_ok)
open Rv64mc.Proof.Layout.FlushesDerefVals (SV tout fv_call sv_fl sv_alloc MPreF MPostF mem_specF)
open Rv64mc.Proof.Layout.FlushesDerefTailF (fs1 fs2 s0 s1 fl0 fl1 fl2 fl3 ops p103F p128F p167F p181F p193F)
open Rv64mc.Gen.Verifier.Layout.FlushesDeref (Link tmpl d_c8_aae89fc0_words d_c16_5ec0616d_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The functional postcondition**: `PostT`, `sret` holding `Model.flushesDerefRust`. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ FlushesIn env m' (regs .x10) Model.flushesDerefRust

/-- **The functional total contract of `flushes_deref`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostF env) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

/-! ## `Flushes::default()`, `state_step`, `alloc` -/

/-- **`Flushes::default()` holds `{}`**, and `state_step`'s functional precondition. -/
theorem ssPreF_ds {M : MachineState} {top v : Word} (ht : 480 ≤ top.toNat)
    (hSS : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      FlushesSetT.SSPre env R' (ds M top v)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      SSPreF env R' (ds M top v) := by
  intro R' r2 r10
  obtain ⟨q432, -⟩ := self_nat (top := top) ht
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have q400 := top_sub (top := top) (c := 18446744073709551216#64) (k := 400) rfl (by omega)
  have q392 := top_sub (top := top) (c := 18446744073709551224#64) (k := 392) rfl (by omega)
  have h0 := hSS R' r2 r10
  unfold FlushesSetT.SSPre at h0
  unfold SSPreF StateStepF.PreF
  refine ⟨⟨h0, ?_⟩, h0⟩
  rw [r10]
  refine flushesIn_default ?_ ?_
  · rw [show top + 18446744073709551184#64 + 16#64 = top + 18446744073709551200#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ds; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
  · rw [show top + 18446744073709551184#64 + 40#64 = top + 18446744073709551224#64 from by rw [BitVec.add_assoc]; rfl]
    unfold ds; rw [MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **From label 90** (pc 181): `Flushes::default()`, `state_step` (its value `fl0`, carried as `FlIn`), `alloc`, the
    sums' values kept, then `p103F`. -/
theorem p90F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA : Nat} (hnS : 480 + needS ≤ need) (hnA : 480 + needA ≤ need)
    (hss : HoldsT env p L.stateStep.idx needS (SSPreF env) (SSPostF env) PairT.OutT AbortStop)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h103 : ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlIn env N M (top + 18446744073709551184#64) fl0 → SV top (env.next m0) M s0 s1 →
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
  have SSF := ssPreF_ds (v := R .x9) (by omega) SS
  replace M0 := fun (_ : True) => M0
  replace F0 := fun (_ : True) => F0
  replace S0 := fun (_ : True) => S0
  replace SSF := fun (_ : True) => SSF
  replace hm0 := fun (_ : True) => hm0
  replace hV0 := fun (_ : True) => hV0
  clear hS hV SS
  rv_introT r2
  rv_symT hp stop [207] with [hL, hnS, hnA] using [hss, halloc, hpanic]
  · exact (M0 trivial).2.2.1
  · exact SSF trivial _ rfl rfl
  unfold SSPostF StateStepF.PostF StateStepFootT.PostF at hret1_16
  obtain ⟨⟨-, hv⟩, ⟨hS1, -⟩, hg⟩ := hret1_16
  have hV1 := sv_fl hlim (M0 trivial).1.2.1 hret1_14 rfl (F0 trivial) (hV0 trivial)
  obtain ⟨M1, F1, S1⟩ := fstep hW hlim (hm0 trivial) (M0 trivial) (F0 trivial) (S0 trivial) hret1_14 rfl hret1_17
    hret1_15 hS1 hg
  have fl1' := FlushesInBuild.FlIn.of (env := env) (a := top + 18446744073709551184#64) hv F1.1.1 F1.1.2.1
  obtain ⟨M2, F2, S2⟩ := alloc_step hW h16 hlim M1 F1 S1 hret2_14 hret2_19 hret2_15
  have fl2' : FlIn env (env.next m1).toNat m2 (top + 18446744073709551184#64) fl0 :=
    fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
      fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
  have hV2 := sv_alloc hlim (by have := F1.2.2; omega) hret2_14 hV1
  refine h103 _ _ _ _ ⟨hm0 trivial, rfl, r8, hH, M2, F2, S2⟩ r18 hret2_16 hret2_17 ?_ fl2' hV2
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-! ## The second sum -/

/-- **`<Form>::sum::<[Form; 3]>`'s functional precondition**: the three `Form`s at `top - 432` to `top - 384` hold
    `col(9, 0)`, `prod(F_PC, 9, 0)`, `prod(F_FP, 9, 0)` below `NEXT`. -/
theorem s3_preF {M : MachineState} {top : Word} {R' : Reg → Word} (hW : Windows env top M)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (C0 : FormT env M (top + 18446744073709551184#64)) (C1 : FormT env M (top + 18446744073709551208#64))
    (C2 : FormT env M (top + 18446744073709551232#64))
    (V0 : FormIn 0#64 (env.next M) M (top + 18446744073709551184#64) (Model.colRust 9 0))
    (V1 : FormIn 0#64 (env.next M) M (top + 18446744073709551208#64) (Model.prodRust 5 9 0))
    (V2 : FormIn 0#64 (env.next M) M (top + 18446744073709551232#64) (Model.prodRust 6 9 0))
    (r2 : R' .x2 = top + 18446744073709551136#64)
    (r10 : R' .x10 = top + 18446744073709551160#64) (r11 : R' .x11 = top + 18446744073709551184#64) :
    SumArr3F.PreFS env (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0) 0#64 (env.next M) R' M := by
  have h0 := FlushesDerefT.s3_pre hW hlim h16 C0 C1 C2 r2 r10 r11
  unfold FlushesDerefT.S3Pre at h0
  unfold SumArr3F.PreFS SumArr3F.PreF SumArr3F.ArrV
  rw [r11, StateDerivedT.add_add (d := 18446744073709551208#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551232#64) rfl]
  refine ⟨h0, V0, V1, V2, le_rfl, ?_⟩
  intro f hf t ht j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    simp only [Model.colRust, Model.prodRust, List.mem_cons, List.not_mem_nil, or_false] at ht <;> subst ht <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj <;> omega

set_option rv_sym.heap true in
/-- **From label 86** (pc 173): the second sum into `top - 456` (`SumArr3F`, its array's region ending at `NEXT`
    here), the first sum's value kept, then `p90F`. -/
theorem p86F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 480 + needT ≤ need) (hs3 : SumArr3F.SpecF env p L.sumArrFormN3.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h90 : ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      Sums env top (env.next M).toNat M → SV top (env.next M) M s0 s1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 181, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FormT env M (top + 18446744073709551136#64) → FormIn 0#64 (env.next M) M (top + 18446744073709551136#64) s0 →
      FormT env M (top + 18446744073709551184#64) → FormT env M (top + 18446744073709551208#64) →
      FormT env M (top + 18446744073709551232#64) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551184#64) (Model.colRust 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551208#64) (Model.prodRust 5 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551232#64) (Model.prodRust 6 9 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 173, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 hM S0 v0 C0 C1 C2 V0 V1 V2
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hs3' : HoldsT env p L.sumArrFormN3.idx needT
      (SumArr3F.PreFS env (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0) 0#64 (env.next M))
      (SumArr3F.PostFS env (Model.colRust 9 0) (Model.prodRust 5 9 0) (Model.prodRust 6 9 0)) SumArr3T.OutT
      AbortStop := by
    unfold SumArr3F.PreFS SumArr3F.PostFS; exact hs3 _ _ _ _ _
  have P3 := fun (R' : Reg → Word) => s3_preF (R' := R') hWM hlim h16 C0 C1 C2 V0 V1 V2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace S0 := fun (_ : True) => S0
  replace v0 := fun (_ : True) => v0
  replace P3 := fun (_ : True) => P3
  clear C0 C1 C2 V0 V1 V2
  rv_introT r2
  rv_symT hp stop [181] with [hL, hnT] using [hs3']
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact P3 trivial _ rfl rfl rfl
  · have t480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
    have t456 := top_sub (top := top) (c := 18446744073709551160#64) (k := 456) rfl (by omega)
    unfold SumArr3F.PostFS SumArr3F.PostF at hret1_16
    obtain ⟨hP, hSV⟩ := hret1_16
    obtain ⟨M5, K5⟩ := fr_step (d := top + 18446744073709551160#64) hW hlim (hM trivial) hret1_14
      ⟨by omega, by omega⟩ (sum_out rfl) hret1_17 hret1_15
    have w1 : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551160#64) s1 := formIn_lo hSV.1 (by simp)
    have w0 := fv_call (d := top + 18446744073709551160#64) hlim htl hret1_14 (sum_out rfl) (by omega)
      (.inl ⟨by omega, by omega, by omega⟩) (v0 trivial)
    exact h90 _ _ rfl r8 hH r18 M5 (sums_of (K5 _ (S0 trivial) (by omega) (.inl (by omega))) hP.1) ⟨w0, w1⟩

/-! ## The sum over the chain and the second sum's `Form`s -/

set_option rv_sym.heap true in
/-- **From label 65** (pc 131): the sum over the chain into `top - 480` (`SumChainF`, both arrays whole), `col` and
    two `prod`s into `top - 432` to `top - 384`, the values kept, then `p86F`. -/
theorem p65F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needC needP : Nat} (hnS : 480 + needS ≤ need) (hnC : 480 + needC ≤ need)
    (hnP : 480 + needP ≤ need)
    (hsc : SumChainF.SpecF env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h86 : ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FormT env M (top + 18446744073709551136#64) → FormIn 0#64 (env.next M) M (top + 18446744073709551136#64) s0 →
      FormT env M (top + 18446744073709551184#64) → FormT env M (top + 18446744073709551208#64) →
      FormT env M (top + 18446744073709551232#64) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551184#64) (Model.colRust 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551208#64) (Model.prodRust 5 9 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551232#64) (Model.prodRust 6 9 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 173, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M hi2, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      (∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551136#64 →
        R' .x11 = top + 18446744073709551184#64 → SumChainF.PreFS env fs1 fs2 0#64 hi2 R' M) →
      SumChainF.chainV fs1 fs2 M (top + 18446744073709551184#64) = fs1 ++ fs2 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 131, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hi2 r2 r8 hH r18 hM hSC hcv
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hsc' : HoldsT env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS (SumChainF.PreFS env fs1 fs2 0#64 hi2)
      (SumChainF.PostFS env fs1 fs2) SumArr3T.OutT AbortStop := by
    unfold SumChainF.PreFS SumChainF.PostFS; exact hsc _ _ _ _
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hSC := fun (_ : True) => hSC
  replace hcv := fun (_ : True) => hcv
  rv_introT r2
  rv_symT hp stop [173] with [hL, hnS, hnC, hnP] using [hsc', hcol, hprod]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact hSC trivial _ rfl rfl rfl
  have t480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
  have t432 := top_sub (top := top) (c := 18446744073709551184#64) (k := 432) rfl (by omega)
  have t408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  unfold SumChainF.PostFS SumChainF.PostF at hret1_16
  obtain ⟨hP, hSV⟩ := hret1_16
  have v0 : FormIn (env.next M) (env.next m1) m1 (top + 18446744073709551136#64)
      ⟨(Model.formSumRust (SumChainF.chainV fs1 fs2 M (top + 18446744073709551184#64))).terms⟩ := hSV.1
  rw [hcv trivial] at v0
  have v0 : FormIn 0#64 (env.next m1) m1 (top + 18446744073709551136#64) s0 := formIn_lo v0 (by simp)
  have S0 : FormT env m1 (top + 18446744073709551136#64) := hP.1
  obtain ⟨M1, -⟩ := fr_step (d := top + 18446744073709551136#64) hW hlim (hM trivial) hret1_14 ⟨by omega, by omega⟩
    (sum_out rfl) hret1_17 hret1_15
  have W1 : Windows env top m1 := hW.after M1.2.1 M1.1.1
  obtain ⟨C0, o2⟩ := col_form (d := top + 18446744073709551184#64) W1.next_ge W1 hlim h16 ⟨by omega, by omega⟩
    (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩
  obtain ⟨M2, K2⟩ := fr_step (d := top + 18446744073709551184#64) hW hlim M1 hret2_14 ⟨by omega, by omega⟩ o2
    hret2_19 hret2_15
  have S0 := K2 _ S0 (by omega) (.inl (by omega))
  have W2 : Windows env top m2 := hW.after M2.2.1 M2.1.1
  obtain ⟨C1, o3⟩ := col_form (d := top + 18446744073709551208#64) W2.next_ge W2 hlim h16 ⟨by omega, by omega⟩
    (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
  obtain ⟨M3, K3⟩ := fr_step (d := top + 18446744073709551208#64) hW hlim M2 hret3_14 ⟨by omega, by omega⟩ o3
    hret3_19 hret3_15
  have S0 := K3 _ S0 (by omega) (.inl (by omega))
  have C0 := K3 _ C0 (by omega) (.inl (by omega))
  have W3 : Windows env top m3 := hW.after M3.2.1 M3.1.1
  obtain ⟨C2, o4⟩ := col_form (d := top + 18446744073709551232#64) W3.next_ge W3 hlim h16 ⟨by omega, by omega⟩
    (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩
  obtain ⟨M4, K4⟩ := fr_step (d := top + 18446744073709551232#64) hW hlim M3 hret4_14 ⟨by omega, by omega⟩ o4
    hret4_19 hret4_15
  have V0 : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551184#64) (Model.colRust 9 0) :=
    formIn_lo hret2_16 (by simp)
  have V1 : FormIn 0#64 (env.next m3) m3 (top + 18446744073709551208#64) (Model.prodRust 5 9 0) :=
    formIn_lo hret3_16 (by simp)
  have V2 : FormIn 0#64 (env.next m4) m4 (top + 18446744073709551232#64) (Model.prodRust 6 9 0) :=
    formIn_lo hret4_16 (by simp)
  have v0 := fv_call (d := top + 18446744073709551184#64) hlim htl hret2_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) v0
  have v0 := fv_call (d := top + 18446744073709551208#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) v0
  have v0 := fv_call (d := top + 18446744073709551232#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) v0
  have V0 := fv_call (d := top + 18446744073709551208#64) hlim htl hret3_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V0 := fv_call (d := top + 18446744073709551232#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V0
  have V1 := fv_call (d := top + 18446744073709551232#64) hlim htl hret4_14 (tout rfl) (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  exact h86 _ _ rfl r8 hH r18 M4 (K4 _ S0 (by omega) (.inl (by omega))) v0 (K4 _ C0 (by omega) (.inl (by omega)))
    (K4 _ C1 (by omega) (.inl (by omega))) C2 V0 V1 V2

/-! ## The copy into the chain -/

/-- **The first iterator's tag** after the copy and the stores: `st1`'s, which `memcpy` and `st2` keep. -/
theorem tag1 {M m1 : MachineState} {top v w : Word} {R1 : Reg → Word}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (CopyOut R1 (st1 M top v)) (st1 M top v) m1)
    (r10 : R1 .x10 = top + 18446744073709551208#64) (r12 : R1 .x12 = 72#64) :
    (st2 m1 M top v w).getMem (top + 18446744073709551184#64) = v := by
  have hlay := env.layout
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have q424 := top_sub (top := top) (c := 18446744073709551192#64) (k := 424) rfl (by omega)
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551280#64) (k := 336) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  have x2 := hf.2.1
  have e1 : m1.getMem (top + 18446744073709551184#64) = (st1 M top v).getMem (top + 18446744073709551184#64) :=
    fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by have := congrArg BitVec.toNat e; omega) fun h => by
      unfold CopyOut DwordsOf InRange at h
      rw [r10, r12, toNat_alignToDword] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
  unfold st2
  repeat rw [get_ne (by omega)]
  rw [e1]
  unfold st1
  rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]

/-- **The second iterator's tag** after the stores. -/
theorem tag2 {M m1 : MachineState} {top v w : Word} (ht : 480 ≤ top.toNat) :
    (st2 m1 M top v w).getMem (top + 18446744073709551280#64) = v := by
  have := top_sub (top := top) (c := 18446744073709551280#64) (k := 336) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  unfold st2
  repeat rw [get_ne (by omega)]
  rw [MachineState.getMem_setMem_eq]

/-- **The chain sums both arrays whole**: both tags `1`, the ranges `0..3` and `0..2`. -/
theorem chain_eq {Mf : MachineState} {top : Word} (t1 : Mf.getMem (top + 18446744073709551184#64) = 1#64)
    (a0 : Mf.getMem (top + 18446744073709551192#64) = 0#64) (a1 : Mf.getMem (top + 18446744073709551200#64) = 3#64)
    (t2 : Mf.getMem (top + 18446744073709551280#64) = 1#64) (b0 : Mf.getMem (top + 18446744073709551288#64) = 0#64)
    (b1 : Mf.getMem (top + 18446744073709551296#64) = 2#64) :
    SumChainF.chainV fs1 fs2 Mf (top + 18446744073709551184#64) = fs1 ++ fs2 := by
  unfold SumChainF.chainV SumChainF.part1 SumChainF.part2
  rw [StateDerivedT.add_add (d := 18446744073709551192#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551200#64) rfl, StateDerivedT.add_add (d := 18446744073709551280#64) rfl,
    StateDerivedT.add_add (d := 18446744073709551288#64) rfl, StateDerivedT.add_add (d := 18446744073709551296#64) rfl,
    t1, a0, a1, t2, b0, b1]
  rfl

/-- **A `Form` copied by `memcpy` into the first array**: its header's words from 240 bytes above, the heap below
    `NEXT` kept. -/
theorem mvA {M Mf : MachineState} {top : Word} {f : Form} (ht : 480 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (kH : ∀ x : Word, x.toNat < (env.next M).toNat → Mf.getMem x = M.getMem x)
    (rA : ∀ y : Word, top.toNat - 408 ≤ y.toNat → y.toNat < top.toNat - 336 → y.toNat % 8 = 0 →
      Mf.getMem y = M.getMem (y + 240#64))
    (c : Word) (k : Nat) (hc : c.toNat + k = 2 ^ 64) (k1 : 360 ≤ k) (k2 : k ≤ 408) (k3 : k % 8 = 0)
    (h : FormIn 0#64 (env.next M) M (top + (c + 240#64)) f) : FormIn 0#64 (env.next M) Mf (top + c) f := by
  have ec := top_sub (top := top) hc (by omega)
  have e8 : (top + c + 8#64).toNat = top.toNat - k + 8 := by rw [toNat_add_ofNat (by omega)]; omega
  have e16 : (top + c + 16#64).toNat = top.toNat - k + 16 := by rw [toNat_add_ofNat (by omega)]; omega
  refine formIn_move h (hw3 ?_ ?_ ?_) fun b _ l2 => kH b l2
  · rw [rA _ (by omega) (by omega) (by omega), BitVec.add_assoc]
  · rw [rA _ (by omega) (by omega) (by omega)]
    exact congrArg M.getMem (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add]; omega))
  · rw [rA _ (by omega) (by omega) (by omega)]
    exact congrArg M.getMem (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add]; omega))

/-- **A `Form` stored into the second array**: its header's three words copied, the heap below `NEXT` kept. -/
theorem mvB {M Mf : MachineState} {s d : Word} {f : Form}
    (kH : ∀ x : Word, x.toNat < (env.next M).toNat → Mf.getMem x = M.getMem x)
    (h : FormIn 0#64 (env.next M) M s f) (h0 : Mf.getMem d = M.getMem s)
    (h8 : Mf.getMem (d + 8#64) = M.getMem (s + 8#64)) (h16 : Mf.getMem (d + 16#64) = M.getMem (s + 16#64)) :
    FormIn 0#64 (env.next M) Mf d f :=
  formIn_move h (hw3 h0 h8 h16) fun b _ l2 => kH b l2

/-- **The sum over the chain's functional precondition**: its total one, both arrays holding `fs1` and `fs2` in the
    heap below `NEXT` at the copy. -/
theorem sc_preF {M Mf : MachineState} {top : Word} {R' : Reg → Word} (h0 : FlushesDerefT.SCPre env R' Mf)
    (r11 : R' .x11 = top + 18446744073709551184#64) (hn : (env.next M).toNat ≤ (env.next Mf).toNat)
    (w0 : FormIn 0#64 (env.next M) Mf (top + 18446744073709551208#64) (Model.colRust 8 0))
    (w1 : FormIn 0#64 (env.next M) Mf (top + 18446744073709551232#64) (Model.prodRust 5 8 0))
    (w2 : FormIn 0#64 (env.next M) Mf (top + 18446744073709551256#64) (Model.prodRust 6 8 0))
    (w3 : FormIn 0#64 (env.next M) Mf (top + 18446744073709551304#64) (Model.prodRust 5 0 2))
    (w4 : FormIn 0#64 (env.next M) Mf (top + 18446744073709551328#64) (Model.prodRust 6 1 0)) :
    SumChainF.PreFS env fs1 fs2 0#64 (env.next M) R' Mf := by
  unfold FlushesDerefT.SCPre at h0
  unfold SumChainF.PreFS SumChainF.PreF SumChainF.ValC SumChainF.FormsV
  refine ⟨h0, fun _ => ?_, fun _ => ?_, hn, ?_⟩
  · rw [r11, StateDerivedT.add_add (d := 18446744073709551192#64) rfl]
    refine ⟨rfl, fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [StateDerivedT.add_add (d := 18446744073709551208#64) rfl]; exact w0
    · rw [StateDerivedT.add_add (d := 18446744073709551232#64) rfl]; exact w1
    · rw [StateDerivedT.add_add (d := 18446744073709551256#64) rfl]; exact w2
  · rw [r11, StateDerivedT.add_add (d := 18446744073709551288#64) rfl]
    refine ⟨rfl, fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [StateDerivedT.add_add (d := 18446744073709551304#64) rfl]; exact w3
    · rw [StateDerivedT.add_add (d := 18446744073709551328#64) rfl]; exact w4
  · intro f hf t ht j hj
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Model.colRust, Model.prodRust, List.mem_cons, List.not_mem_nil, or_false] at ht <;> subst ht <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj <;> omega

/-- `p65F`'s continuation at pc 131, as `p41F` hands it on. -/
abbrev At131 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ R M hi2, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
    (∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551136#64 →
      R' .x11 = top + 18446744073709551184#64 → SumChainF.PreFS env fs1 fs2 0#64 hi2 R' M) →
    SumChainF.chainV fs1 fs2 M (top + 18446744073709551184#64) = fs1 ++ fs2 →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 131, ret, top⟩ :: rest, R, M⟩

set_option rv_sym.heap true in
/-- **From label 41** (pc 83): the first iterator's header, the three `Form`s at `top - 168` to `top - 120` copied
    (`memcpy`) into its array, the second iterator's header and the two `Form`s at `top - 96` and `top - 72` stored
    into its array, their values moved (`mvA`, `mvB`), then `p65F`. -/
theorem p41F {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 480 + needM ≤ need) (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h65 : At131 env p i Q ret top rest regs m) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      R .x19 = 2#64 → R .x20 = 1#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FormT env M (top + 18446744073709551448#64) → FormT env M (top + 18446744073709551472#64) →
      FormT env M (top + 18446744073709551496#64) → FormT env M (top + 18446744073709551520#64) →
      FormT env M (top + 18446744073709551544#64) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551448#64) (Model.colRust 8 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551472#64) (Model.prodRust 5 8 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551496#64) (Model.prodRust 6 8 0) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551520#64) (Model.prodRust 5 0 2) →
      FormIn 0#64 (env.next M) M (top + 18446744073709551544#64) (Model.prodRust 6 1 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 83, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 r19 r20 hM f0 f1 f2 f3 f4 v0 v1 v2 v3 v4
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace f0 := fun (_ : True) => f0
  replace f1 := fun (_ : True) => f1
  replace f2 := fun (_ : True) => f2
  replace f3 := fun (_ : True) => f3
  replace f4 := fun (_ : True) => f4
  replace v0 := fun (_ : True) => v0
  replace v1 := fun (_ : True) => v1
  replace v2 := fun (_ : True) => v2
  replace v3 := fun (_ : True) => v3
  replace v4 := fun (_ : True) => v4
  rv_introT r2
  rv_symT hp stop [131] with [hL, hnM] using [hcp]
  · have q432 := top_sub (top := top) (c := 18446744073709551184#64) (k := 432) rfl (by omega)
    have q424 := top_sub (top := top) (c := 18446744073709551192#64) (k := 424) rfl (by omega)
    have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
    repeat (first | exact (hM trivial).2.2.1 | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hM trivial).1.2.1
  · have hna := hW.nextAddr_ge
    have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
    have q168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
    have q480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
    have n72 : (72#64 : Word).toNat = 72 := rfl
    rw [n72]
    refine .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega), by rw [inWindow_iff]; omega, .inr (by omega)⟩
  · obtain ⟨M1, hn1, kH, rA, s0', s1'⟩ := cp_mem (w := R .x19) hW h16 hlim (hM trivial) hret1_14 rfl rfl hret1_17
      hret1_15 hret1_19
    obtain ⟨u0, u1, b0, b1, b2, b3, b4, b5⟩ := st2_rd (m1 := m1) (M := M) (v := R .x20) (w := R .x19) (top := top)
      (by omega)
    have t1 := tag1 (w := R .x19) hlim hret1_14 rfl rfl
    have t2 := tag2 (m1 := m1) (M := M) (v := R .x20) (w := R .x19) (top := top) (by omega)
    have w0 := mvA (by omega) h16 kH rA 18446744073709551208#64 408 rfl (by omega) le_rfl rfl (v0 trivial)
    have w1 := mvA (by omega) h16 kH rA 18446744073709551232#64 384 rfl (by omega) (by omega) rfl (v1 trivial)
    have w2 := mvA (by omega) h16 kH rA 18446744073709551256#64 360 rfl le_rfl (by omega) rfl (v2 trivial)
    have w3 := mvB (d := top + 18446744073709551304#64) kH (v3 trivial) b0
      (by rw [StateDerivedT.add_add (d := 18446744073709551312#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551528#64) rfl]; exact b1)
      (by rw [StateDerivedT.add_add (d := 18446744073709551320#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551536#64) rfl]; exact b2)
    have w4 := mvB (d := top + 18446744073709551328#64) kH (v4 trivial) b3
      (by rw [StateDerivedT.add_add (d := 18446744073709551336#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551552#64) rfl]; exact b4)
      (by rw [StateDerivedT.add_add (d := 18446744073709551344#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551560#64) rfl]; exact b5)
    refine h65 _ _ (env.next M) rfl r8 hH r18 M1 (fun R' r2' r10' r11' => sc_preF (FlushesDerefT.cp_sc hWM h16 hlim
      hn1 kH rA (f0 trivial) (f1 trivial) (f2 trivial) (f3 trivial) (f4 trivial) s0' s1' u0 (u1.trans r19) b0 b1 b2
      b3 b4 b5 r2' r10' r11') r11' hn1 w0 w1 w2 w3 w4)
      (chain_eq (t1.trans r20) s0' s1' (t2.trans r20) u0 (u1.trans r19))

/-! ## The entry and the first sum's `Form`s -/

set_option rv_sym.heap true in
/-- **`flushes_deref` returns `Model.flushesDerefRust`**, total, with 480 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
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
    (hss : StateStepF.SpecF env p L.stateStep.idx needSS) (hssF : StateStepFootT.SpecF env p L.stateStep.idx needSS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hbc : BytecodeF.SpecF env p L.bytecode.idx needB)
    (hmc : MemoryColsF.SpecF env p L.memoryCols.idx needMC)
    (hmcF : MemoryColsFootT.SpecF env p L.memoryCols.idx needMC)
    (hmem : MemoryF.SpecF env p L.memory.idx needMM) (hmemF : MemoryFootT.SpecF env p L.memory.idx needMM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecF env p i need := by
  have hss' := ss_specF hss hssF
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hbc' := bc_specF hbc fl0 ops
  have hmc1 := mc_specF hmc hmcF fl1 (Model.prodRust 1 2 0) 10 d_c8_aae89fc0_words
  have hmc2 := mc_specF hmc hmcF fl3 (Model.prodRust 1 4 0) 12 d_c16_5ec0616d_words
  have hmem' := mem_specF hmem hmemF fl2 (Model.prodRust 7 3 0) 11 [s0, s1]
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
  have h193 := p193F hp hL hnMC hmc2 hcw16.1 hcw16.2 hdw16 hck16 hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
  have h181 := p181F hp hL hnMM hnP hmem' hprod hstop hpre_3 hpre_10 hpre_9 h193
  have h167 := p167F hp hL hnMC hnP hmc1 hprod hcw8.1 hcw8.2 hdw8 hck8 hstop hpre_3 hpre_10 hpre_9 h181
  have h128 := p128F hp hL hnB hnP hbc' hprod hstop hpre_3 hpre_10 hpre_9 h167
  have h103 := p103F hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 h128
  have h90 := p90F hp hL hnSS hnA hss' hal' hpanic hstop hpre_3 hpre_10 hpre_9 h103
  have h86 := p86F hp hL hnT hs3 hstop hpre_3 hpre_10 hpre_9 h90
  have h65 := p65F hp hL hnS hnC hnP hsc hcol hprod hstop hpre_3 hpre_10 hpre_9 h86
  exact p41F hp hL hnM hcp hpre_3 hpre_10 hpre_9 h65 _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl M5
    F0 F1 F2 F3 F4 V0 V1 V2 V3 V4

end Rv64mc.Proof.Layout.FlushesDerefF

/-- info: 'Rv64mc.Proof.Layout.FlushesDerefF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesDerefF.totalF
