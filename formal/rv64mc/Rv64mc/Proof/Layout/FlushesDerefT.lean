/-
  Rv64mc.Proof.Layout.FlushesDerefT

  `flushes_deref` (function 190) is total and its result is what `tables` needs: a `Flushes` of `Form`s at `sret`
  whose whole footprint was allocated by the call (`FlushesDerefBaseT.PostT`), writing besides its stack and fresh
  memory only `sret`'s 48 bytes. Safety only (class D).

  The body before `alloc`: `col` and four `prod`s into the frame, the first three copied (`memcpy`) and the last two
  stored into the two arrays of a chain of iterators, summed (`<Form>::sum` over the chain); `col` and two `prod`s
  summed (`<Form>::sum::<[Form; 3]>`); `Flushes::default()`, `state_step`, `alloc`. The rest is
  `FlushesDerefTailT`. The parts `p45` (pc 91), `p65` (pc 131), `p90` (pc 181) each continue into the next; `fr_step`
  carries the saved words and the frame's `Form`s across a call writing one frame slot.

  ## Main definitions

  * `SCPre`, `SCPost`, `S3Pre`, `S3Post`, `ds`

  ## Main results

  * `fr_step`, `ds_ok`, `p90`, `p65`, `p45`, `total`
-/

import Rv64mc.Proof.Layout.FlushesDerefTailT
import Rv64mc.Proof.Layout.SumChainT
import Rv64mc.Proof.Layout.SumArr3T

namespace Rv64mc.Proof.Layout.FlushesDerefT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FlushesSetT (SSPre SSPost)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT PostT OutT SpecT cs Hi Sums self_nat fstep alloc_step)
open Rv64mc.Proof.Layout.FlushesDerefTailT (At)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Gen.Verifier.Layout.FlushesDeref (Link tmpl d_c8_aae89fc0_words d_c16_5ec0616d_words)

variable {env : Env}

/-- `Flushes::default()` at `self` (instructions 90 to 95), `v` the pointers' dangling value. -/
def ds (M : MachineState) (top v : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709551184#64) 0#64).setMem (top + 18446744073709551192#64) v).setMem
    (top + 18446744073709551200#64) 0#64).setMem (top + 18446744073709551208#64) 0#64).setMem
    (top + 18446744073709551216#64) v).setMem (top + 18446744073709551224#64) 0#64

/-- **`Flushes::default()`**: the saved words and the sums kept, `FInv` from here (its lower bound `NEXT` here), and
    `state_step`'s precondition. -/
theorem ds_ok {m M : MachineState} {top ret v : Word} {regs : Reg → Word} (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hS : Sums env top (env.next M).toNat M) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m (ds M top v) ∧
      FInv env (ds M top v) (top + 18446744073709551184#64) (env.next (ds M top v)).toNat (ds M top v) ∧
      Sums env top (env.next (ds M top v)).toNat (ds M top v) ∧ env.next (ds M top v) = env.next M ∧
      ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
        SSPre env R' (ds M top v) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have q424 := top_sub (top := top) (c := 18446744073709551192#64) (k := 424) rfl (by omega)
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have q400 := top_sub (top := top) (c := 18446744073709551216#64) (k := 400) rfl (by omega)
  have q392 := top_sub (top := top) (c := 18446744073709551224#64) (k := 392) rfl (by omega)
  have kp : ∀ x : Word, (x.toNat < top.toNat - 432 ∨ top.toNat - 384 ≤ x.toNat) →
      (ds M top v).getMem x = M.getMem x := fun x hx => by unfold ds; repeat rw [get_ne (by omega)]
  have hx := hM.1.2.1
  have hn : env.next (ds M top v) = env.next M := kp _ (.inl (by omega))
  have hc : (ds M top v).code = M.code := by unfold ds; simp only [MachineState.code_setMem]
  have M' := FlushesBuildT.memOk_of_agree (F := 480) (K := 48) hM (Runtime.SavedT.slots_le) hlim (by omega) hn hc
    fun x hx' => kp x (by omega)
  have hF := FlushesBuildT.FInv.init (env := env) (m := ds M top v) (M := ds M top v)
    (a := top + 18446744073709551184#64) (.inr ⟨by omega, by omega⟩) (by omega)
    (by unfold ds; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551184#64 + 16#64 = top + 18446744073709551200#64 from by
          rw [BitVec.add_assoc]; rfl]; unfold ds; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551184#64 + 24#64 = top + 18446744073709551208#64 from by
          rw [BitVec.add_assoc]; rfl]; unfold ds; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq])
    (by rw [show top + 18446744073709551184#64 + 40#64 = top + 18446744073709551224#64 from by
          rw [BitVec.add_assoc]; rfl]; unfold ds; rw [MachineState.getMem_setMem_eq]) (Nat.le_refl _)
  refine ⟨M', hF, ?_, hn, fun R' r2 r10 => ?_⟩
  · rw [hn]; exact hS.keep (by omega) (by rw [hn]) fun x hx' => kp x (by rcases hx' with h | h <;> omega)
  · unfold SSPre StateStepT.PreT
    rw [r2, r10]
    exact ⟨hF.flushesT ⟨by omega, by omega⟩, by omega, hF.1⟩

set_option rv_sym.heap true in
/-- **From label 90** (pc 181): `Flushes::default()`, `state_step`, `alloc` (its failure the guest's panic), then
    `p103`. -/
theorem p90 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needA : Nat} (hnS : 480 + needS ≤ need) (hnA : 480 + needA ≤ need)
    (hss : HoldsT env p L.stateStep.idx needS (SSPre env) (SSPost env) PairT.OutT AbortStop)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h103 : ∀ R M N m0, At env top ret regs m m0 N R M → R .x18 = 5#64 →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 207, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      Sums env top (env.next M).toNat M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 181, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 hM hS
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨M0, F0, S0, hn0, SS⟩ := ds_ok (v := R .x9) hW h16 hlim hM hS
  have hm0 : (env.next m).toNat ≤ (env.next (ds M top (R .x9))).toNat := by rw [hn0]; exact hM.1.1
  replace M0 := fun (_ : True) => M0
  replace F0 := fun (_ : True) => F0
  replace S0 := fun (_ : True) => S0
  replace SS := fun (_ : True) => SS
  replace hm0 := fun (_ : True) => hm0
  clear hS
  rv_introT r2
  rv_symT hp stop [207] with [hL, hnS, hnA] using [hss, halloc, hpanic]
  · exact (M0 trivial).2.2.1
  · exact SS trivial _ rfl rfl
  have hP : FlushesFormT env m1 (top + 18446744073709551184#64) ∧
      PairFootT.Grows env (ds M top (R .x9)) m1 (top + 18446744073709551184#64) := by
    unfold SSPost StateStepFootT.PostF at hret1_16; exact ⟨hret1_16.1.1, hret1_16.2⟩
  obtain ⟨M1, F1, S1⟩ := fstep hW hlim (hm0 trivial) (M0 trivial) (F0 trivial) (S0 trivial) hret1_14 rfl hret1_17
    hret1_15 hP.1 hP.2
  obtain ⟨M2, F2, S2⟩ := alloc_step hW h16 hlim M1 F1 S1 hret2_14 hret2_19 hret2_15
  refine h103 _ _ _ _ ⟨hm0 trivial, rfl, r8, hH, M2, F2, S2⟩ r18 hret2_16 hret2_17 ?_
  rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-- **A call writing at most the frame slot `[d, d + 24)`** (below the saved words): the saved words kept, and every
    `Form` whose header lies in the frame apart from `d`. -/
theorem fr_step {m M M2 : MachineState} {top ret d : Word} {regs : Reg → Word} {out : Word → Prop}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hf : env.Frame (top + 18446744073709551136#64) out M M2)
    (hd : top.toNat - 480 ≤ d.toNat ∧ d.toNat + 24 ≤ top.toNat - 48)
    (ho : ∀ x, out x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24) (hc : M2.code = M.code) (hst : env.Static M2) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M2 ∧
      ∀ b, FormT env M b → top.toNat - 480 ≤ b.toNat → (b.toNat + 24 ≤ d.toNat ∨ d.toNat + 24 ≤ b.toNat) →
        FormT env M2 b := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, q480⟩ := self_nat (top := top) (by omega)
  have hx2 := hf.2.1
  have kp : ∀ x : Word, top.toNat - 480 ≤ x.toNat → ¬ out x → M2.getMem x = M.getMem x := fun x l h =>
    fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at l; omega) h
  refine ⟨(hM.call_at (K := 48) (F := 480) (Runtime.SavedT.slots_le) (by omega) hlim q480 hf
    (fun a ha => by have := ho a ha; omega) (fun a ha h => kp a (by have := BitVec.le_def.1 ha; omega) h) hc
    hst).1, fun b hb l hbd => FlushesBuildT.form_keep hf hb (fun x l1 l2 => kp x (by omega) fun h => by
      have := ho x h; omega) fun x h => by have := ho x h; omega⟩

/-- The sum over the chain's precondition, sealed. -/
@[irreducible] def SCPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := SumChainPartsT.PreT env regs m

/-- `<Form>::sum::<[Form; 3]>`'s precondition, sealed. -/
@[irreducible] def S3Pre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := SumArr3T.PreT env regs m

/-- The sums' postcondition, sealed. -/
@[irreducible] def SPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  SumArr3T.PostT env regs m r' m'

/-- What a sum writes: its `sret` slot. -/
theorem sum_out {M : MachineState} {d : Word} {R' : Reg → Word} (r10 : R' .x10 = d) :
    ∀ x, SumArr3T.OutT R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := fun x hx => by
  unfold SumArr3T.OutT InRange at hx; rw [r10] at hx; exact hx

/-- `Sums` from the two sums' `Form`s, their terms below `NEXT`. -/
theorem sums_of {M : MachineState} {top : Word} (f0 : FormT env M (top + 18446744073709551136#64))
    (f1 : FormT env M (top + 18446744073709551160#64)) : Sums env top (env.next M).toNat M := by
  refine ⟨f0, f1, ?_, ?_⟩
  · rcases f0.foot with h | ⟨-, h, -⟩
    exacts [.inl h, .inr h]
  · rcases f1.foot with h | ⟨-, h, -⟩
    exacts [.inl h, .inr h]

/-- **The second sum's precondition**: `sret` at `top - 456`, the three `Form`s at `top - 432` to `top - 384`. -/
theorem s3_pre {M : MachineState} {top : Word} {R' : Reg → Word} (hW : Windows env top M)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (C0 : FormT env M (top + 18446744073709551184#64)) (C1 : FormT env M (top + 18446744073709551208#64))
    (C2 : FormT env M (top + 18446744073709551232#64)) (r2 : R' .x2 = top + 18446744073709551136#64)
    (r10 : R' .x10 = top + 18446744073709551160#64) (r11 : R' .x11 = top + 18446744073709551184#64) :
    S3Pre env R' M := by
  have htl := hW.top_le
  have t480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
  have t456 := top_sub (top := top) (c := 18446744073709551160#64) (k := 456) rfl (by omega)
  have t432 := top_sub (top := top) (c := 18446744073709551184#64) (k := 432) rfl (by omega)
  unfold S3Pre SumArr3T.PreT
  rw [r2, r10, r11]
  refine ⟨⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩, fun j hj => ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simpa using C0
  · rw [StateDerivedT.add_add (d := 18446744073709551208#64) rfl]; exact C1
  · rw [StateDerivedT.add_add (d := 18446744073709551232#64) rfl]; exact C2

/-- A `col` or `prod` result in the frame slot `d`. -/
theorem col_form {M M2 : MachineState} {top d lo : Word} {R' : Reg → Word} {f : LeanVM.Protocol.Verifier.Form}
    (hlo : 0x10000000 ≤ lo.toNat) (hW : Windows env top M)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hd : top.toNat - 480 ≤ d.toNat ∧ d.toNat + 24 ≤ top.toNat - 48) (hal : d.toNat % 8 = 0)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (e : FormIn lo (env.next M2) M2 d f) (a : TermAlT.FormAl M2 d) :
    FormT env M2 d ∧ ∀ x, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := by
  have hlay := env.layout
  have htl := hW.top_le
  refine ⟨TermAlT.formT_of e a hlo (Nat.le_refl _) hf.2.1 hW.heapEnd_le (.inr ⟨by omega, by omega⟩) hal,
    fun x hx => ?_⟩
  unfold Term.Out InRange at hx; rw [r10] at hx; simp only [Layouts.Form.byteSize] at hx; omega

set_option rv_sym.heap true in
/-- **From label 65** (pc 131): the sum over the chain into `top - 480`, `col` and two `prod`s into `top - 432` to
    `top - 384`, their sum into `top - 456`, then `p90`. -/
theorem p65 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needC needP needT : Nat} (hnS : 480 + needS ≤ need) (hnC : 480 + needC ≤ need)
    (hnP : 480 + needP ≤ need) (hnT : 480 + needT ≤ need)
    (hsc : HoldsT env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS (SCPre env) (SPost env)
      SumArr3T.OutT AbortStop)
    (hs3 : HoldsT env p L.sumArrFormN3.idx needT (S3Pre env) (SPost env) SumArr3T.OutT AbortStop)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h90 : ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      Sums env top (env.next M).toNat M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 181, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      (∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551136#64 →
        R' .x11 = top + 18446744073709551184#64 → SCPre env R' M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 131, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 hM hSC
  have hlim : env.stackLimit.toNat + 480 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M :=
    fun _ => hM
  replace hSC := fun (_ : True) => hSC
  rv_introT r2
  rv_symT hp stop [181] with [hL, hnS, hnC, hnP, hnT] using [hsc, hcol, hprod, hs3]
  · exact (hM trivial).2.2.1
  · exact (hM trivial).1.2.1
  · exact hSC trivial _ rfl rfl rfl
  all_goals
    have t480 := top_sub (top := top) (c := 18446744073709551136#64) (k := 480) rfl (by omega)
    have t456 := top_sub (top := top) (c := 18446744073709551160#64) (k := 456) rfl (by omega)
    have t432 := top_sub (top := top) (c := 18446744073709551184#64) (k := 432) rfl (by omega)
    have t408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
    have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
    have S0 : FormT env m1 (top + 18446744073709551136#64) := by unfold SPost SumArr3T.PostT at hret1_16; exact
        hret1_16.1
    obtain ⟨M1, -⟩ := fr_step (d := top + 18446744073709551136#64) hW hlim (hM trivial) hret1_14 ⟨by omega, by omega⟩
        (sum_out rfl) hret1_17 hret1_15
    have W1 : Windows env top m1 := hW.after M1.2.1 M1.1.1
    obtain ⟨C0, o2⟩ := col_form (d := top + 18446744073709551184#64) W1.next_ge W1 hlim h16 ⟨by omega, by omega⟩
      (by omega)
        hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩
    obtain ⟨M2, K2⟩ := fr_step (d := top + 18446744073709551184#64) hW hlim M1 hret2_14 ⟨by omega, by omega⟩ o2
        hret2_19 hret2_15
    have S0 := K2 _ S0 (by omega) (.inl (by omega))
    have W2 : Windows env top m2 := hW.after M2.2.1 M2.1.1
    obtain ⟨C1, o3⟩ := col_form (d := top + 18446744073709551208#64) W2.next_ge W2 hlim h16 ⟨by omega, by omega⟩
      (by omega)
        hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
    obtain ⟨M3, K3⟩ := fr_step (d := top + 18446744073709551208#64) hW hlim M2 hret3_14 ⟨by omega, by omega⟩ o3
        hret3_19 hret3_15
    have S0 := K3 _ S0 (by omega) (.inl (by omega))
    have C0 := K3 _ C0 (by omega) (.inl (by omega))
    have W3 : Windows env top m3 := hW.after M3.2.1 M3.1.1
    obtain ⟨C2, o4⟩ := col_form (d := top + 18446744073709551232#64) W3.next_ge W3 hlim h16 ⟨by omega, by omega⟩
      (by omega)
        hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩
    obtain ⟨M4, K4⟩ := fr_step (d := top + 18446744073709551232#64) hW hlim M3 hret4_14 ⟨by omega, by omega⟩ o4
        hret4_19 hret4_15
    have S0 := K4 _ S0 (by omega) (.inl (by omega))
  · exact s3_pre (hW.after M4.2.1 M4.1.1) hlim h16 (K4 _ C0 (by omega) (.inl (by omega)))
      (K4 _ C1 (by omega) (.inl (by omega))) C2 rfl rfl rfl
  · have S1 : FormT env m5 (top + 18446744073709551160#64) := by unfold SPost SumArr3T.PostT at hret5_16; exact
      hret5_16.1
    obtain ⟨M5, K5⟩ := fr_step (d := top + 18446744073709551160#64) hW hlim M4 hret5_14 ⟨by omega, by omega⟩ (sum_out
        rfl) hret5_17 hret5_15
    exact h90 _ _ rfl r8 hH r18 M5 (sums_of (K5 _ S0 (by omega) (.inl (by omega))) S1)

/-- The prologue's six saved words (instructions 1 to 6). -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)

/-- **The prologue**: the saved words. -/
theorem pro_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hS : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m (pro m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  have q8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have q16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have q24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  have q32 := top_sub (top := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
  have q40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have q48 := top_sub (top := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  refine ⟨?_, by unfold pro; simp only [MachineState.code_setMem], ?_, ?_⟩
  · unfold pro
    repeat refine Tactic.frame_store ?_ (by omega) (by omega)
    exact Tactic.frame_refl hnx
  · unfold pro
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · unfold pro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (repeat rw [get_ne (by omega)]) <;>
      rw [MachineState.getMem_setMem_eq]

/-- The first iterator's header at `top - 432` (instructions 42 to 44). -/
def st1 (M : MachineState) (top v : Word) : MachineState :=
  ((M.setMem (top + 18446744073709551184#64) v).setMem (top + 18446744073709551192#64) 0#64).setMem
    (top + 18446744073709551200#64) 3#64

/-- The second iterator at `top - 336`: its header and the two `Form`s' words from `top - 96` (instructions 56 to
    64). -/
def st2 (m1 M : MachineState) (top v w : Word) : MachineState :=
  ((((((((m1.setMem (top + 18446744073709551280#64) v).setMem (top + 18446744073709551288#64) 0#64).setMem
    (top + 18446744073709551296#64) w).setMem (top + 18446744073709551304#64)
    (M.getMem (top + 18446744073709551520#64))).setMem (top + 18446744073709551312#64)
    (M.getMem (top + 18446744073709551528#64))).setMem (top + 18446744073709551320#64)
    (M.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551328#64)
    (M.getMem (top + 18446744073709551544#64))).setMem (top + 18446744073709551336#64)
    (M.getMem (top + 18446744073709551552#64))).setMem (top + 18446744073709551344#64)
    (M.getMem (top + 18446744073709551560#64))

/-- **After the copy and the stores**: the saved words kept, `NEXT` no lower and the heap below it kept, the copied
    words read from `M`. -/
theorem cp_mem {m M m1 : MachineState} {top ret v w : Word} {regs R1 : Reg → Word}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hf : env.Frame (top + 18446744073709551136#64) (CopyOut R1 (st1 M top v)) (st1 M top v) m1)
    (r10 : R1 .x10 = top + 18446744073709551208#64) (r12 : R1 .x12 = 72#64)
    (hcp : ∀ k < (72#64).toNat, m1.getByte (top + 18446744073709551208#64 + BitVec.ofNat 64 k) =
      (st1 M top v).getByte (top + 18446744073709551448#64 + BitVec.ofNat 64 k))
    (hst : env.Static m1) (hc : m1.code = (st1 M top v).code) :
    MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m (st2 m1 M top v w) ∧
      (env.next M).toNat ≤ (env.next (st2 m1 M top v w)).toNat ∧
      (∀ x : Word, x.toNat < (env.next M).toNat → (st2 m1 M top v w).getMem x = M.getMem x) ∧
      (∀ y : Word, top.toNat - 408 ≤ y.toNat → y.toNat < top.toNat - 336 → y.toNat % 8 = 0 →
        (st2 m1 M top v w).getMem y = M.getMem (y + 240#64)) ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551192#64) = 0#64 ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551200#64) = 3#64 := by
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hn0 := hM.1.1
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have q168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have q424 := top_sub (top := top) (c := 18446744073709551192#64) (k := 424) rfl (by omega)
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have k1 : ∀ x : Word, (x.toNat < top.toNat - 432 ∨ top.toNat - 408 ≤ x.toNat) →
      (st1 M top v).getMem x = M.getMem x := fun x hx' => by unfold st1; repeat rw [get_ne (by omega)]
  have hn1 : env.next (st1 M top v) = env.next M := k1 _ (.inl (by omega))
  have hc1 : (st1 M top v).code = M.code := by unfold st1; simp only [MachineState.code_setMem]
  have M1 := FlushesBuildT.memOk_of_agree (F := 480) (K := 48) hM (Runtime.SavedT.slots_le) hlim (by omega) hn1
    hc1 fun x hx' => k1 x (by omega)
  have oc : ∀ x : Word, CopyOut R1 (st1 M top v) x → top.toNat - 408 ≤ x.toNat ∧ x.toNat < top.toNat - 336 :=
    fun x hx' => by
      unfold CopyOut DwordsOf InRange at hx'
      rw [r10, r12, toNat_alignToDword] at hx'
      simp only [BitVec.toNat_ofNat] at hx'
      omega
  have hx2 := hf.2.1
  have hnf := hf.1
  have kC : ∀ x : Word, (top.toNat - 480 ≤ x.toNat ∨ x.toNat < (env.next (st1 M top v)).toNat) →
      (x.toNat < top.toNat - 408 ∨ top.toNat - 336 ≤ x.toNat) → m1.getMem x = (st1 M top v).getMem x :=
    fun x l1 l2 => fkeep hf (by rcases l1 with h | h <;> omega) (by rcases l1 with h | h <;> omega)
      (fun e => by rw [e] at l1; rw [hn1] at l1; omega) fun h => by have := oc x h; omega
  have kp : ∀ x : Word, top.toNat - 480 ≤ x.toNat → ¬ CopyOut R1 (st1 M top v) x →
      m1.getMem x = (st1 M top v).getMem x := fun x l h =>
    fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at l; omega) h
  have hout : ∀ a, CopyOut R1 (st1 M top v) a → top.toNat - 480 ≤ a.toNat ∧ a.toNat + 48 < top.toNat :=
    fun a ha => by
      obtain ⟨h1, h2⟩ := oc a ha
      have h3 : 480 ≤ top.toNat := by omega
      clear * - h1 h2 h3
      omega
  have hk : ∀ a : Word, top + 18446744073709551136#64 ≤ a → ¬ CopyOut R1 (st1 M top v) a →
      m1.getMem a = (st1 M top v).getMem a := fun a ha h => kp a (by have := BitVec.le_def.1 ha; omega) h
  have M2 := (M1.call_at (K := 48) (F := 480) (Runtime.SavedT.slots_le) (by omega) hlim q480 hf hout hk
    (hc.trans hc1) hst).1
  have kF : ∀ x : Word, (x.toNat < top.toNat - 336 ∨ top.toNat - 264 ≤ x.toNat) →
      (st2 m1 M top v w).getMem x = m1.getMem x := fun x hx' => by
    have := top_sub (top := top) (c := 18446744073709551280#64) (k := 336) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
    have := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
    unfold st2; repeat rw [get_ne (by omega)]
  have hnF : env.next (st2 m1 M top v w) = env.next m1 := kF _ (.inl (by omega))
  have hcF : (st2 m1 M top v w).code = m1.code := by unfold st2; simp only [MachineState.code_setMem]
  refine ⟨FlushesBuildT.memOk_of_agree (F := 480) (K := 48) M2 (Runtime.SavedT.slots_le) hlim (by omega) hnF hcF
    fun x hx' => kF x (by omega), by rw [hnF, ← hn1]; exact hnf, fun x hx' => ?_, fun y l1 l2 l3 => ?_, ?_, ?_⟩
  · rw [kF x (.inl (by omega)), kC x (.inr (by rw [hn1]; exact hx')) (.inl (by omega)), k1 x (.inl (by omega))]
  · obtain ⟨j, hj⟩ : ∃ j, y.toNat = top.toNat - 408 + 8 * j := ⟨(y.toNat - (top.toNat - 408)) / 8, by omega⟩
    have ey : y = top + 18446744073709551208#64 + BitVec.ofNat 64 (8 * j) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
    have es : y + 240#64 = top + 18446744073709551448#64 + BitVec.ofNat 64 (8 * j) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)
    rw [kF y (.inl (by omega)), es, ey, SumFlatT.cp_word (n := 72) (by omega) (by omega) (by omega) (by omega)
      (by omega) hcp]
    exact k1 _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  · rw [kF _ (.inl (by omega)), kC _ (.inl (by omega)) (.inl (by omega))]
    unfold st1; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [kF _ (.inl (by omega)), kC _ (.inl (by omega)) (.inl (by omega))]
    unfold st1; rw [MachineState.getMem_setMem_eq]


/-- **A `Form` moved** from `M` to `Mf`: its header's words copied, the heap below `NEXT` in `M` kept. -/
theorem mv {M Mf : MachineState} {s d : Word} (hn : (env.next M).toNat ≤ (env.next Mf).toNat)
    (kH : ∀ x : Word, x.toNat < (env.next M).toNat → Mf.getMem x = M.getMem x) (h : FormT env M s)
    (hw : InWin env d 24) (hal : d.toNat % 8 = 0) (h0 : Mf.getMem d = M.getMem s)
    (h8 : Mf.getMem (d + 8#64) = M.getMem (s + 8#64)) (h16 : Mf.getMem (d + 16#64) = M.getMem (s + 16#64)) :
    FormT env Mf d :=
  (StateDerivedT.FormT.move h hn hw hal h0 h8 h16 fun x l1 l2 => kH x (by
    rcases h.foot with h' | ⟨-, h', -⟩ <;> omega)).1

/-- **The sum over the chain's precondition** after the copy and the stores: both iterators' alive ranges and
    their `Form`s. -/
theorem cp_sc {M Mf : MachineState} {top : Word} {R' : Reg → Word} (hW : Windows env top M)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next Mf).toNat)
    (kH : ∀ x : Word, x.toNat < (env.next M).toNat → Mf.getMem x = M.getMem x)
    (rA : ∀ y : Word, top.toNat - 408 ≤ y.toNat → y.toNat < top.toNat - 336 → y.toNat % 8 = 0 →
      Mf.getMem y = M.getMem (y + 240#64))
    (f0 : FormT env M (top + 18446744073709551448#64)) (f1 : FormT env M (top + 18446744073709551472#64))
    (f2 : FormT env M (top + 18446744073709551496#64)) (f3 : FormT env M (top + 18446744073709551520#64))
    (f4 : FormT env M (top + 18446744073709551544#64))
    (s0 : Mf.getMem (top + 18446744073709551192#64) = 0#64) (s1 : Mf.getMem (top + 18446744073709551200#64) = 3#64)
    (u0 : Mf.getMem (top + 18446744073709551288#64) = 0#64) (u1 : Mf.getMem (top + 18446744073709551296#64) = 2#64)
    (b0 : Mf.getMem (top + 18446744073709551304#64) = M.getMem (top + 18446744073709551520#64))
    (b1 : Mf.getMem (top + 18446744073709551312#64) = M.getMem (top + 18446744073709551528#64))
    (b2 : Mf.getMem (top + 18446744073709551320#64) = M.getMem (top + 18446744073709551536#64))
    (b3 : Mf.getMem (top + 18446744073709551328#64) = M.getMem (top + 18446744073709551544#64))
    (b4 : Mf.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551552#64))
    (b5 : Mf.getMem (top + 18446744073709551344#64) = M.getMem (top + 18446744073709551560#64))
    (r2 : R' .x2 = top + 18446744073709551136#64) (r10 : R' .x10 = top + 18446744073709551136#64)
    (r11 : R' .x11 = top + 18446744073709551184#64) : SCPre env R' Mf := by
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have elA : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 360 ≤ k → k ≤ 408 → k % 8 = 0 →
      FormT env M (top + (c + 240#64)) → FormT env Mf (top + c) := fun c k hc k1 k2 k3 hs => by
    have ec := top_sub (top := top) hc (by omega)
    have e8 : (top + c + 8#64).toNat = top.toNat - k + 8 := by rw [toNat_add_ofNat (by omega)]; omega
    have e16 : (top + c + 16#64).toNat = top.toNat - k + 16 := by rw [toNat_add_ofNat (by omega)]; omega
    refine mv hn kH hs (.inr ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_
    · rw [rA _ (by omega) (by omega) (by omega), BitVec.add_assoc]
    · rw [rA _ (by omega) (by omega) (by omega)]
      exact congrArg M.getMem (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add]; omega))
    · rw [rA _ (by omega) (by omega) (by omega)]
      exact congrArg M.getMem (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add]; omega))
  have elB : ∀ (d s : Word) (k : Nat), d.toNat = top.toNat - k → 288 ≤ k → k ≤ 312 → k % 8 = 0 → FormT env M s →
      Mf.getMem d = M.getMem s → Mf.getMem (d + 8#64) = M.getMem (s + 8#64) →
      Mf.getMem (d + 16#64) = M.getMem (s + 16#64) → FormT env Mf d := fun d s k hd k1 k2 k3 hs h0 h8 h16 =>
    mv hn kH hs (.inr ⟨by omega, by omega⟩) (by omega) h0 h8 h16
  unfold SCPre SumChainPartsT.PreT SumChainPartsT.IterF
  rw [r2, r10, r11]
  refine ⟨⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩, by omega, fun _ => ?_, fun _ => ?_⟩
  · rw [StateDerivedT.add_add (d := 18446744073709551192#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551200#64) rfl, s0, s1]
    refine ⟨by decide, by decide, fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [StateDerivedT.add_add (d := 18446744073709551208#64) rfl]; exact elA _ 408 rfl (by omega) le_rfl rfl f0
    · rw [StateDerivedT.add_add (d := 18446744073709551232#64) rfl]; exact elA _ 384 rfl (by omega) (by omega) rfl f1
    · rw [StateDerivedT.add_add (d := 18446744073709551256#64) rfl]; exact elA _ 360 rfl le_rfl (by omega) rfl f2
  · rw [StateDerivedT.add_add (d := 18446744073709551288#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551296#64) rfl, u0, u1]
    refine ⟨by decide, by decide, fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [StateDerivedT.add_add (d := 18446744073709551304#64) rfl]
      refine elB _ _ 312 (top_sub rfl (by omega)) (by omega) le_rfl rfl f3 b0 ?_ ?_
      · rw [StateDerivedT.add_add (d := 18446744073709551312#64) rfl,
          StateDerivedT.add_add (d := 18446744073709551528#64) rfl]; exact b1
      · rw [StateDerivedT.add_add (d := 18446744073709551320#64) rfl,
          StateDerivedT.add_add (d := 18446744073709551536#64) rfl]; exact b2
    · rw [StateDerivedT.add_add (d := 18446744073709551328#64) rfl]
      refine elB _ _ 288 (top_sub rfl (by omega)) le_rfl (by omega) rfl f4 b3 ?_ ?_
      · rw [StateDerivedT.add_add (d := 18446744073709551336#64) rfl,
          StateDerivedT.add_add (d := 18446744073709551552#64) rfl]; exact b4
      · rw [StateDerivedT.add_add (d := 18446744073709551344#64) rfl,
          StateDerivedT.add_add (d := 18446744073709551560#64) rfl]; exact b5

/-- The second iterator's words in `st2`. -/
theorem st2_rd {m1 M : MachineState} {top v w : Word} (ht : 480 ≤ top.toNat) :
    (st2 m1 M top v w).getMem (top + 18446744073709551288#64) = 0#64 ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551296#64) = w ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551304#64) = M.getMem (top + 18446744073709551520#64) ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551312#64) = M.getMem (top + 18446744073709551528#64) ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551320#64) = M.getMem (top + 18446744073709551536#64) ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551328#64) = M.getMem (top + 18446744073709551544#64) ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551552#64) ∧
      (st2 m1 M top v w).getMem (top + 18446744073709551344#64) = M.getMem (top + 18446744073709551560#64) := by
  have := top_sub (top := top) (c := 18446744073709551288#64) (k := 328) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551296#64) (k := 320) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551304#64) (k := 312) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551312#64) (k := 304) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551320#64) (k := 296) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551328#64) (k := 288) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551336#64) (k := 280) rfl (by omega)
  have := top_sub (top := top) (c := 18446744073709551344#64) (k := 272) rfl (by omega)
  unfold st2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)]))

set_option rv_sym.heap true in
/-- **From label 41** (pc 83): the first iterator's header at `top - 432`, the three `Form`s at `top - 168` to
    `top - 120` copied (`memcpy`) into its array at `top - 408`, the second iterator's header at `top - 336` and the
    two `Form`s at `top - 96` and `top - 72` stored into its array at `top - 312`, then `p65`. -/
theorem p41 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 480 + needM ≤ need) (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h65 : ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      (∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551136#64 →
        R' .x11 = top + 18446744073709551184#64 → SCPre env R' M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 131, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551136#64 → R .x8 = regs .x10 → Hi regs R → R .x18 = 5#64 →
      R .x19 = 2#64 → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M →
      FormT env M (top + 18446744073709551448#64) → FormT env M (top + 18446744073709551472#64) →
      FormT env M (top + 18446744073709551496#64) → FormT env M (top + 18446744073709551520#64) →
      FormT env M (top + 18446744073709551544#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 83, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 r8 hH r18 r19 hM f0 f1 f2 f3 f4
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
  · obtain ⟨M1, hn1, kH, rA, s0, s1⟩ := cp_mem (w := R .x19) hW h16 hlim (hM trivial) hret1_14 rfl rfl hret1_17
      hret1_15 hret1_19
    obtain ⟨u0, u1, b0, b1, b2, b3, b4, b5⟩ := st2_rd (m1 := m1) (M := M) (v := R .x20) (w := R .x19) (top := top)
      (by omega)
    refine h65 _ _ rfl r8 hH r18 M1 fun R' r2' r10' r11' => cp_sc hWM h16 hlim hn1 kH rA (f0 trivial) (f1 trivial)
      (f2 trivial) (f3 trivial) (f4 trivial) s0 s1 u0 (u1.trans r19) b0 b1 b2 b3 b4 b5 r2' r10' r11'

set_option rv_sym.heap true in
/-- **`flushes_deref` is total**, with 480 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)])
    {need needC needP needM needS needT needSS needA needB needMC needMM : Nat} (hnC : 480 + needC ≤ need)
    (hnP : 480 + needP ≤ need) (hnM : 480 + needM ≤ need) (hnS : 480 + needS ≤ need) (hnT : 480 + needT ≤ need)
    (hnSS : 480 + needSS ≤ need) (hnA : 480 + needA ≤ need) (hnB : 480 + needB ≤ need)
    (hnMC : 480 + needMC ≤ need) (hnMM : 480 + needMM ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    (hsc : SumChainPartsT.SpecT env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS)
    (hs3 : SumArr3T.SpecT env p L.sumArrFormN3.idx needT)
    (hss : StateStepFootT.SpecF env p L.stateStep.idx needSS)
    (halloc : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hbc : BytecodeT.SpecT env p L.bytecode.idx needB)
    (hmc : MemoryColsFootT.SpecF env p L.memoryCols.idx needMC)
    (hmem : MemoryFootT.SpecF env p L.memory.idx needMM)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecT env p i need := by
  have hsc' : HoldsT env p L.sumChainIntoIterFormN3IntoIterFormN2.idx needS (SCPre env) (SPost env)
      SumArr3T.OutT AbortStop := by unfold SCPre SPost; exact hsc
  have hs3' : HoldsT env p L.sumArrFormN3.idx needT (S3Pre env) (SPost env) SumArr3T.OutT AbortStop := by
    unfold S3Pre SPost; exact hs3
  have hss' : HoldsT env p L.stateStep.idx needSS (SSPre env) (SSPost env) PairT.OutT AbortStop := by
    unfold SSPre SSPost; exact hss
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hbc' : HoldsT env p L.bytecode.idx needB (FlushesSetT.BCPre env) (FlushesSetT.BCPost env) PairT.OutT
      AbortStop := by unfold FlushesSetT.BCPre FlushesSetT.BCPost; exact hbc
  have hmc' : HoldsT env p L.memoryCols.idx needMC (FlushesSetT.MCPre env) (FlushesSetT.MCPost env) PairT.OutT
      AbortStop := by unfold FlushesSetT.MCPre FlushesSetT.MCPost; exact hmc
  have hmem' : HoldsT env p L.memory.idx needMM (FlushesArithPartsT.MPre env) (FlushesArithPartsT.MPostF env)
      PairT.OutT AbortStop := by unfold FlushesArithPartsT.MPre FlushesArithPartsT.MPostF; exact hmem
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
  have hcw8 : inWindow (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo) 8 = true ∧
      (L.d_c8_aae89fc0.hi + L.d_c8_aae89fc0.lo).toNat % 8 = 0 := by
    have d0 := hpre_10.data_ok _ (hd _ (List.mem_cons_self ..) 0 (by simp [d_c8_aae89fc0_words]))
    simp only [Nat.mul_zero, BitVec.add_zero] at d0
    exact d0
  have hcw16 : inWindow (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo) 16 = true ∧
      (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat % 8 = 0 := by
    have hm : (L.d_c16_5ec0616d, d_c16_5ec0616d_words) ∈
        [(L.d_c8_aae89fc0, d_c8_aae89fc0_words), (L.d_c16_5ec0616d, d_c16_5ec0616d_words)] :=
      List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have d0 := hpre_10.data_ok _ (hd _ hm 0 (by simp [d_c16_5ec0616d_words]))
    have d1 := hpre_10.data_ok _ (hd _ hm 1 (by simp [d_c16_5ec0616d_words]))
    simp only [Nat.mul_zero, BitVec.add_zero] at d0
    have hlt := inWindow_iff.1 d1.1
    have hl0 := inWindow_iff.1 d0.1
    have e8 : (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo + BitVec.ofNat 64 (8 * 1)).toNat =
        (L.d_c16_5ec0616d.hi + L.d_c16_5ec0616d.lo).toNat + 8 := toNat_add_ofNat (by omega)
    rw [e8] at hlt
    exact ⟨inWindow_iff.2 (by omega), d0.2⟩
  have h193 := FlushesDerefTailT.p193 hp hL hnMC hmc' hcw16.1 hcw16.2 hk hstop hpre_3 hpre_10 hpre_9 hP hpre_2
  have h181 := FlushesDerefTailT.p181 hp hL hnMM hnP hmem' hprod hstop hpre_3 hpre_10 hpre_9 h193
  have h167 := FlushesDerefTailT.p167 hp hL hnMC hnP hmc' hprod hcw8.1 hcw8.2 hstop hpre_3 hpre_10 hpre_9 h181
  have h128 := FlushesDerefTailT.p128 hp hL hnB hnP hbc' hprod hstop hpre_3 hpre_10 hpre_9 h167
  have h103 := FlushesDerefTailT.p103 hp hL hnC hcol hstop hpre_3 hpre_10 hpre_9 h128
  have h90 := p90 hp hL hnSS hnA hss' hal' hpanic hstop hpre_3 hpre_10 hpre_9 h103
  have h65 := p65 hp hL hnS hnC hnP hnT hsc' hs3' hcol hprod hstop hpre_3 hpre_10 hpre_9 h90
  exact p41 hp hL hnM hcp hpre_3 hpre_10 hpre_9 h65 _ _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl M5 F0 F1
    F2 F3 F4

end Rv64mc.Proof.Layout.FlushesDerefT

/-- info: 'Rv64mc.Proof.Layout.FlushesDerefT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesDerefT.total
