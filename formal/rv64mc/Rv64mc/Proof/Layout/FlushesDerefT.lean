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
open Rv64mc.Gen.Verifier.Layout.FlushesDeref (Link tmpl)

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
theorem col_form {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {f : LeanVM.Protocol.Verifier.Form}
    (hW : Windows env top M) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hd : top.toNat - 480 ≤ d.toNat ∧ d.toNat + 24 ≤ top.toNat - 48) (hal : d.toNat % 8 = 0)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (e : FormIn (env.next M) (env.next M2) M2 d f) (a : TermAlT.FormAl M2 d) :
    FormT env M2 d ∧ ∀ x, Term.Out R' M x → d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 24 := by
  have hlay := env.layout
  have htl := hW.top_le
  refine ⟨TermAlT.formT_of e a hW.next_ge (Nat.le_refl _) hf.2.1 hW.heapEnd_le (.inr ⟨by omega, by omega⟩) hal,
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
    obtain ⟨C0, o2⟩ := col_form (d := top + 18446744073709551184#64) W1 hlim h16 ⟨by omega, by omega⟩ (by omega)
        hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩
    obtain ⟨M2, K2⟩ := fr_step (d := top + 18446744073709551184#64) hW hlim M1 hret2_14 ⟨by omega, by omega⟩ o2
        hret2_19 hret2_15
    have S0 := K2 _ S0 (by omega) (.inl (by omega))
    have W2 : Windows env top m2 := hW.after M2.2.1 M2.1.1
    obtain ⟨C1, o3⟩ := col_form (d := top + 18446744073709551208#64) W2 hlim h16 ⟨by omega, by omega⟩ (by omega)
        hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
    obtain ⟨M3, K3⟩ := fr_step (d := top + 18446744073709551208#64) hW hlim M2 hret3_14 ⟨by omega, by omega⟩ o3
        hret3_19 hret3_15
    have S0 := K3 _ S0 (by omega) (.inl (by omega))
    have C0 := K3 _ C0 (by omega) (.inl (by omega))
    have W3 : Windows env top m3 := hW.after M3.2.1 M3.1.1
    obtain ⟨C2, o4⟩ := col_form (d := top + 18446744073709551232#64) W3 hlim h16 ⟨by omega, by omega⟩ (by omega)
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

end Rv64mc.Proof.Layout.FlushesDerefT
