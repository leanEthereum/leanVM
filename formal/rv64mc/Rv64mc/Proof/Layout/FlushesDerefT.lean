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

end Rv64mc.Proof.Layout.FlushesDerefT
