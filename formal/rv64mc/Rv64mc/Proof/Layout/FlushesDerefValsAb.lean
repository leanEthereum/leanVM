/-
  Rv64mc.Proof.Layout.FlushesDerefValsAb

  `FlushesDerefVals` at a bound: the parts of `flushes_deref`'s functional proof that touch the `Flushes`' value,
  with every region at or above a bound `N0` (`FlushesAbove.FlushesAb`). `state_step`'s, `memory`'s contracts at a
  bound sealed for the executor (`SSPreD`, `MPreN`); the value kept by a builder into a slot (`fl_callN`,
  `fl_keepPN`); `bytecode`'s precondition at a bound after the copy into the block (`cpb_valsN`); `memory`'s from its
  total one (`mem_preN`); the result moved to `sret` (`fin_flushesN`). The parts that never touch the value (`SV`,
  `fv_call`, `sv_fl`, `sv_b`, `cpb_vals`, `mem_preF`) are `FlushesDerefVals`'.

  ## Main definitions

  * `SSPreD`, `SSPostD`, `MPreN`, `MPostN`

  ## Main results

  * `ss_specD`, `fl_callN`, `fl_keepPN`, `cpb_valsN`, `mem_specN`, `mPostN_elim`, `mem_preN`, `fin_flushesN`
-/

import Rv64mc.Proof.Layout.FlushesDerefVals
import Rv64mc.Proof.Layout.FlushesBuildAb
import Rv64mc.Proof.Layout.MemoryAb
import Rv64mc.Proof.Layout.StateStepAb
import Rv64mc.Proof.Layout.StateStepFootT

namespace Rv64mc.Proof.Layout.FlushesDerefValsAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne)
open Rv64mc.Proof.Layout.FlushesInBuild (keep_call)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF)
open Rv64mc.Proof.Layout.FlushesBuildAb (BCPreN)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb flushesAb_keep flushesAb_move)
open Rv64mc.Proof.Layout.FlushesDerefBaseT (PreT cs self_nat cpo)
open Rv64mc.Proof.Layout.FlushesDerefTailT (cpb fnat cpb_keep)
open Rv64mc.Proof.Layout.FlushesDerefVals (SV tout DVals5 cpb_vals mem_preF)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## `state_step` -/

/-- `state_step`'s precondition at a bound at `{}` and its total one, sealed so that the executor leaves them as one
    goal. -/
@[irreducible] def SSPreD (env : Env) (N : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateStepAb.PreN env N {} regs m ∧ StateStepT.PreT env regs m

/-- `state_step`'s postcondition at a bound at `{}` and its footprint one, sealed so that the executor keeps them as
    one hypothesis. -/
@[irreducible] def SSPostD (env : Env) (N : Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  StateStepAb.PostN env N {} regs m r' m' ∧ StateStepFootT.PostF env regs m r' m'

theorem ss_specD {p : Lprog (Op Reg) Reg} {i need : Nat} (h : StateStepAb.SpecN env p i need)
    (h' : StateStepFootT.SpecF env p i need) (N : Nat) :
    HoldsT env p i need (SSPreD env N) (SSPostD env N) PairT.OutT AbortStop := by
  unfold SSPreD SSPostD; exact (h N {}).and_both h'

/-! ## The `Flushes`' value across a builder -/

/-- **`FlAb` kept by a builder into `d`**, a frame slot at or above `top - 264` or a word in `[N, NEXT)`. -/
theorem fl_callN {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes} {N0 N : Nat}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 264 ≤ d.toNat ∨ (N ≤ d.toNat ∧ d.toNat + 24 ≤ (env.next M).toNat))
    (hN : N ≤ (env.next M).toNat)
    (hv : FlAb env N0 N M (top + 18446744073709551184#64) fl) :
    FlAb env N0 N M2 (top + 18446744073709551184#64) fl := by
  have hlay := env.layout
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  refine hv.keep (fun x hx => keep_call hf (by omega) (.inr (by omega)) fun h => ?_)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => ?_
  · have := tout r10 _ h; rcases hd with hd | hd <;> omega
  · have := tout r10 _ h; rcases hd with hd | hd <;> omega

/-- **A `Flushes`' value at `N0` kept by a builder into a frame slot `d`** at or above `top - 264`. -/
theorem fl_keepPN {M M2 : MachineState} {top d : Word} {R' : Reg → Word} {fl : Flushes} {N0 : Nat}
    (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551136#64) (Term.Out R' M) M M2) (r10 : R' .x10 = d)
    (hd : top.toNat - 264 ≤ d.toNat) (hF : FlushesFormT env M (top + 18446744073709551184#64))
    (hv : FlushesAb env N0 M (top + 18446744073709551184#64) fl) :
    FlushesAb env N0 M2 (top + 18446744073709551184#64) fl := by
  have hlay := env.layout
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  have x2 := hf.2.1
  exact flushesAb_keep hF.1 hF.2.1 hv hf.1
    (fun x hx => keep_call hf (by omega) (.inr hx) fun h => by have := tout r10 _ h; have := hf.1; omega)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => by have := tout r10 _ h; omega

/-! ## The block and `bytecode` -/

/-- **After the copy into the block**, at a bound: `FlushesDerefVals.cpb_vals` with `self` holding `fl` at `N0`. -/
theorem cpb_valsN {m m0 M : MachineState} {top ret B lo v : Word} {regs : Reg → Word} {N0 N : Nat} {fl : Flushes}
    {f0 f1 f2 f3 f4 : Form} (hv5 : v = 5#64)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M)
    (b1 : N ≤ B.toNat) (b3 : B.toNat + 120 ≤ (env.next M).toNat) (hlo : B.toNat + 120 ≤ lo.toNat)
    (hfl : FlAb env N0 N M (top + 18446744073709551184#64) fl) (hN0 : N0 ≤ (env.next M).toNat)
    (hV : DVals5 env M B top lo f0 f1 f2 f3 f4)
    (hBC : ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      R' .x13 = top + 18446744073709551400#64 → FlushesSetT.BCPre env R' (cpb M B top v)) :
    ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551136#64 → R' .x10 = top + 18446744073709551184#64 →
      R' .x13 = top + 18446744073709551400#64 → BCPreN env N0 fl [f0, f1, f2, f3, f4] R' (cpb M B top v) := by
  intro R' r2 r10 r13
  have h := cpb_vals hv5 hW hlim hM hF b1 b3 hlo hfl.toIn hV hBC R' r2 r10 r13
  have hlay := env.layout
  have htl := hW.top_le
  have hx := hM.1.2.1
  have hFN := hF.2.2
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  obtain ⟨t264, t256, t248, t240, t232, t224, t216, t208, t200, t192, t184, t176⟩ := fnat (top := top) (by omega)
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 216 ≤ x.toNat ∧ x.toNat < top.toNat - 192)) → (cpb M B top v).getMem x = M.getMem x :=
    fun x hx' => cpb_keep hB120 (by omega) hx'
  have hn : env.next (cpb M B top v) = env.next M := kp _ (by omega)
  unfold BCPreF at h
  unfold BCPreN BytecodeAb.PreN
  refine ⟨h, ?_, by rw [hn]; exact hN0⟩
  rw [r10]
  exact (hfl.keep (fun x hx' => kp x (by omega)) fun b l1 l2 => kp b (by omega)).get (by rw [hn]; exact hFN.2)

/-! ## `memory` -/

/-- `memory`'s precondition at a bound and its total one, sealed so that the executor leaves them as one goal. -/
@[irreducible] def MPreN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  MemoryAb.PreN env N fl addr c vals regs m ∧ MemoryT.PreT env regs m

/-- `memory`'s postcondition at a bound and its footprint one, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def MPostN (env : Env) (N : Nat) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  MemoryAb.PostN env N fl addr vals regs m r' m' ∧ MemoryFootT.PostF env regs m r' m'

theorem mem_specN {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemoryAb.SpecN env p i need)
    (h' : MemoryFootT.SpecF env p i need) (N : Nat) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) :
    HoldsT env p i need (MPreN env N fl addr c vals) (MPostN env N fl addr vals) PairT.OutT AbortStop := by
  unfold MPreN MPostN; exact (h N fl addr c vals).and_both h'

theorem mPostN_elim {N : Nat} {fl : Flushes} {addr : Form} {vals : List Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : MPostN env N fl addr vals regs m r' m') :
    FlushesAb env N m' (regs .x10) (Model.FlushesRust.memory fl addr (regs .x12).toNat vals) ∧
      FlushesFormT env m' (regs .x10) ∧ PairFootT.Grows env m m' (regs .x10) := by
  unfold MPostN MemoryAb.PostN MemoryFootT.PostF at h
  exact ⟨h.1.2, h.2.1.1, h.2.2⟩

/-- **`memory`'s precondition at a bound** at the call: `FlushesDerefVals.mem_preF` with `self` holding `fl` at `N`,
    `N` at most `NEXT`. -/
theorem mem_preN {M : MachineState} {top n : Word} {R' : Reg → Word} {N : Nat} {fl : Flushes} {addr s0 s1 : Form}
    {c : Nat} (ht : 480 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) (h0 : MemoryT.PreT env R' M)
    (hv : FlushesAb env N M (top + 18446744073709551184#64) fl) (hN : N ≤ (env.next M).toNat)
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551424#64) addr) (hS : SV top n M s0 s1)
    (hn : n.toNat ≤ (env.next M).toNat)
    (r10 : R' .x10 = top + 18446744073709551184#64) (r11 : R' .x11 = top + 18446744073709551424#64)
    (r12 : (R' .x12).toNat = c) (r13 : R' .x13 = top + 18446744073709551136#64) :
    MPreN env N fl addr c [s0, s1] R' M := by
  have h := mem_preF ht htl h0 hv.toIn hA hS hn r10 r11 r12 r13
  unfold FlushesDerefVals.MPreF at h
  unfold MPreN MemoryAb.PreN
  exact ⟨⟨h.1, by rw [r10]; exact hv, hN⟩, h.2⟩

/-! ## The return -/

/-- **The return's value**, at a bound: `self` copied to `sret` holds what `self` held, at `N0`. -/
theorem fin_flushesN {m m0 M : MachineState} {top ret : Word} {regs : Reg → Word} {N N0 : Nat} {fl : Flushes}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 480 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top)
    (hM : MemOk env top Tactic.F cs [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20] m M)
    (hF : FInv env m0 (top + 18446744073709551184#64) N M)
    (hv : FlushesAb env N0 M (top + 18446744073709551184#64) fl) :
    FlushesAb env N0 (cpo M (regs .x10) top) (regs .x10) fl := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q432, q480⟩ := self_nat (top := top) (by omega)
  set d := regs .x10 with hd
  have a8 : (d + 8#64).toNat = d.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  have a24 : (d + 24#64).toNat = d.toNat + 24 := toNat_add_ofNat (by omega)
  have a32 : (d + 32#64).toNat = d.toNat + 32 := toNat_add_ofNat (by omega)
  have a40 : (d + 40#64).toNat = d.toNat + 40 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 48 ≤ x.toNat) → (cpo M d top).getMem x = M.getMem x :=
    fun x hx => by unfold cpo; repeat rw [get_ne (by omega)]
  have hn : env.next (cpo M d top) = env.next M := gM _ (.inl (by omega))
  have e : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have hM1 := hM.1
  refine flushesAb_move hF.1.1 hF.1.2.1 hv (by rw [hn]) (fun x hx => gM x (.inl (by have := hM1.2.1; omega)))
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cpo; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; rw [MachineState.getMem_setMem_eq]; rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpo; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl

end Rv64mc.Proof.Layout.FlushesDerefValsAb

/--
info: 'Rv64mc.Proof.Layout.FlushesDerefValsAb.fin_flushesN' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Layout.FlushesDerefValsAb.fin_flushesN
