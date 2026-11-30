/-
  Rv64mc.Proof.Layout.FlushesArithValsAb

  `FlushesArithVals` at a bound: the parts of `flushes_arith`'s (188) functional proof that touch the `Flushes`'
  value, with every region at or above a bound `N0` (`FlushesAbove.FlushesAb`, `FlAb`). `state_step`'s contract at
  the bound of `NEXT` at its call, sealed for the executor (`SSPreE`); the value kept by a call (`fl_outN`);
  `bytecode`'s precondition at a bound after the operands' stores (`cpB_valsN`); `memory`'s from its total one
  (`mem_preN`, over `FlushesDerefValsAb.MPreN`); the result moved to `sret` (`fin_flushesN`). The parts that never
  touch the value are `FlushesArithVals`'.

  ## Main definitions

  * `SSPreE`, `SSPostE`

  ## Main results

  * `ss_specE`, `fl_outN`, `cpB_valsN`, `mem_preN`, `fin_flushesN`
-/

import Rv64mc.Proof.Layout.FlushesArithVals
import Rv64mc.Proof.Layout.FlushesDerefValsAb

namespace Rv64mc.Proof.Layout.FlushesArithValsAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesInBuild (keep_call)
open Rv64mc.Proof.Layout.FlushesBuildF (BCPreF)
open Rv64mc.Proof.Layout.FlushesBuildAb (BCPreN)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb FlAb flushesAb_move)
open Rv64mc.Proof.Layout.FlushesDerefValsAb (SSPreD SSPostD MPreN)
open Rv64mc.Proof.Layout.FlushesArithBaseT (Base self cs)
open Rv64mc.Proof.Layout.FlushesArithT (cpB)
open Rv64mc.Proof.Layout.FlushesArithPartsT (PreT cpS)
open Rv64mc.Proof.Layout.FlushesArithVals (cpB_keep cpB_vals mem_preF)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## `state_step` -/

/-- `state_step`'s precondition at `{}` at the bound of `NEXT` at its call, sealed so that the executor leaves it as
    one goal. -/
@[irreducible] def SSPreE (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SSPreD env (env.next m).toNat regs m

/-- `state_step`'s postcondition at `{}` at the bound of `NEXT` at its call, sealed so that the executor keeps it as
    one hypothesis. -/
@[irreducible] def SSPostE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  SSPostD env (env.next m).toNat regs m r' m'

/-- **The bound chosen by the state**: `state_step`'s contract at the bound of `NEXT` at its call. -/
theorem ss_specE {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ N, HoldsT env p i need (SSPreD env N) (SSPostD env N) PairT.OutT AbortStop) :
    HoldsT env p i need (SSPreE env) (SSPostE env) PairT.OutT AbortStop := by
  unfold SSPreE SSPostE
  exact fun Q ret top rest regs m hpre => h (env.next m).toNat Q ret top rest regs m hpre

/-! ## Values across a call -/

/-- **`FlAb` kept by a call from `top - 384`** whose writes lie at or above `self`'s end, or in the heap at or above
    `N`. -/
theorem fl_outN {M M2 : MachineState} {top : Word} {out : Word → Prop} {fl : Flushes} {N0 N : Nat}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551232#64) out M M2) (hN : N ≤ (env.next M).toNat)
    (ho : ∀ x, out x → top.toNat - 328 ≤ x.toNat ∨ (N ≤ x.toNat ∧ x.toNat < top.toNat - 384))
    (hv : FlAb env N0 N M (self top) fl) : FlAb env N0 N M2 (self top) fl := by
  have hlay := env.layout
  have t384 := top_sub (top := top) (c := 18446744073709551232#64) (k := 384) rfl (by omega)
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  have x2 := hf.2.1
  have n2 := hf.1
  refine hv.keep (fun x hx => keep_call hf (by omega) (.inr (by omega)) fun h => ?_)
    fun b l1 l2 => keep_call hf (by omega) (.inl (by omega)) fun h => ?_
  · have := ho x h; omega
  · have := ho b h; omega

/-! ## The block and `bytecode` -/

/-- **After the operands' stores**, at a bound: `FlushesArithVals.cpB_vals` with `self` holding `fl` at `N0`. -/
theorem cpB_valsN {M m1 m2 : MachineState} {top B lo : Word} {N0 N : Nat} {fl : Flushes} {f0 f1 f2 f3 f4 : Form}
    (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (hBE : B.toNat + 120 ≤ env.heapEnd.toNat) (hNB : N ≤ B.toNat) (hlo : B.toNat + 120 ≤ lo.toNat)
    (hN2 : N ≤ (env.next m2).toNat) (hn1 : (env.next M).toNat ≤ (env.next m1).toNat)
    (hn2 : (env.next m1).toNat ≤ (env.next m2).toNat) (hx2 : (env.next m2).toNat ≤ env.heapEnd.toNat)
    (hfl : FlAb env N0 N m2 (self top) fl) (hN0 : N0 ≤ (env.next m2).toNat)
    (v0 : FormIn lo (env.next m2) m2 B f0) (v1 : FormIn lo (env.next M) M (top + 18446744073709551504#64) f1)
    (v2 : FormIn lo (env.next M) M (top + 18446744073709551528#64) f2)
    (v3 : FormIn lo (env.next m1) m1 (top + 18446744073709551552#64) f3)
    (v4 : FormIn lo (env.next m2) m2 (top + 18446744073709551312#64) f4)
    (kM : ∀ x : Word, x.toNat < (env.next M).toNat → m2.getMem x = M.getMem x)
    (k1 : ∀ x : Word, x.toNat < (env.next m1).toNat → m2.getMem x = m1.getMem x)
    (hBC : ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
      R .x13 = top + 18446744073709551288#64 → FlushesArithT.BPre env R (cpB m2 top B
      (M.getMem (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551512#64))
      (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64))
      (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))
      (m1.getMem (top + 18446744073709551552#64)) (m1.getMem (top + 18446744073709551560#64))
      (m1.getMem (top + 18446744073709551568#64)) (m2.getMem (top + 18446744073709551312#64))
      (m2.getMem (top + 18446744073709551320#64)) (m2.getMem (top + 18446744073709551328#64)))) :
    ∀ R : Reg → Word, R .x2 = top + 18446744073709551232#64 → R .x10 = self top →
      R .x13 = top + 18446744073709551288#64 → BCPreN env N0 fl [f0, f1, f2, f3, f4] R (cpB m2 top B
      (M.getMem (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551512#64))
      (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64))
      (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))
      (m1.getMem (top + 18446744073709551552#64)) (m1.getMem (top + 18446744073709551560#64))
      (m1.getMem (top + 18446744073709551568#64)) (m2.getMem (top + 18446744073709551312#64))
      (m2.getMem (top + 18446744073709551320#64)) (m2.getMem (top + 18446744073709551328#64))) := by
  intro R r2 r10 r13
  have h := cpB_vals hlim htl hBE hNB hlo hN2 hn1 hn2 hx2 hfl.toIn v0 v1 v2 v3 v4 kM k1 hBC R r2 r10 r13
  have hlay := env.layout
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  have e := FlushesArithBaseT.self_toNat (top := top) (by omega)
  set X := cpB m2 top B (M.getMem (top + 18446744073709551504#64)) (M.getMem (top + 18446744073709551512#64))
    (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551528#64))
    (M.getMem (top + 18446744073709551536#64)) (M.getMem (top + 18446744073709551544#64))
    (m1.getMem (top + 18446744073709551552#64)) (m1.getMem (top + 18446744073709551560#64))
    (m1.getMem (top + 18446744073709551568#64)) (m2.getMem (top + 18446744073709551312#64))
    (m2.getMem (top + 18446744073709551320#64)) (m2.getMem (top + 18446744073709551328#64)) with hX
  have kp : ∀ x : Word, ¬ ((B.toNat + 24 ≤ x.toNat ∧ x.toNat < B.toNat + 120) ∨
      (top.toNat - 328 ≤ x.toNat ∧ x.toNat < top.toNat - 304)) → X.getMem x = m2.getMem x :=
    fun x hx => cpB_keep hB120 (by omega) hx
  have hn : env.next X = env.next m2 := kp _ (by omega)
  unfold BCPreF at h
  unfold BCPreN BytecodeAb.PreN
  refine ⟨h, ?_, by rw [hn]; exact hN0⟩
  rw [r10]
  exact (hfl.keep (fun x hx => kp x (by omega)) fun b l1 l2 => kp b (by omega)).get (by rw [hn]; exact hN2)

/-! ## `memory` -/

/-- **`memory`'s precondition at a bound** at the call: `FlushesArithVals.mem_preF` with `self` holding `fl` at `N`,
    `N` at most `NEXT`. -/
theorem mem_preN {M : MachineState} {top : Word} {R' : Reg → Word} {N : Nat} {fl : Flushes} {addr r0 r1 : Form}
    (ht : 384 ≤ top.toNat) (h0 : MemoryT.PreT env R' M) (hv : FlushesAb env N M (self top) fl)
    (hN : N ≤ (env.next M).toNat)
    (hA : FormIn 0#64 (env.next M) M (top + 18446744073709551552#64) addr)
    (w0 : FormIn 0#64 (env.next M) M (top + 18446744073709551312#64) r0)
    (w1 : FormIn 0#64 (env.next M) M (top + 18446744073709551336#64) r1)
    (r10 : R' .x10 = self top) (r11 : R' .x11 = top + 18446744073709551552#64)
    (r12 : (R' .x12).toNat = 11) (r13 : R' .x13 = top + 18446744073709551312#64) :
    MPreN env N fl addr 11 [r0, r1] R' M := by
  have h := mem_preF ht h0 hv.toIn hA w0 w1 r10 r11 r12 r13
  unfold FlushesDerefVals.MPreF at h
  unfold MPreN MemoryAb.PreN
  exact ⟨⟨h.1, by rw [r10]; exact hv, hN⟩, h.2⟩

/-! ## The return -/

/-- **The return's value**, at a bound: `self` copied to `sret` holds what `self` held, at `N0`. -/
theorem fin_flushesN {m M : MachineState} {top ret : Word} {regs : Reg → Word} {N0 : Nat} {fl : Flushes}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 384 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hB : Base env ret top regs m M) (hv : FlushesAb env N0 M (self top) fl) :
    FlushesAb env N0 (cpS M top (regs .x10)) (regs .x10) fl := by
  obtain ⟨⟨ha1, ha2⟩, hal⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have q376 := FlushesArithBaseT.self_toNat (top := top) (by omega)
  set d := regs .x10 with hd
  have a8 : (d + 8#64).toNat = d.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (d + 16#64).toNat = d.toNat + 16 := toNat_add_ofNat (by omega)
  have a24 : (d + 24#64).toNat = d.toNat + 24 := toNat_add_ofNat (by omega)
  have a32 : (d + 32#64).toNat = d.toNat + 32 := toNat_add_ofNat (by omega)
  have a40 : (d + 40#64).toNat = d.toNat + 40 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, (x.toNat < d.toNat ∨ d.toNat + 48 ≤ x.toNat) → (cpS M top d).getMem x = M.getMem x :=
    fun x hx => by unfold cpS; repeat rw [get_ne (by omega)]
  have hn : env.next (cpS M top d) = env.next M := gM _ (.inl (by omega))
  have e : ∀ c k : Word, top + c + k = top + (c + k) := fun c k => BitVec.add_assoc ..
  have hM1 := hB.1.1
  have hF := hB.2.1
  refine flushesAb_move hF.1 hF.2.1 hv (by rw [hn]) (fun x hx => gM x (.inl (by have := hM1.2.1; omega)))
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cpS; repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpS; rw [MachineState.getMem_setMem_eq]; rfl
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl
  · rw [e]; unfold cpS; (repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])); rfl

end Rv64mc.Proof.Layout.FlushesArithValsAb

/--
info: 'Rv64mc.Proof.Layout.FlushesArithValsAb.fin_flushesN' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Layout.FlushesArithValsAb.fin_flushesN
