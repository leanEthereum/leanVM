/-
  Rv64mc.Proof.Layout.ProdF

  `prod` returns a `self` value for `add_scaled` (`AddScaledVals.SelfV`), its buffers allocated by the call:
  `ProdT.total`'s run again over `Form::term`'s functional contract (`TermF`), the monomial two registers' values,
  below `2^64`.

  ## Main definitions

  * `prodSpecF`

  ## Main results

  * `prodF`
-/

import Rv64mc.Proof.Layout.ProdT
import Rv64mc.Proof.Layout.TermF

namespace Rv64mc.Proof.Layout.ProdF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Constant
open Rv64mc.Gen.Verifier.Layout.Prod (Link tmpl)
open Rv64mc.Proof.Layout.Prod
open Rv64mc.Spec.Runtime (AllocPre AllocPost)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Layout.ConstantT (SretWin)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)

/-- **The functional total contract of `prod`**, with `need` bytes of stack: `ProdT.prodSpecT` with the result a
    `self` value. -/
def prodSpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => ColPre env regs m ∧ SretWin env regs m)
    (fun regs m _ m' => SelfV env (env.next m) (regs .x10) m'
      (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat).terms)
    Term.Out AbortStop

/-- `prodSpecF`, its postcondition sealed. -/
def prodSpecS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => ColPre env regs m ∧ SretWin env regs m)
    (fun regs m _ m' => Hide (SelfV env (env.next m) (regs .x10) m'
      (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat).terms))
    Term.Out AbortStop

theorem idx2 (a b : Word) : ∀ x ∈ [a.toNat, b.toNat], x < 2 ^ 64 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl)
  · exact a.isLt
  · exact b.isLt

set_option rv_sym.heap true in
theorem prodS (env : Env) (p : Lprog (Op Reg) Reg) (i need needG : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (halloc : AllocSpecT env p L.alloc.idx 0)
    (hgpow : GpowT.specT env p L.gpow.idx needG) (hterm : TermF.specS env p L.term.idx)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) (hn : 64 + needG ≤ need)
    (hn' : 64 + Spec.Layout.Term.need ≤ need) : prodSpecS env p i need := by
  have hal' : HoldsT env p L.alloc.idx 0 AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [66] with [hL, hn, hn'] using [hal', hgpow, hpanic]
  all_goals
    have h64 : env.stackLimit.toNat + 64 ≤ top.toNat := by
      have := hpre_3; simp only [Spec.Layout.Term.need] at hn'; omega
    have hr16 : (r1 .x10).toNat + 16 ≤ env.heapEnd.toNat := by
      have := hret1_14.2.1; simp only [BitVec.toNat_ofNat] at hret1_18; omega
    have hr1 : (r1 .x10).toNat < env.stackLimit.toNat := by have := env.layout; omega
  · exact absurd hc (by rw [BitVec.lt_def] at hc_2 ⊢; omega)
  · rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x11).toNat, (regs .x12).toNat] (Model.gpowRust (regs .x13))
      (env.next m) (r1 .x10) 2 (idx2 _ _)]
    · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
      all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len,
        List.length_map, List.length_cons, List.length_nil]
      · rv_mem; rfl
      · rv_mem; rfl
      · rv_mem; rfl
      · have := (env.next m1).isLt
        simp only [BitVec.toNat_ofNat] at hret1_18; omega
      · simp only [BitVec.toNat_ofNat] at hret1_18
        have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk2 with rfl | rfl
        · simp only [Nat.mul_zero, List.map_cons, List.getElem_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.add_zero]
          rw [keep4_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_ne (Tactic.ne_add (by decide)), MachineState.getMem_setMem_eq]
        · simp only [Nat.mul_one, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hr8 : (r1 .x10 + 8#64).toNat < env.stackLimit.toNat := by
            rw [Tactic.toNat_add_lit _ _ 8 rfl]; have := env.layout; omega
          rw [keep4_2 (r1 .x10 + 8#64) (Or.inl (by rv_mem; rw [Tactic.toNat_add_lit _ _ 8 rfl]; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr8)
              (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_eq]
    · have e : BitVec.ofNat 64 (regs .x13).toNat = regs .x13 := by simp
      simp only [Model.prodRust, e]
      have hmin : min (regs .x11).toNat (regs .x12).toNat = (regs .x11).toNat := by
        rw [BitVec.lt_def] at hc_2; omega
      have hmax : max (regs .x11).toNat (regs .x12).toNat = (regs .x12).toNat := by
        rw [BitVec.lt_def] at hc_2; omega
      rw [hmin, hmax]; exact hret1_16
  · rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x12).toNat, (regs .x11).toNat] (Model.gpowRust (regs .x13))
      (env.next m) (r1 .x10) 2 (idx2 _ _)]
    · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
      all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len,
        List.length_map, List.length_cons, List.length_nil]
      · rv_mem; rfl
      · rv_mem; rfl
      · rv_mem; rfl
      · have := (env.next m1).isLt
        simp only [BitVec.toNat_ofNat] at hret1_18; omega
      · simp only [BitVec.toNat_ofNat] at hret1_18
        have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk2 with rfl | rfl
        · simp only [Nat.mul_zero, List.map_cons, List.getElem_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.add_zero]
          rw [keep5_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_ne (Tactic.ne_add (by decide)), MachineState.getMem_setMem_eq]
        · simp only [Nat.mul_one, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hr8 : (r1 .x10 + 8#64).toNat < env.stackLimit.toNat := by
            rw [Tactic.toNat_add_lit _ _ 8 rfl]; have := env.layout; omega
          rw [keep5_2 (r1 .x10 + 8#64) (Or.inl (by rv_mem; rw [Tactic.toNat_add_lit _ _ 8 rfl]; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr8)
              (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_eq]
    · have e : BitVec.ofNat 64 (regs .x13).toNat = regs .x13 := by simp
      simp only [Model.prodRust, e]
      have hmin : min (regs .x11).toNat (regs .x12).toNat = (regs .x12).toNat := by
        rw [BitVec.lt_def] at hc; omega
      have hmax : max (regs .x11).toNat (regs .x12).toNat = (regs .x11).toNat := by
        rw [BitVec.lt_def] at hc; omega
      rw [hmin, hmax]; exact hret1_16
  · have hab : regs .x12 = regs .x11 := BitVec.le_antisymm hc_2 hc
    rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x12).toNat, (regs .x11).toNat] (Model.gpowRust (regs .x13))
      (env.next m) (r1 .x10) 2 (idx2 _ _)]
    · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
      all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len,
        List.length_map, List.length_cons, List.length_nil]
      · rv_mem; rfl
      · rv_mem; rfl
      · rv_mem; rfl
      · have := (env.next m1).isLt
        simp only [BitVec.toNat_ofNat] at hret1_18; omega
      · simp only [BitVec.toNat_ofNat] at hret1_18
        have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk2 with rfl | rfl
        · simp only [Nat.mul_zero, List.map_cons, List.getElem_cons_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
            BitVec.add_zero]
          rw [keep6_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_ne (Tactic.ne_add (by decide)), MachineState.getMem_setMem_eq]
        · simp only [Nat.mul_one, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero,
            BitVec.ofNat_toNat, BitVec.setWidth_eq]
          have hr8 : (r1 .x10 + 8#64).toNat < env.stackLimit.toNat := by
            rw [Tactic.toNat_add_lit _ _ 8 rfl]; have := env.layout; omega
          rw [keep6_2 (r1 .x10 + 8#64) (Or.inl (by rv_mem; rw [Tactic.toNat_add_lit _ _ 8 rfl]; omega))]
          repeat rw [MachineState.getMem_setMem_ne
            (Tactic.ne_of_off_stack (Or.inl hr8)
              (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
          rw [MachineState.getMem_setMem_eq, hab]
    · have e : BitVec.ofNat 64 (regs .x13).toNat = regs .x13 := by simp
      simp only [Model.prodRust, e]
      have hmin : min (regs .x11).toNat (regs .x12).toNat = (regs .x12).toNat := by rw [hab]; simp
      have hmax : max (regs .x11).toNat (regs .x12).toNat = (regs .x11).toNat := by rw [hab]; simp
      rw [hmin, hmax]; exact hret1_16

theorem prodF (env : Env) (p : Lprog (Op Reg) Reg) (i need needG : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (halloc : AllocSpecT env p L.alloc.idx 0)
    (hgpow : GpowT.specT env p L.gpow.idx needG) (hterm : TermF.specF env p L.term.idx)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) (hn : 64 + needG ≤ need)
    (hn' : 64 + Spec.Layout.Term.need ≤ need) : prodSpecF env p i need :=
  Isa.TContract.mono (prodS env p i need needG L hp hL halloc hgpow (TermF.specS_of hterm) hpanic hn hn')
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hide_iff.1 hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.ProdF

/-- info: 'Rv64mc.Proof.Layout.ProdF.prodF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ProdF.prodF
