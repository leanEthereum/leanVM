/-
  Rv64mc.Proof.Layout.ColF

  `constant` and `col` return `self` values for `add_scaled` (`AddScaledVals.SelfV`), their buffers allocated by
  the call. `constant`'s one monomial is empty, so its total contract's `FormIn` is one (`selfV_of_nil`); `col`'s is
  `[index]`: `ColT.total`'s run again over `Form::term`'s functional contract (`TermF`), the index a register's
  value, below `2^64`.

  ## Main definitions

  * `constantSpecF`, `colSpecF`

  ## Main results

  * `selfV_of_nil`, `constantF`, `colF`
-/

import Rv64mc.Proof.Layout.ColT
import Rv64mc.Proof.Layout.TermF

namespace Rv64mc.Proof.Layout.ColF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Constant
open Rv64mc.Spec.Runtime (AllocPre AllocPost)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Layout.ConstantT (SretWin)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Gen.Verifier.Layout.Col (Link tmpl)

variable {env : Env}

/-- **A `Form` whose monomials are all empty is a `self` value.** -/
theorem selfV_of_nil {lo a : Word} {M : MachineState} {ts : List (List Nat × E)}
    (h : FormIn lo (env.next M) M a ⟨ts⟩) (hn : ∀ t ∈ ts, t.1 = []) : SelfV env lo a M ts := by
  refine ⟨h, fun t ht => ?_⟩
  have e := hn _ (List.getElem_mem ht)
  unfold AddScaledVals.Sep
  rw [e]
  exact ⟨by simp, .inl rfl⟩

/-- **The functional total contract of `constant`**: `ConstantT.specT` with the result a `self` value. -/
def constantSpecF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ value, HoldsT env p i need (fun regs m => Pre env value regs m ∧ SretWin env regs m)
    (fun regs m _ m' => SelfV env (env.next m) (regs .x10) m' (Model.constantRust value).terms) Term.Out AbortStop

theorem constantF {p : Lprog (Op Reg) Reg} {i : Nat} (h : ConstantT.specT env p i) : constantSpecF env p i :=
  fun value => Isa.TContract.mono (h value) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, selfV_of_nil hP (by simp [Model.constantRust])⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **The functional total contract of `col`**, with `need` bytes of stack: `ColT.colSpecT` with the result a `self`
    value. -/
def colSpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => ColPre env regs m ∧ SretWin env regs m)
    (fun regs m _ m' => SelfV env (env.next m) (regs .x10) m' (Model.colRust (regs .x11).toNat (regs .x12).toNat).terms)
    Term.Out AbortStop

/-- `colSpecF`, its postcondition sealed. -/
def colSpecS (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => ColPre env regs m ∧ SretWin env regs m)
    (fun regs m _ m' =>
      Hide (SelfV env (env.next m) (regs .x10) m' (Model.colRust (regs .x11).toNat (regs .x12).toNat).terms))
    Term.Out AbortStop

set_option rv_sym.heap true in
theorem colS (env : Env) (p : Lprog (Op Reg) Reg) (i need needG : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (halloc : AllocSpecT env p L.alloc.idx 0)
    (hgpow : GpowT.specT env p L.gpow.idx needG) (hterm : TermF.specS env p L.term.idx)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) (hn : 64 + needG ≤ need)
    (hn' : 64 + Spec.Layout.Term.need ≤ need) : colSpecS env p i need := by
  have hal' : HoldsT env p L.alloc.idx 0 AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [50] with [hL, hn, hn'] using [hal', hgpow, hpanic]
  have h64 : env.stackLimit.toNat + 64 ≤ top.toNat := by
    have := hpre_3; simp only [Spec.Layout.Term.need] at hn'; omega
  have hr1 : (r1 .x10).toNat < env.stackLimit.toNat := by
    have := hret1_14.2.1; have := env.layout; simp only [BitVec.toNat_ofNat] at hret1_18; omega
  rv_symT hp with [hL, hn, hn'] using [hterm [(regs .x11).toNat] (Model.gpowRust (regs .x12)) (env.next m) (r1 .x10) 1
    (by simpa using (regs .x11).isLt)]
  · refine ⟨?_, ?_, ?_, by simp, by decide, ⟨?_, fun k hk => ?_⟩⟩
    all_goals try simp only [vecPtr, vecCap, vecLen, Layouts.Vec.ptr, Layouts.Vec.cap, Layouts.Vec.len, List.length_map,
      List.length_singleton]
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · have := (env.next m1).isLt
      simp only [BitVec.toNat_ofNat] at hret1_18; omega
    · simp only [List.length_map, List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simp only [Nat.mul_zero, List.map_cons, List.map_nil, List.getElem_cons_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
      have h8 := hret1_18
      simp only [BitVec.toNat_ofNat] at h8
      rw [BitVec.add_zero, keep3_2 (r1 .x10) (Or.inl (by rv_mem; omega))]
      repeat rw [MachineState.getMem_setMem_ne
        (Tactic.ne_of_off_stack (Or.inl hr1) (Tactic.slot_ge h64 (by decide)) (Tactic.slot_lt h64 (by decide)))]
      rw [MachineState.getMem_setMem_eq]
  · have e : BitVec.ofNat 64 (regs .x12).toNat = regs .x12 := by simp
    simpa [Model.colRust, e] using hret1_16

theorem colF (env : Env) (p : Lprog (Op Reg) Reg) (i need needG : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (halloc : AllocSpecT env p L.alloc.idx 0)
    (hgpow : GpowT.specT env p L.gpow.idx needG) (hterm : TermF.specF env p L.term.idx)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) (hn : 64 + needG ≤ need)
    (hn' : 64 + Spec.Layout.Term.need ≤ need) : colSpecF env p i need :=
  Isa.TContract.mono (colS env p i need needG L hp hL halloc hgpow (TermF.specS_of hterm) hpanic hn hn')
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hide_iff.1 hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.ColF

/-- info: 'Rv64mc.Proof.Layout.ColF.colF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ColF.colF
