/-
  Rv64mc.Proof.Layout.StateStepAb

  `Flushes::state_step` keeps a lower bound on its value's regions: `StateStepF`'s functional contract with `self`
  holding `fl` at `N` (`FlushesAbove.FlushesAb`) and `N` at most `NEXT` in its precondition, and `self` holding the
  result at `N` in its postcondition. The run is `StateStepF`'s, with `state_derived` taken at `N`
  (`StateDerivedAb`): the two `col`s' `Form`s it passes are built after the entry, so in a region from `NEXT` at the
  entry, at or above `N` (`sdN_pre`).

  ## Main definitions

  * `PreN`, `PostN`, `SpecN`, `SPreN`, `SPostN`

  ## Main results

  * `sdN_pre`, `totalN`
-/

import Rv64mc.Proof.Layout.StateStepF
import Rv64mc.Proof.Layout.StateDerivedAb

namespace Rv64mc.Proof.Layout.StateStepAb

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.FormInKeep (formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub fkeep get_ne add_add)
open Rv64mc.Proof.Layout.StateStepT (PreT SPost sd_pre post)
open Rv64mc.Proof.Layout.StateStepF (PreF PostF below_of_vecT)
open Rv64mc.Proof.Layout.StateDerivedAb (ArgsAbN)
open Rv64mc.Proof.Layout.FlushesAbove (FlushesAb flushesAb_keep)
open Rv64mc.Gen.Verifier.Layout.Flushes.StateStep (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **The precondition at a bound**: `StateStepF.PreF`, `self` holding `fl` at `N`, `N` at most `NEXT`. -/
def PreN (env : Env) (N : Nat) (fl : Flushes) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl regs m ∧ FlushesAb env N m (regs .x10) fl ∧ N ≤ (env.next m).toNat

/-- **The postcondition at a bound**: `StateStepF.PostF`, `self` holding the result at `N`. -/
def PostN (env : Env) (N : Nat) (fl : Flushes) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostF env fl regs m r' m' ∧ FlushesAb env N m' (regs .x10) (Model.FlushesRust.stateStep fl 0 1)

/-- **`Flushes::state_step`'s functional total contract at a bound.** -/
def SpecN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ N fl, HoldsT env p i need (PreN env N fl) (PostN env N fl) OutT AbortStop

/-- `state_derived`'s precondition at a bound, sealed. -/
@[irreducible] def SPreN (env : Env) (N : Nat) (fl : Flushes) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateDerivedAb.PreN env N fl (Model.colRust 0 1) (Model.colRust 1 0) regs m

/-- `state_derived`'s postcondition at a bound, sealed. -/
@[irreducible] def SPostN (env : Env) (N : Nat) (fl : Flushes) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedAb.PostN env N fl (Model.colRust 0 1) (Model.colRust 1 0) regs m r' m'

theorem sPostN_post {N : Nat} {fl : Flushes} {regs r' : Reg → Word} {m m' : MachineState}
    (h : SPostN env N fl regs m r' m') : SPost env regs m r' m' := by
  unfold SPostN StateDerivedAb.PostN StateDerivedF.PostF at h; unfold SPost; exact h.1.1

theorem sPostN_flushes {N : Nat} {fl : Flushes} {regs r' : Reg → Word} {m m' : MachineState} {a : Word}
    (h : SPostN env N fl regs m r' m') (ha : regs .x10 = a) :
    FlushesAb env N m' a (Model.FlushesRust.stateStep fl 0 1) := by
  unfold SPostN StateDerivedAb.PostN at h; rw [← ha]; exact h.2

/-- **`state_derived`'s values at its call**, at a bound: `StateStepF.sdF_pre`, the two `col`s' region from `NEXT`
    at the entry. -/
theorem sdN_pre {N : Nat} {m M1 M2 : MachineState} {top : Word} {regs R2 R' : Reg → Word} {fl : Flushes}
    {f1 f2 : Form} (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 64 ≤ top.toNat) (hF : env.Frame top Tactic.F m M1)
    (hFl : FlushesAb env N m (regs .x10) fl) (hN : N ≤ (env.next m).toNat)
    (c1 : FormIn (env.next m) (env.next M1) M1 (top + 18446744073709551552#64) f1)
    (d1 : env.Frame (top + 18446744073709551552#64) (Spec.Layout.Term.Out R2 M1) M1 M2)
    (d2 : FormIn (env.next M1) (env.next M2) M2 (top + 18446744073709551576#64) f2)
    (r2 : R2 .x10 = top + 18446744073709551576#64) (s10 : R' .x10 = regs .x10)
    (s11 : R' .x11 = top + 18446744073709551552#64) (s12 : R' .x12 = top + 18446744073709551576#64) :
    FlushesAb env N M2 (R' .x10) fl ∧ N ≤ (env.next M2).toNat ∧ ArgsAbN env N f1 f2 R' M2 := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have hge := hW.next_ge
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have n1 := hF.1
  have x1 := hF.2.1
  have n2 := d1.1
  have x2 := d1.2.1
  have o2 : ∀ x : Word, Spec.Layout.Term.Out R2 M1 x → top.toNat - 40 ≤ x.toNat ∧ x.toNat < top.toNat - 16 :=
    fun x hx => by
      unfold Spec.Layout.Term.Out InRange at hx; rw [r2] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have k12 : ∀ x : Word, (x.toNat < (env.next M1).toNat ∨ (top.toNat - 64 ≤ x.toNat ∧
      (x.toNat < top.toNat - 40 ∨ top.toNat - 16 ≤ x.toNat))) → M2.getMem x = M1.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    exact fkeep d1 (by omega) (by omega) hna (fun h => by have := o2 x h; omega)
  have k01 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M1.getMem x = m.getMem x :=
    fun x hx => hF.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  have k02 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M2.getMem x = m.getMem x :=
    fun x hx => by rw [k12 x (by omega), k01 x hx]
  have hlt := FormReprT.vecT_lt hV1
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (regs .x10 + 24#64 + 8#64).toNat = (regs .x10).toNat + 32 := by
    rw [add_add (d := 32#64) rfl]; exact toNat_add_ofNat (by omega)
  unfold ArgsAbN
  rw [s10, s11, s12]
  refine ⟨flushesAb_keep hV1 hV2 hFl (by omega) (fun x hx => k02 x (.inl hx)) fun x l1 l2 => k02 x (.inr (by omega)),
    by omega, env.next m, hN, by omega, ?_, formIn_lo d2 n1,
    below_of_vecT hV1 (k02 _ (.inr (by omega))) (k02 _ (.inr (by omega))),
    below_of_vecT hV2 (k02 _ (.inr (by omega))) (k02 _ (.inr (by omega)))⟩
  refine formIn_mono (formIn_keep c1 (fun j hj => k12 _ (.inr ⟨?_, .inl ?_⟩)) fun x l1 l2 => k12 x (.inl l2)) n2
  all_goals rw [toNat_add_ofNat (by omega), t64]; omega

/-- The precondition at a bound, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreNS (env : Env) (N : Nat) (fl : Flushes) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreN env N fl regs m

theorem preNS_eq {N : Nat} {fl : Flushes} : PreNS env N fl = PreN env N fl := by unfold PreNS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::state_step` returns `Model.FlushesRust.stateStep`, at a bound.** -/
theorem totalN (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needS : Nat} (hnC : 64 + needC ≤ need) (hnS : 64 + needS ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hsd : StateDerivedAb.SpecN env p L.stateDerived.idx needS) :
    SpecN env p i need := by
  intro N fl
  have hsd' : HoldsT env p L.stateDerived.idx needS (SPreN env N fl) (SPostN env N fl) OutT AbortStop := by
    unfold SPreN SPostN; exact hsd N fl _ _
  suffices h : HoldsT env p i need (PreNS env N fl) (PostN env N fl) OutT AbortStop by rwa [preNS_eq] at h
  rv_autoT hp with [hL, hnC, hnS] using [hcol, hsd']
  all_goals
    have hN0 : PreN env N fl regs m := by rw [← preNS_eq]; exact hpre_6
    have hP : PreT env regs m := hN0.1.1
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
    have t8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
    have t16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
    have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
    have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have F0 : env.Frame top Tactic.F m ((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)) :=
      Tactic.frame_store (Tactic.frame_store (Tactic.frame_refl hpre_5) (by omega) (by omega)) (by omega) (by omega)
    have F1 : env.Frame top Tactic.F m m1 := F0.trans hret1_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
  · unfold SPreN StateDerivedAb.PreN StateDerivedF.PreF
    refine ⟨⟨sd_pre hP hpre_2 hpre_8 hpre_7 hlim F1 hret1_16 ⟨hret1_17, hret1_18⟩ hret2_14 hret2_16
      ⟨hret2_17, hret2_18⟩ rfl rfl rfl rfl rfl,
      FlushesAbove.FlushesAb.toIn (N := N) (sdN_pre hP hpre_2 hpre_8 hlim F1 hN0.2.1 hN0.2.2 hret1_16 hret2_14
        hret2_16 rfl ?_ ?_ ?_).1,
      StateDerivedAb.ArgsAbN.toIn (N := N) (sdN_pre hP hpre_2 hpre_8 hlim F1 hN0.2.1 hN0.2.2 hret1_16 hret2_14
        hret2_16 rfl ?_ ?_ ?_).2.2⟩,
      sdN_pre hP hpre_2 hpre_8 hlim F1 hN0.2.1 hN0.2.2 hret1_16 hret2_14 hret2_16 rfl rfl rfl rfl⟩
    all_goals rfl
  all_goals
    have F2 : env.Frame top Tactic.F m m2 := F1.trans hret2_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
    obtain ⟨k3, F3, hPost⟩ := post hP hpre_2 hpre_8 hlim F2 hret3_14 (sPostN_post hret3_16) rfl
    have o : ∀ (R : Reg → Word) (M : MachineState) (x : Word), Spec.Layout.Term.Out R M x →
        R .x10 = top + 18446744073709551552#64 ∨ R .x10 = top + 18446744073709551576#64 →
        x.toNat < top.toNat - 16 := fun R M x hx hR => by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [Layouts.Form.byteSize] at hx
      rcases hR with hR | hR <;> rw [hR] at hx <;> omega
    have s : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 16 →
        m3.getMem (top + c) = ((m.setMem (top + 18446744073709551608#64) ret).setMem
          (top + 18446744073709551600#64) (regs .x8)).getMem (top + c) := fun c k hc h0 hk => by
      have := top_sub (top := top) hc (by omega)
      have hna : top + c ≠ env.nextAddr := fun e => by rw [e] at this; omega
      rw [k3 _ (by omega) (by omega), fkeep hret2_14 (by omega) (by have := hret2_14.2.1; omega) hna
        (fun h => by have := o _ _ _ h (.inr rfl); omega),
        fkeep hret1_14 (by omega) (by have := hret1_14.2.1; omega) hna
        (fun h => by have := o _ _ _ h (.inl rfl); omega)]
    have s8 : m3.getMem (top + 18446744073709551608#64) = ret := by
      rw [s _ 8 rfl (by omega) (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    have s16 : m3.getMem (top + 18446744073709551600#64) = regs .x8 := by
      rw [s _ 16 rfl (by omega) (by omega), MachineState.getMem_setMem_eq]
  · exact s8
  · exact ⟨⟨rfl, s16, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F3, hret3_15,
      ⟨hPost _, (sPostN_flushes hret3_16 rfl).toIn⟩, sPostN_flushes hret3_16 rfl⟩

end Rv64mc.Proof.Layout.StateStepAb

/-- info: 'Rv64mc.Proof.Layout.StateStepAb.totalN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StateStepAb.totalN
