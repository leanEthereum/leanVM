/-
  Rv64mc.Proof.Layout.StateStepFootT

  `Flushes::state_step`'s second contract (`SpecF`): `StateDerivedT.PostT`, and its `Flushes` grown only by memory
  allocated during the call (`PairFootT.Grows`), what `tables` needs of the builders called after it allocates its
  `Vec<Table>`'s buffer. `state_derived`'s second contract (`StateDerivedFootT.SpecF`) grows it by fresh memory and by
  its `npc`'s and `nfp`'s terms' blocks, which here are the two `col`s' results, built after the entry (`froms`).
  The proof is `StateStepT.total`'s with that contract.

  ## Main definitions

  * `PostF`, `SpecF`

  ## Main results

  * `SpecF.specT`, `froms`, `postF`, `totalF`
-/

import Rv64mc.Proof.Layout.StateStepT
import Rv64mc.Proof.Layout.StateDerivedFootT

namespace Rv64mc.Proof.Layout.StateStepFootT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PairT (OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep From)
open Rv64mc.Proof.Layout.StateStepT (PreT PreS preS_eq SPre sd_pre)
open Rv64mc.Gen.Verifier.Layout.Flushes.StateStep (Link tmpl)

variable {env : Env}

/-- The postcondition: `StateDerivedT.PostT`, and `self` grown only by memory allocated during the call. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧ PairFootT.Grows env m m' (regs .x10)

/-- **`Flushes::state_step`, with where its result lies**, or the guest's abort. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The second contract gives the first.** -/
theorem SpecF.specT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) :
    StateStepT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hfr, hst, hP, _⟩, hc⟩ =>
    ⟨⟨ha, hfr, hst, hP⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

/-- `state_derived`'s second postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def SPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  StateDerivedFootT.PostF env regs m r' m'

/-- **The two `col`s' terms' blocks at `state_derived`'s call** lie after the entry. -/
theorem froms {m M1 M2 : MachineState} {top : Word} {R2 : Reg → Word}
    {f1 f2 : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 64 ≤ top.toNat) (hF : env.Frame top Tactic.F m M1)
    (c1 : FormIn (env.next m) (env.next M1) M1 (top + 18446744073709551552#64) f1)
    (d1 : env.Frame (top + 18446744073709551552#64) (Spec.Layout.Term.Out R2 M1) M1 M2)
    (d2 : FormIn (env.next M1) (env.next M2) M2 (top + 18446744073709551576#64) f2)
    (r2 : R2 .x10 = top + 18446744073709551576#64) :
    From M2 (top + 18446744073709551552#64) (env.next m).toNat ∧
      From M2 (top + 18446744073709551576#64) (env.next m).toNat := by
  have hlay := env.layout
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have t40 := top_sub (top := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  have n1 := hF.1
  have n2 := d1.1
  have x2 := d1.2.1
  have o2 : ∀ x : Word, Spec.Layout.Term.Out R2 M1 x → top.toNat - 40 ≤ x.toNat ∧ x.toNat < top.toNat - 16 :=
    fun x hx => by
      unfold Spec.Layout.Term.Out InRange at hx; rw [r2] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have e64 : ∀ k, k ≤ 16 → (top + 18446744073709551552#64 + BitVec.ofNat 64 k).toNat = top.toNat - 64 + k :=
    fun k hk => by rw [toNat_add_ofNat (by omega), t64]
  have k64 : ∀ k, k ≤ 16 → M2.getMem (top + 18446744073709551552#64 + BitVec.ofNat 64 k) =
      M1.getMem (top + 18446744073709551552#64 + BitVec.ofNat 64 k) := fun k hk => by
    have hna : top + 18446744073709551552#64 + BitVec.ofNat 64 k ≠ env.nextAddr := fun e => by
      have := e64 k hk; rw [e] at this; omega
    exact fkeep d1 (by rw [e64 k hk]; omega) (by rw [e64 k hk]; omega) hna
      (fun h => by have := o2 _ h; rw [e64 k hk] at this; omega)
  have p1 : vecPtr M2 (top + 18446744073709551552#64) = vecPtr M1 (top + 18446744073709551552#64) := by
    rw [vecPtr_eq, vecPtr_eq]; exact k64 8 (by omega)
  have l1 : vecLen M2 (top + 18446744073709551552#64) = vecLen M1 (top + 18446744073709551552#64) := by
    rw [vecLen_eq, vecLen_eq]; exact k64 16 (by omega)
  have f1 := StateDerivedT.FormIn.terms c1
  have f2 := StateDerivedT.FormIn.terms d2
  refine ⟨?_, ?_⟩
  · unfold From; rw [p1, l1]; rcases f1 with h | h <;> omega
  · unfold From; rcases f2 with h | h <;> omega

/-- **The return, from `state_derived`'s second postcondition**: `StateStepT.post`'s, and `self` grown only by fresh
    memory. -/
theorem postF {m M2 m3 : MachineState} {top : Word} {regs R' r3 : Reg → Word}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 64 ≤ top.toNat) (hF : env.Frame top Tactic.F m M2)
    (hfr : From M2 (top + 18446744073709551552#64) (env.next m).toNat ∧
      From M2 (top + 18446744073709551576#64) (env.next m).toNat)
    (hFs : env.Frame (top + 18446744073709551552#64) (OutT R' M2) M2 m3)
    (hP : SPostF env R' M2 r3 m3) (s10 : R' .x10 = regs .x10)
    (s11 : R' .x11 = top + 18446744073709551552#64) (s12 : R' .x12 = top + 18446744073709551576#64) :
    (∀ x : Word, top.toNat - 16 ≤ x.toNat → x.toNat < top.toNat → m3.getMem x = M2.getMem x) ∧
      env.Frame top (OutT regs m) m m3 ∧ ∀ r', PostF env regs m r' m3 := by
  unfold SPostF StateDerivedFootT.PostF at hP
  obtain ⟨hP1, hG⟩ := hP
  obtain ⟨k3, F3, hpost⟩ := StateStepT.post hpre h2 hW hstk hF hFs (by unfold StateStepT.SPost; exact hP1) s10
  refine ⟨k3, F3, fun r' => ⟨hpost r', ?_⟩⟩
  obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, hFF⟩ := hpre
  rw [h2] at ha1
  have hlay := env.layout
  have hge := hW.next_ge
  have htl := hW.top_le
  have kM : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M2.getMem x = m.getMem x :=
    fun x hx => hF.2.2 x fun hw => by
      have := hF.2.1
      have := hF.1
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  rw [s10, s11, s12] at hG
  obtain ⟨fr1, fr2⟩ := hfr
  intro x hx
  rcases hG x hx with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (PairFootT.FFoot.keep hFF hF.1 (fun b hb => kM b (.inl hb)) (fun b h1 h2 => kM b (.inr (by omega)))
      x h)
  · exact .inr (by have := hF.1; omega)
  · unfold From at fr1; exact .inr (by rcases fr1 with h | h <;> omega)
  · unfold From at fr2; exact .inr (by rcases fr2 with h | h <;> omega)

set_option rv_sym.heap true in
/-- **`Flushes::state_step` is total, with where its result lies.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needS : Nat} (hnC : 64 + needC ≤ need) (hnS : 64 + needS ≤ need)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hsd : StateDerivedFootT.SpecF env p L.stateDerived.idx needS) :
    SpecF env p i need := by
  have hsd' : HoldsT env p L.stateDerived.idx needS (SPre env) (SPostF env) OutT AbortStop := by
    unfold SPre SPostF; exact hsd
  suffices h : HoldsT env p i need (PreS env) (PostF env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp with [hL, hnC, hnS] using [hcol, hsd']
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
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
  · unfold SPre
    exact sd_pre hP hpre_2 hpre_8 hpre_7 hlim F1 hret1_16 ⟨hret1_17, hret1_18⟩ hret2_14 hret2_16
      ⟨hret2_17, hret2_18⟩ rfl rfl rfl rfl rfl
  all_goals
    have F2 : env.Frame top Tactic.F m m2 := F1.trans hret2_14 (by omega) fun x hx => .inl (by
      unfold Spec.Layout.Term.Out InRange at hx
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Form.byteSize] at hx
      omega)
    have hfr := froms hpre_8 hlim F1 hret1_16 hret2_14 hret2_16 rfl
    obtain ⟨k3, F3, hPost⟩ := postF hP hpre_2 hpre_8 hlim F2 hfr hret3_14 hret3_16 rfl rfl rfl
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
  · exact ⟨⟨rfl, s16, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F3, hret3_15, hPost _⟩

end Rv64mc.Proof.Layout.StateStepFootT

/-- info: 'Rv64mc.Proof.Layout.StateStepFootT.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StateStepFootT.totalF
