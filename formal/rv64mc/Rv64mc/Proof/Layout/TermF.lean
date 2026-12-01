/-
  Rv64mc.Proof.Layout.TermF

  `Form::term` returns a `self` value for `add_scaled` (`AddScaledVals.SelfV`): its one term's monomial, which lay
  below `NEXT` at entry, is apart from the term block allocated above it and from the result's slot, which
  `Term.Pre` puts outside the monomial's region (`chain_selfV`). The total proof `TermT.total` again, its last goal
  `SelfV`. The monomial's indices below `2^64` are a fact of the caller's `Model` value, a hypothesis of the
  contract.

  ## Main definitions

  * `specF`, `specS`

  ## Main results

  * `chain_selfV`, `totalF`, `specS_of`
-/

import Rv64mc.Proof.Layout.TermT
import Rv64mc.Proof.Layout.AddScaledF

namespace Rv64mc.Proof.Layout.TermF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Term
open Rv64mc.Proof.Layout.Term Rv64mc.Proof.Layout.TermT
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (Hide hide_iff)
open Rv64mc.Spec.Runtime (AllocPre AllocPost)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Gen.Verifier.Layout.Form.Term (Link tmpl)

variable {env : Env}

/-- **The one-term `Form` is a `self` value**: `chain_post`'s `Form`, its monomial's words apart from the block
    and from `sret`. -/
theorem chain_selfV {m1 : MachineState} {r a h q lo top : Word} {cap : Nat} {ms : List Nat} {c : E}
    (hp : Place env r a top) (hv : VecAt UsizesAt m1 h q cap ms) (hb : BufIn lo (env.next m1) q cap 8)
    (hqr : cap = 0 ∨ q.toNat + 8 * cap ≤ r.toNat)
    (hqa : cap = 0 ∨ q.toNat + 8 * cap ≤ a.toNat ∨ a.toNat + 24 ≤ q.toNat ∨ top.toNat ≤ a.toNat)
    (hlo : lo.toNat ≤ r.toNat) (hr : r.toNat + 40 ≤ (env.next m1).toNat) (htop : env.stackLimit.toNat ≤ top.toNat)
    (hidx : ∀ i ∈ ms, i < 2 ^ 64) :
    SelfV env lo a (chain m1 r a h (Model.limbs c).1 (Model.limbs c).2) [(ms, c)] := by
  have := hp.r_hi; have := hp.a_at; have := hp.a_hi; have := env.layout
  have hlen := hv.len_le
  have hpost := chain_post (c := c) hp hv hb hqr hqa hlo hr htop
  rw [← next_chain (h := h) (c0 := (Model.limbs c).1) (c1 := (Model.limbs c).2) (m1 := m1) hp htop] at hpost
  refine ⟨hpost, fun t ht => ?_⟩
  simp only [List.length_singleton, Nat.lt_one_iff] at ht
  subst ht
  have hP : vecPtr (chain m1 r a h (Model.limbs c).1 (Model.limbs c).2) a = r := by
    simp only [vecPtr, Layouts.Vec.ptr, chain]
    rw [MachineState.getMem_setMem_ne (by addr_ne), MachineState.getMem_setMem_eq]
  have hC : vecCap (chain m1 r a h (Model.limbs c).1 (Model.limbs c).2) a = 1#64 := by
    simp only [vecCap, Layouts.Vec.cap, chain, BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne (by addr_ne), MachineState.getMem_setMem_ne (by addr_ne),
      MachineState.getMem_setMem_eq]
  have hQ : (chain m1 r a h (Model.limbs c).1 (Model.limbs c).2).getMem (r + 8#64) = q := by
    rw [← hv.ptr_eq]
    simp only [vecPtr, Layouts.Vec.ptr, chain]
    repeat rw [MachineState.getMem_setMem_ne (by addr_ne)]
    rw [MachineState.getMem_setMem_eq]
  rw [hP, hC]
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_singleton]
  unfold AddScaledVals.Sep; dsimp only
  rw [hQ]
  refine ⟨hidx, ?_⟩
  rcases Nat.eq_zero_or_pos ms.length with h0 | h0
  · exact .inl h0
  · have hc : cap ≠ 0 := by omega
    have h8 := Nat.mul_le_mul_left 8 hlen
    have hqr' := hqr.resolve_left hc
    have hqa' := hqa.resolve_left hc
    refine .inr ⟨?_, .inr (.inl (by omega))⟩
    rcases hqa' with h1 | h1 | h1
    · exact .inl (by omega)
    · exact .inr h1
    · exact .inl (by omega)

/-- **The functional total contract of `Form::term`**: `TermT.specT` with the result a `self` value, for a
    monomial whose indices lie below `2^64`. -/
def specF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ ms c lo q cap, (∀ x ∈ ms, x < 2 ^ 64) →
    HoldsT env p i need (fun regs m => Pre env ms c lo q cap regs m ∧ TermWin env regs m)
      (fun regs _ _ m' => SelfV env lo (regs .x10) m' [(ms, c)]) Out AbortStop

set_option rv_sym.heap true in
/-- The run, its postcondition sealed so that the executor leaves it whole. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (halloc : AllocSpecT env p L.alloc.idx 0) (hpanic : Aborts env p L.panicNounwindFmt.idx 0)
    (ms : List Nat) (c : E) (lo q : Word) (cap : Nat) (hidx : ∀ x ∈ ms, x < 2 ^ 64) :
    HoldsT env p i need (fun regs m => Pre env ms c lo q cap regs m ∧ TermWin env regs m)
      (fun regs _ _ m' => Hide (SelfV env lo (regs .x10) m' [(ms, c)])) Out AbortStop := by
  have hal' : HoldsT env p L.alloc.idx 0 AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hpanic]
  have hlay := env.layout
  have hstk : env.stackLimit.toNat + 48 ≤ top.toNat := hpre_3
  have htop : env.stackLimit.toNat ≤ top.toNat := by omega
  rw [hpre_2] at hpre_11 hpre_13
  have hn1 := hret1_14.2.1
  rw [show (40#64 : Word).toNat = 40 from rfl] at hret1_18
  have hHS : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
  have hP : Place env (r1 .x10) (regs .x10) top :=
    ⟨by omega, by simp only [Layouts.Form.byteSize] at hpre_13; omega, hpre_14⟩
  have hF : env.Frame top Tactic.F m m1 := Tactic.frame_call
    (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_refl hpre_5) (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide)))
      (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide))) (Tactic.slot_ge hpre_3 (by decide))
      (Tactic.slot_lt hpre_3 (by decide))) (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide)))
      (Tactic.slot_ge hpre_3 (by decide)) (Tactic.slot_lt hpre_3 (by decide))) hret1_14
      (Tactic.slot_le hpre_3 (by decide))
  have hn := hF.1
  have hk : Keeps m m1 (regs .x11) Layouts.Vec.byteSize := by
    rcases hpre_11 with h1 | h1
    · exact Env.Frame.keeps_live hF hpre_5 h1 fun _ _ h => h
    · exact Env.Frame.keeps_above hF htop h1 fun _ _ h => h
  have hx := hpre_12
  simp only [Layouts.Vec.byteSize] at hk hx
  rw [← hk (regs .x11) ⟨Nat.le_refl _, by omega⟩,
    ← hk (regs .x11 + 8#64) ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩,
    ← hk (regs .x11 + 16#64) ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩]
  refine hide_iff.2 (chain_selfV hP (vec_keep hF hpre_5 htop hpre_6 hpre_7 ⟨hpre_11, hpre_12⟩) ?_ ?_ ?_ (by omega)
    (by omega) htop hidx)
  · exact hpre_7.imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
  · exact hpre_7.imp id fun ⟨_, h2⟩ => by omega
  · simp only [Layouts.Form.byteSize] at hpre_15
    exact hpre_7.imp id fun ⟨_, h2⟩ => by omega

/-- **`Form::term` returns a `self` value.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (halloc : AllocSpecT env p L.alloc.idx 0)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : specF env p i := fun ms c lo q cap hidx =>
  Isa.TContract.mono (totalS env p i L hp hL halloc hpanic ms c lo q cap hidx) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hide_iff.1 hP⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

/-- `specF` with its postcondition sealed, for callers' runs. -/
def specS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) : Prop :=
  ∀ ms c lo q cap, (∀ x ∈ ms, x < 2 ^ 64) →
    HoldsT env p i need (fun regs m => Pre env ms c lo q cap regs m ∧ TermWin env regs m)
      (fun regs _ _ m' => Hide (SelfV env lo (regs .x10) m' [(ms, c)])) Out AbortStop

theorem specS_of {p : Lprog (Op Reg) Reg} {i : Nat} (h : specF env p i) : specS env p i :=
  fun ms c lo q cap hidx => Isa.TContract.mono (h ms c lo q cap hidx) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hP⟩, hc⟩ => ⟨⟨ha, hf, hs, hide_iff.2 hP⟩, hc⟩) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Layout.TermF

/-- info: 'Rv64mc.Proof.Layout.TermF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TermF.totalF
