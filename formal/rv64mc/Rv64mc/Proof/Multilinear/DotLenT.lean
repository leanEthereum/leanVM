/-
  Rv64mc.Proof.Multilinear.DotLenT

  `dot`'s third total contract (`specT`), beside `DotOwnT.specT`: the same precondition (`DotOwnT.PreT`), and on
  return `Dot.Post` with the slices' lengths equal. The code returns only past its `assert_eq!` of the lengths, so
  the mirror `Model.dotRust` is `some` wherever the function returns (`dotRust_some`); a caller whose own mirror is
  `none` on unequal lengths (`table_sumcheck`'s `dot(form_powers, values)`) refutes the return there. The proof is
  `DotOwnT.total`'s with the length kept at each return.

  ## Main definitions

  * `PostL`, `specT`

  ## Main results

  * `total`, `specT.own`, `dotRust_some`
-/

import Rv64mc.Proof.Multilinear.DotOwnT

namespace Rv64mc.Proof.Multilinear.DotLenT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Dot Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.Dot
open Rv64mc.Proof.Multilinear.DotOwnT (PreT body_val)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.Multilinear.Dot (Link tmpl)

/-- `Dot.Post` and the slices' lengths equal. -/
def PostL (xs ys : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Post xs ys regs m r' m' ∧ xs.length = ys.length

/-- **`dot`'s third total contract**: `PostL` from `DotOwnT.PreT`, ending the run with `a0 = 2` on slices of
    different lengths. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsT env p i need (PreT env xs ys) (PostL xs ys) (Stop := AbortStop)

/-- **The third contract gives the second.** -/
theorem specT.own {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specT env p i need) :
    DotOwnT.specT env p i need := fun xs ys Q ret top rest regs m hpre hstop hk =>
  h xs ys Q ret top rest regs m hpre hstop fun r' m' ⟨⟨ha, hf, hs, hv⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs, hv.1⟩, hc⟩

/-- On return the mirror has a value, the result's. -/
theorem dotRust_some {xs ys : List E} {regs r' : Reg → Word} {m m' : MachineState}
    (h : PostL xs ys regs m r' m') :
    ∃ v, Model.dotRust xs ys = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2 := by
  rw [dotRust_acc h.2]
  exact ⟨_, rfl, h.1 _ (dotRust_acc h.2)⟩

theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needF : Nat} (hnM : 64 + needM ≤ need) (hnF : 64 + needF ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    specT env p i need := by
  intro xs ys
  rv_autoT hp with [hL] using [hmul, hfail]
  all_goals have hlx := hpre_11
  all_goals have hly := hpre_13
  all_goals simp only [Layouts.E.byteSize] at hlx hly
  all_goals have hlen : xs.length = ys.length := by simpa using len_eq (by simp; omega) (by simp; omega) hc_1
  all_goals try exact hlen
  · intro v hv
    rw [dotRust_acc hlen, Option.some.injEq] at hv
    subst hv
    have h0 : xs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    simp [acc, h0, Model.limbs_zero, Model.eZero]
  have h0 : xs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  have hox : env.Owned m top (regs .x10) (Layouts.E.byteSize * xs.length) := hpre_2 ▸ ⟨hpre_10, hpre_11⟩
  have hoy : env.Owned m top (regs .x12) (Layouts.E.byteSize * ys.length) := hpre_2 ▸ ⟨hpre_12, hpre_13⟩
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  obtain ⟨hwx, halx⟩ := hpre_14.resolve_left h0
  obtain ⟨hwy, haly⟩ := hpre_15.resolve_left (by omega)
  rw [← hlen] at hwy
  have hq : (regs .x12).toNat + 16 * (List.map Model.limbs xs).length + 8 < 2 ^ 64 := by
    have := hpre_17.heapEnd_le
    simp only [List.length_map]; unfold InWin at hwy; omega
  refine Total.loop (DotT.LoopInv env xs ys ret top regs m) ?_ (xs.length - 1) _ _ ?_
  · intro k R M hI ih
    obtain ⟨hlt, hinv, hcode⟩ := hI
    obtain ⟨j, hj⟩ : ∃ j, j + k + 1 = xs.length := ⟨xs.length - 1 - k, by omega⟩
    rw [show xs.length - 1 - k = j by omega] at hinv
    have hx0 : (regs .x10 + BitVec.ofNat 64 (16 * j)).toNat = (regs .x10).toNat + 16 * j :=
      toNat_add_ofNat (by unfold InWin at hwx; omega)
    have hx8 : (regs .x10 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (regs .x10).toNat + (16 * j + 8) := by
      rw [toNat_add_ofNat (by rw [hx0]; unfold InWin at hwx; omega), hx0, Nat.add_assoc]
    have hy0 : (regs .x12 + BitVec.ofNat 64 (16 * j)).toNat = (regs .x12).toNat + 16 * j :=
      toNat_add_ofNat (by unfold InWin at hwy; omega)
    have hy8 : (regs .x12 + BitVec.ofNat 64 (16 * j) + 8#64).toNat = (regs .x12).toNat + (16 * j + 8) := by
      rw [toNat_add_ofNat (by rw [hy0]; unfold InWin at hwy; omega), hy0, Nat.add_assoc]
    rv_introT hinv
    have hnm := hinv_14.1
    rv_symT hp with [hL] using [hmul]
    · cases k with
      | zero => exact absurd ((end_iff hq (by simp; omega)).2 (by simp; omega)) hc
      | succ k =>
        refine ih k _ _ (by omega) ⟨by omega, ?_, by rw [hret1_18, hcode]⟩
        rw [show xs.length - 1 - k = j + 1 by omega]
        rv_closeT
        · exact step_ptr _ _
        · exact step_ptr _ _
        all_goals rw [← body_val hinv_14 hpre_5 hlim hpre_7 hpre_9 hox hoy (by omega) (by omega)]
    have he := (end_iff hq (by simp; omega)).1 hc
    simp only [List.length_map] at he
    intro v hv
    rw [dotRust_acc hlen, Option.some.injEq] at hv
    subst hv
    rw [← he, ← body_val hinv_14 hpre_5 hlim hpre_7 hpre_9 hox hoy (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  · refine ⟨by omega, ?_, by rv_closeT⟩
    rw [show xs.length - 1 - (xs.length - 1) = 0 by omega]
    rv_closeT
    all_goals first
      | exact start_ptr _
      | (rw [show acc xs ys 0 = 0 from rfl, Model.limbs_zero]; rfl)

end Rv64mc.Proof.Multilinear.DotLenT

/-- info: 'Rv64mc.Proof.Multilinear.DotLenT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.DotLenT.total
