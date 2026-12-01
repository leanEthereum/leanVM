/-
  Rv64mc.Proof.Multilinear.EqEvalB

  `eq_eval` never aborts on slices of one length (`specB`): `EqEvalOwnT`'s total contract with no stopping set, under
  `PreB`, `EqEvalOwnT.PreT` and `xs.length = ys.length`, so `assert_eq!(a.len(), b.len())` holds. The proof is
  `EqEvalOwnT.total`'s, the assert's failing path closed by the lengths. The safety form with no element named
  follows as `EqEvalSafeT.eqSafe` does (`safeB`). It does not allocate.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`, `safeB`, `safePre_lower`
-/

import Rv64mc.Proof.Multilinear.EqEvalSafeT
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Multilinear.EqEvalB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.EqEval Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.EqEval
open Rv64mc.Proof.Multilinear.EqEvalOwnT (PreT body_val)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Multilinear.EqEval (Link tmpl)

/-- The precondition with no abort: `EqEvalOwnT.PreT` and slices of one length. -/
def PreB (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env xs ys regs m ∧ xs.length = ys.length

/-- **`eq_eval` with no abort**: on slices of one length it returns `EqEval.Post`'s value. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, HoldsT env p i need (PreB env xs ys) (Post xs ys)

/-- **`eq_eval` never aborts on slices of one length.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needF : Nat} (hnM : 48 + needM ≤ need) (hnF : 48 + needF ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    specB env p i need := by
  intro xs ys
  rv_autoT hp with [hL] using [hmul, hfail]
  all_goals have hlx := hpre_7.1
  all_goals have hly := hpre_9.1
  all_goals simp only [Layouts.E.byteSize, List.length_map] at hlx hly
  -- the assert's failure: the lengths agree
  on_goal 1 => exact hc (by simp only [List.length_map, hpre_12])
  all_goals have hlen : xs.length = ys.length := hpre_12
  · intro v hv
    rw [eqEvalRust_acc hlen, Option.some.injEq] at hv
    subst hv
    have h0 : xs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    simp [acc, h0, Model.limbs_one, Model.eOne]
  have h0 : xs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  have hox : OwnSlice env m top (regs .x10) xs.length := hpre_2 ▸ hpre_10
  have hoy : OwnSlice env m top (regs .x12) ys.length := hpre_2 ▸ hpre_11
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  obtain ⟨-, hwx, halx⟩ := hpre_10.resolve_left h0
  obtain ⟨-, hwy, haly⟩ := hpre_11.resolve_left (by omega)
  rw [← hlen] at hwy
  have hq : (regs .x12).toNat + 16 * (List.map Model.limbs xs).length + 8 < 2 ^ 64 := by
    have := hoy.end_lt (by omega); simp only [List.length_map]; omega
  refine Total.loop (EqEvalT.LoopInv env xs ys ret top regs m) ?_ (xs.length - 1) _ _ ?_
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
    have hnm := hinv_16.1
    rv_symT hp with [hL] using [hmul]
    · cases k with
      | zero => exact absurd ((end_iff hq (by simp; omega)).2 (by simp; omega)) hc
      | succ k =>
        refine ih k _ _ (by omega) ⟨by omega, ?_, by rw [hret1_18, hcode]⟩
        rw [show xs.length - 1 - k = j + 1 by omega]
        rv_closeT
        · exact step_ptr _ _
        · exact step_ptr _ _
        all_goals rw [body_val hinv_16 hpre_5 hlim hpre_7 hpre_9 hox hoy (by omega) (by omega)]
    have he := (end_iff hq (by simp; omega)).1 hc
    simp only [List.length_map] at he
    intro v hv
    rw [eqEvalRust_acc hlen, Option.some.injEq] at hv
    subst hv
    rw [← he, ← body_val hinv_16 hpre_5 hlim hpre_7 hpre_9 hox hoy (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  · refine ⟨by omega, ?_, by rv_closeT⟩
    rw [show xs.length - 1 - (xs.length - 1) = 0 by omega]
    rv_closeT
    all_goals first
      | exact start_ptr _
      | (rw [show acc xs ys 0 = 1 from rfl, Model.limbs_one]; rfl)

variable {env : Env}

/-- `PreB` at a heap end no lower than `NEXT`: both slices `OwnSlice`. -/
theorem preB_lower {need : Nat} {ret top : Word} {xs ys : List E} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env xs ys) ret top regs m) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) xs ys regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨h1, h2, hox, hoy⟩, hl⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨⟨h1, h2, OwnSliceB.lower hox hlim hn hle, OwnSliceB.lower hoy hlim hn hle⟩, hl⟩

/-- **`eq_eval`'s safety with no abort**: from both slices `OwnSlice` of one length it returns, writing nothing
    outside its stack. -/
theorem safeB {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
      OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11) (fun _ _ _ _ => True) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hx, hy, h13⟩, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨EqEvalSafeT.preT_of_ownSlice hx hy, by
      simp only [DotSafeT.elemsAt_length, h13]⟩, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

/-- `safeB`'s precondition at a heap end no lower than `NEXT`. -/
theorem safePre_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
      OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11) ret top regs m)
    (hle : (env.next m).toNat ≤ hE.toNat) :
    OwnSlice (env.lowerHeap hE) m (regs .x2) (regs .x10) (regs .x11).toNat ∧
      OwnSlice (env.lowerHeap hE) m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11 := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨hx, hy, h13⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  exact ⟨OwnSliceB.lower hx hlim hn hle, OwnSliceB.lower hy hlim hn hle, h13⟩

end Rv64mc.Proof.Multilinear.EqEvalB

/-- info: 'Rv64mc.Proof.Multilinear.EqEvalB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqEvalB.total

/-- info: 'Rv64mc.Proof.Multilinear.EqEvalB.safeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqEvalB.safeB
