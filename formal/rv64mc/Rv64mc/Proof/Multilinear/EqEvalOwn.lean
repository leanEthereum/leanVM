/-
  Rv64mc.Proof.Multilinear.EqEvalOwn

  `eq_eval`'s second partial contract (`specOwn`), beside `EqEval.spec`: the same postcondition (`EqEval.Post`), from
  slices each none or owned by the caller (`EqEvalOwnT.PreT`: `OwnSliceT.OwnSlice`) where `EqEval.Pre` asks them
  allocated before (`Env.Live`). `Placement::eq_above` passes a dangling empty vector and a point's suffix, where
  `EqEval.Pre` cannot hold. It is the total contract's precondition (`EqEvalOwnT.specT`), so a caller's total proof
  discharges both at once.

  The proof is `EqEval.ok`'s: the elements read by `EqEvalOwnT.body_val` (through `OwnSlice.load`) in place of
  `EqEval.body_val`, and the end pointer's bound from the window (`OwnSlice.end_lt`) in place of `live_bound`.

  ## Main definitions

  * `specOwn`

  ## Main results

  * `loop`, `ok`
-/

import Rv64mc.Proof.Multilinear.EqEval
import Rv64mc.Proof.Multilinear.EqEvalOwnT

namespace Rv64mc.Proof.Multilinear.EqEvalOwn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.EqEval Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.EqEval (acc eqEvalRust_acc step_ptr start_ptr end_iff len_eq len_zero Inv)
open Rv64mc.Proof.Multilinear.EqEvalOwnT (PreT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Multilinear.EqEval (Link tmpl)

/-- **`eq_eval`'s contract over owned slices**, function `i` of `p` with `need` bytes of stack. -/
def specOwn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, Holds env p i need (PreT env xs ys) (Post xs ys)

/-- **The loop**, from its head with `k + 1` elements to go. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (xs ys : List E)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needM : Nat} (hnM : 48 + needM ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (Post xs ys) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hal : top.toNat % 16 = 0)
    (hx : EListAt m (regs .x10) (xs.map Model.limbs)) (hy : EListAt m (regs .x12) (ys.map Model.limbs))
    (hox : OwnSlice env m top (regs .x10) xs.length) (hoy : OwnSlice env m top (regs .x12) ys.length)
    (hq : (regs .x12).toNat + 16 * (List.map Model.limbs xs).length + 8 < 2 ^ 64) (hlen : xs.length = ys.length) :
    ∀ k j R M, j + k + 1 = xs.length → Inv env xs ys ret top regs m j R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  intro k
  induction k with
  | zero =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul]
    · exact absurd ((end_iff hq (by simp; omega)).2 (by simp; omega)) hc
    intro v hv
    rw [eqEvalRust_acc hlen, Option.some.injEq] at hv
    subst hv
    rw [show xs.length = j + 1 by omega,
      ← EqEvalOwnT.body_val hinv_16 hnx hlim hx hy hox hoy (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul]
    · apply ih (j + 1) _ _ (by omega)
      rv_close
      · exact step_ptr _ _
      · exact step_ptr _ _
      · rw [EqEvalOwnT.body_val hinv_16 hnx hlim hx hy hox hoy (by omega) (by omega)]
      · rw [EqEvalOwnT.body_val hinv_16 hnx hlim hx hy hox hoy (by omega) (by omega)]
    exact absurd ((end_iff hq (by simp; omega)).1 hc) (by simp; omega)

/-- **`eq_eval` keeps its contract over owned slices.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needF : Nat} (hnM : 48 + needM ≤ need) (hnF : 48 + needF ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    (hfail : Spec.Runtime.NoReturn env p L.assertFailedUsizeUsize.idx needF) : specOwn env p i need := by
  intro xs ys
  rv_auto hp with [hL] using [hmul, hfail]
  all_goals have hlx := hpre_7.1
  all_goals have hly := hpre_9.1
  all_goals simp only [Layouts.E.byteSize, List.length_map] at hlx hly
  all_goals have hlen : xs.length = ys.length := by simpa using len_eq (by simp; omega) (by simp; omega) hc_1
  · intro v hv
    rw [eqEvalRust_acc hlen, Option.some.injEq] at hv
    subst hv
    have h0 : xs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    simp [acc, h0, Model.limbs_one, Model.eOne]
  have h0 : xs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  have hq : (regs .x12).toNat + 16 * (List.map Model.limbs xs).length + 8 < 2 ^ 64 := by
    have := OwnSlice.end_lt hpre_11 (by omega); simp only [List.length_map]; omega
  refine loop env p i L xs ys hp hL hnM hmul hk hpre_3 hpre_4 hpre_5 (by assumption) hpre_7 hpre_9
    (hpre_2 ▸ hpre_10) (hpre_2 ▸ hpre_11) hq hlen (xs.length - 1) 0 _ _ (by omega) ?_
  rv_close
  all_goals first
    | exact start_ptr _
    | (rw [show acc xs ys 0 = 1 from rfl, Model.limbs_one]; rfl)

end Rv64mc.Proof.Multilinear.EqEvalOwn

/-- info: 'Rv64mc.Proof.Multilinear.EqEvalOwn.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqEvalOwn.ok
