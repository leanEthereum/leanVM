/-
  Rv64mc.Proof.Multilinear.PolyEvalOwn

  `poly_eval`'s second partial contract (`specOwn`), beside `PolyEval.spec`: the same postcondition
  (`PolyEval.Post`), from a slice none or owned by the caller (`PolyEvalOwnT.PreT`: `OwnSliceT.OwnSlice`) where
  `PolyEval.Pre` asks it allocated before (`Env.Live`). It is the total contract's precondition
  (`PolyEvalOwnT.specT`), so a caller's total proof discharges both at once.

  The proof is `PolyEval.ok`'s: the coefficients read by `PolyEvalOwnT.body_val` (through `OwnSlice.load`) in place
  of `PolyEval.body_val`, and the slice's bound from its arguments (`SliceArgs`) in place of `live_bound`.

  ## Main definitions

  * `specOwn`

  ## Main results

  * `loop`, `ok`
-/

import Rv64mc.Proof.Multilinear.PolyEval
import Rv64mc.Proof.Multilinear.PolyEvalOwnT

namespace Rv64mc.Proof.Multilinear.PolyEvalOwn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.PolyEval Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.PolyEval (hor hor_len hor_zero back_ptr exit_iff Inv)
open Rv64mc.Proof.Multilinear.PolyEvalOwnT (PreT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Multilinear.PolyEval (Link tmpl)

/-- **`poly_eval`'s contract over an owned slice**, function `i` of `p` with `need` bytes of stack. -/
def specOwn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs pt, Holds env p i need (PreT env cs pt) (Post cs pt)

/-- **The loop**, from its head about to read coefficient `j`. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (cs : List E) (pt : E)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needM : Nat} (hnM : 64 + needM ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (Post cs pt) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩) (hal : top.toNat % 16 = 0)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hx : EListAt m (regs .x10) (cs.map Model.limbs)) (ho : OwnSlice env m top (regs .x10) cs.length)
    (hq : (regs .x10).toNat + 16 * cs.length < 2 ^ 64) :
    ∀ j R M, j < cs.length → Inv env cs pt ret top regs m j R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 36, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  intro j
  induction j with
  | zero =>
    intro R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul]
    · exact absurd ((exit_iff (by omega)).2 rfl) hc
    · rw [← hor_zero, ← PolyEvalOwnT.body_val hinv_14 hnx hlim hx ho hj]
    · rw [← hor_zero, ← PolyEvalOwnT.body_val hinv_14 hnx hlim hx ho hj]
  | succ j ih =>
    intro R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul]
    · apply ih _ _ (by omega)
      rv_close
      · exact back_ptr _ _
      · rw [← PolyEvalOwnT.body_val hinv_14 hnx hlim hx ho hj]
      · rw [← PolyEvalOwnT.body_val hinv_14 hnx hlim hx ho hj]
    all_goals exact absurd ((exit_iff (by omega)).1 hc) (by omega)

/-- **`poly_eval` keeps its contract over an owned slice.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 64 + needM ≤ need) (hmul : Spec.Field.EMul.spec env p L.mul.idx needM) :
    specOwn env p i need := by
  intro cs pt
  rv_auto hp with [hL] using [hmul]
  all_goals have hlx := hpre_7.1
  all_goals simp only [Layouts.E.byteSize, List.length_map] at hlx
  iterate 2
    have h0 : cs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    rw [List.length_eq_zero_iff.1 h0]
    simp [Model.polyEvalRust, Model.limbs_zero, Model.eZero]
  have h0 : cs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  refine loop env p i L cs pt hp hL hnM hmul hk (by assumption) hpre_3 hpre_4 hpre_5 hpre_7 (hpre_2 ▸ hpre_8) hlx
    (cs.length - 1) _ _ (by omega) ?_
  rv_close
  · rw [List.length_map]; exact PolyEval.start_ptr (by omega) (by omega)
  · rw [show cs.length - 1 + 1 = cs.length by omega, hor_len, Model.limbs_zero]; rfl
  · rw [show cs.length - 1 + 1 = cs.length by omega, hor_len, Model.limbs_zero]; rfl

end Rv64mc.Proof.Multilinear.PolyEvalOwn

/-- info: 'Rv64mc.Proof.Multilinear.PolyEvalOwn.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.PolyEvalOwn.ok
