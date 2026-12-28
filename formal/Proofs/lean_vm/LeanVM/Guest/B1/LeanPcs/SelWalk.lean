/-
  LeanVM.Guest.B1.LeanPcs.SelWalk

  A body with a `match` on a selector walks, at its arm, a flat run.
-/

module

public import LeanVM.Core.Memory.SelArm
public import LeanVM.Guest.B1.Tables.FlatAt

/-!
# The walk of a body at an arm of its selector

A body whose `match`es are on one selector `V.n x` runs, when the selector's word is `g^r`, the
body at arm `r` (`Memory.selL x r`), each `match` its arm's block inline. Where that is a flat run
(atoms, calls, dispatches and branches of atoms), the body's walk is the run's events
(`walk_selFlat`): the `pre` of a placed completeness along the honest arm.

It is `B1/Place/OsPlaceR.lean`'s `walk_selRet` for a body with branches of atoms.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.B1

@[expose] public section

/-- **The body walks the flat run at its selector's arm**, where it returns: the selector's word
`g^r`, `r < n`, every `match` and `dispatch` on it of at most `n` arms, and the body at arm `r`
flat. -/
theorem walk_selFlat {σ : Val} {C : CallRel} {rd : Reader} {x r n : ℕ}
    (hx : σ (V.n x) = ofK (addressOfIndex r)) (hrn : r < n) (hn : n < 2 ^ 64 - 1)
    {body : List Stmt} {vs : List V} (harm : Memory.armLeL x n body = true)
    (hflat : (Memory.selL x r body).all Core.Stmt.flat = true)
    (hdo : ∀ s ∈ Memory.selL x r body, DispOk σ s) {next : Prop} {kret : List E → Prop}
    (hsat : (walk σ (body ++ [.ret vs])).Sat C rd σ next kret) :
    walk σ (body ++ [.ret vs]) = .ret ((Memory.selL x r body).flatMap (flEvs σ)) vs := by
  have hu : ∀ i < n, σ (V.n x) = ofK (addressOfIndex i) → i = r := fun i hi hxi ↦ by
    have he := congrArg logG (hxi.symm.trans hx)
    rwa [logG_spec (by omega), logG_spec (by omega)] at he
  have ho := Memory.outAg_seq (Memory.walk_sel hu body harm) (Memory.outAg_refl (walk σ [.ret vs]))
  rw [← Memory.walk_append, ← Memory.walk_append] at ho
  have hw := walk_flat σ vs (Memory.selL x r body) hflat hdo
  rcases ho with e | e
  · rw [← e, hw]
  · rw [e] at hsat
    exact hsat.elim

/-- **A returning walk of the body is the flat run at its selector's arm**: as `walk_selFlat`, from
a walk that returns. -/
theorem walk_sel_ret {σ : Val} {x r n : ℕ} (hx : σ (V.n x) = ofK (addressOfIndex r)) (hrn : r < n)
    (hn : n < 2 ^ 64 - 1) {body : List Stmt} {vs vs' : List V} {es : List Ev}
    (harm : Memory.armLeL x n body = true)
    (hflat : (Memory.selL x r body).all Core.Stmt.flat = true)
    (hdo : ∀ s ∈ Memory.selL x r body, DispOk σ s) (hw : walk σ (body ++ [.ret vs]) = .ret es vs') :
    es = (Memory.selL x r body).flatMap (flEvs σ) := by
  have hu : ∀ i < n, σ (V.n x) = ofK (addressOfIndex i) → i = r := fun i hi hxi ↦ by
    have he := congrArg logG (hxi.symm.trans hx)
    rwa [logG_spec (by omega), logG_spec (by omega)] at he
  have ho := Memory.outAg_seq (Memory.walk_sel hu body harm) (Memory.outAg_refl (walk σ [.ret vs]))
  rw [← Memory.walk_append, ← Memory.walk_append] at ho
  have hw' := walk_flat σ vs (Memory.selL x r body) hflat hdo
  rcases ho with e | e
  · rw [← e, hw', Out.ret.injEq] at hw
    exact hw.1.symm
  · rw [e] at hw
    cases hw

end
end LeanVM.Guest.B1.LeanPcs
