/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_claim.Walk

  What the path of a block holds of its top-level statements and of its calls.
-/

module

public import LeanVM.Core.Memory.Eval
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Core.Memory.StaticSound
public import LeanVM.Guest.CoreMode.Fam.Down

/-!
# A block's path, statement by statement

* `walk_body`: a block ending in `ret []` after statements that do not return falls through those
  statements.
* `walk_calls`, `walk_callIn`: a call event of a path passes the check of the block's call sites
  (`Res.sitesB`).
* `walk_take`: the events of a prefix are those before the rest's.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_claim

open LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.B1

public section

variable {σ : Val}

/-- A call site: the function, the arguments, the returned values. -/
abbrev CallT := FnId × List V × List V

/-- The call `(f, args, rets)` is one of `L`: a check of a block's call sites (`Res.sitesB`). -/
@[expose] def callIn (L : List CallT) (f : FnId) (args rets : List V) : Bool :=
  L.contains (f, args, rets)

/-- **A block ending in `ret []` falls through the statements before**, none of which returns. -/
theorem walk_body {A : List Stmt} (hn : Stmt.noRetListS A = true) {es : List Ev} {vs : List V}
    (h : walk σ (A ++ [.ret []]) = .ret es vs) : walk σ A = .fall es ∧ vs = [] := by
  rw [walk_append] at h
  have hr : walk σ [.ret []] = .ret [] [] := by simp [walk, walk1, Out.seq]
  rcases walk_noRet (σ := σ) A hn with ⟨eA, hA⟩ | hA
  · rw [hA, hr] at h
    simp only [Out.seq, Out.pre, List.append_nil, Out.ret.injEq] at h
    exact ⟨h.1 ▸ hA, h.2.symm⟩
  · rw [hA] at h
    simp [Out.seq] at h

/-- **The events of a block's prefix** come first. -/
theorem walk_take {ss : List Stmt} {es : List Ev} (h : walk σ ss = .fall es) (k : ℕ) :
    ∃ eA eB, walk σ (ss.take k) = .fall eA ∧ es = eA ++ eB := by
  rw [← List.take_append_drop k ss, walk_append] at h
  cases hA : walk σ (ss.take k) with
  | fall eA =>
    rw [hA, Out.seq] at h
    cases hB : walk σ (ss.drop k) with
    | fall eB =>
      rw [hB] at h
      simp only [Out.pre, Out.fall.injEq] at h
      exact ⟨eA, eB, rfl, h.symm⟩
    | ret _ _ => rw [hB] at h; simp [Out.pre] at h
    | stuck => rw [hB] at h; simp [Out.pre] at h
  | ret e v =>
    rw [hA] at h
    simp [Out.seq] at h
  | stuck => rw [hA] at h; simp [Out.seq] at h

/-- **A call event of a path** is at a call site of the block, whose check `p` it passes. -/
theorem walk_calls {p : FnId → List V → List V → Bool} {ss : List Stmt}
    (hs : Res.sitesB p ss = true) {es : List Ev} (hw : walk σ ss = .fall es) {g : FnId}
    {args rets : List V} (he : Ev.call g args rets ∈ es) : p g args rets = true :=
  Res.walk_sites ss hs ⟨g, args, rets, true⟩ (by rw [hw]; exact mem_calls_of_call he)

/-- **A call event of a path whose call sites are among `L`** is one of `L`. -/
theorem walk_callIn {L : List CallT} {ss : List Stmt} (hs : Res.sitesB (callIn L) ss = true)
    {es : List Ev} (hw : walk σ ss = .fall es) {g : FnId} {args rets : List V}
    (he : Ev.call g args rets ∈ es) : (g, args, rets) ∈ L :=
  List.contains_iff_mem.mp (walk_calls hs hw he)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_claim
