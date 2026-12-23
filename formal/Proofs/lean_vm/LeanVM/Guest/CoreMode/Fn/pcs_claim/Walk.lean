/-
  LeanVM.Guest.CoreMode.Fn.pcs_claim.Walk

  What the path of a block holds of its top-level statements and of its calls.
-/

module

public import LeanVM.Guest.Memory.Eval
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
public import LeanVM.Guest.Memory.StaticSound

/-!
# A block's path, statement by statement

* `walk_body`: a block ending in `ret []` after statements that do not return falls through those
  statements.
* `walk_mem`: each statement of a block that falls through has its events among the block's.
* `walk_calls`: a call event of a path is one a statement of the block names (`callsL`).
* `walk_take`: the events of a prefix are those before the rest's.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_claim

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.CoreMode.Own.opening_queries (walk_append_seq)

public section

variable {σ : Val}

/-- A call a statement may make: the function, the arguments, the returned values. -/
abbrev CallT := FnId × List V × List V

mutual
/-- The calls a statement may make. -/
@[expose] def callsS : Stmt → List CallT
  | .call f args rets => [(f, args, rets)]
  | .callIf _ f args => [(f, args, [])]
  | .dispatch _ fs args rets => fs.map (·, args, rets)
  | .ite _ z n => callsL z ++ callsL n
  | .match_ _ arms => callsA arms
  | _ => []
/-- The calls a block may make. -/
@[expose] def callsL : List Stmt → List CallT
  | [] => []
  | s :: ss => callsS s ++ callsL ss
/-- The calls a `match`'s arms may make. -/
@[expose] def callsA : List (List Stmt) → List CallT
  | [] => []
  | a :: as => callsL a ++ callsA as
end

/-- **A block ending in `ret []` falls through the statements before**, none of which returns. -/
theorem walk_body {A : List Stmt} (hn : Stmt.noRetListS A = true) {es : List Ev} {vs : List V}
    (h : walk σ (A ++ [.ret []]) = .ret es vs) : walk σ A = .fall es ∧ vs = [] := by
  rw [walk_append_seq] at h
  have hr : walk σ [.ret []] = .ret [] [] := by simp [walk, walk1, Out.seq]
  rcases walk_noRet (σ := σ) A hn with ⟨eA, hA⟩ | hA
  · rw [hA, hr] at h
    simp only [Out.seq, Out.pre, List.append_nil, Out.ret.injEq] at h
    exact ⟨h.1 ▸ hA, h.2.symm⟩
  · rw [hA] at h
    simp [Out.seq] at h

/-- **A statement of a block that falls through** falls through, its events among the block's. -/
theorem walk_mem {s : Stmt} : ∀ {ss : List Stmt} {es : List Ev}, walk σ ss = .fall es → s ∈ ss →
    ∃ es1, walk1 σ s = .fall es1 ∧ ∀ e ∈ es1, e ∈ es
  | [], _, _, h => by simp at h
  | a :: ss, es, h, hs => by
    rw [walk] at h
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨e1, h1, fun e he ↦ List.mem_append_left _ he⟩
    · obtain ⟨es1, hw, hsub⟩ := walk_mem h2 hs
      exact ⟨es1, hw, fun e he ↦ List.mem_append_right _ (hsub e he)⟩

/-- **The events of a block's prefix** come first. -/
theorem walk_take {ss : List Stmt} {es : List Ev} (h : walk σ ss = .fall es) (k : ℕ) :
    ∃ eA eB, walk σ (ss.take k) = .fall eA ∧ es = eA ++ eB := by
  rw [← List.take_append_drop k ss, walk_append_seq] at h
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

private theorem pre_eq_fall {o : Out} {es0 es : List Ev} (h : o.pre es0 = .fall es) :
    ∃ es1, o = .fall es1 ∧ es = es0 ++ es1 := by
  cases o with
  | fall e =>
    simp only [Out.pre, Out.fall.injEq] at h
    exact ⟨e, rfl, h.symm⟩
  | ret _ _ => simp [Out.pre] at h
  | stuck => simp [Out.pre] at h

private theorem pick_calls {x : V} {args rets : List V} {g : FnId} {a r : List V} :
    ∀ (fs : List FnId) (j : ℕ) {es : List Ev}, pick σ x args rets j fs = .fall es →
        Ev.call g a r ∈ es →
      g ∈ fs ∧ a = args ∧ r = rets
  | [], _, _, h, _ => by simp [pick] at h
  | f :: fs, j, es, h, he => by
    unfold pick at h
    split_ifs at h
    · simp only [Out.fall.injEq] at h
      subst h
      simp only [List.mem_singleton, Ev.call.injEq] at he
      exact ⟨he.1 ▸ List.mem_cons_self, he.2.1, he.2.2⟩
    · exact (pick_calls fs (j + 1) h he).imp_left (List.mem_cons_of_mem _)

mutual
private theorem walk1_calls {g : FnId} {args rets : List V} :
    ∀ (s : Stmt) {es : List Ev}, walk1 σ s = .fall es →
    Ev.call g args rets ∈ es → (g, args, rets) ∈ callsS s
  | .atom _, es, h, he => by
    simp only [walk1, Out.fall.injEq] at h
    subst h
    simp at he
  | .ite c z n, es, h, he => by
    rw [walk1] at h
    obtain ⟨es1, h1, rfl⟩ := pre_eq_fall h
    simp only [List.cons_append, List.nil_append, List.mem_cons, reduceCtorEq, false_or] at he
    rw [callsS]
    split_ifs at h1
    · exact List.mem_append_left _ (walk_calls z h1 he)
    · exact List.mem_append_right _ (walk_calls n h1 he)
  | .match_ x arms, es, h, he => by
    rw [walk1] at h
    rw [callsS]
    exact walkArms_calls x arms 0 h he
  | .call f a r, es, h, he => by
    simp only [walk1, Out.fall.injEq] at h
    subst h
    simp only [List.mem_singleton, Ev.call.injEq] at he
    simp [callsS, he.1, he.2.1, he.2.2]
  | .callIf c f a, es, h, he => by
    simp only [walk1, Out.fall.injEq] at h
    subst h
    by_cases hc : σ c = 0
    · simp [hc] at he
    · simp only [hc, ↓reduceIte, List.mem_cons, reduceCtorEq, Ev.call.injEq,
        List.not_mem_nil, or_false,
        false_or] at he
      simp [callsS, he.1, he.2.1, he.2.2]
  | .dispatch x fs a r, es, h, he => by
    rw [walk1] at h
    rw [callsS]
    obtain ⟨hg, rfl, rfl⟩ := pick_calls fs 0 h he
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  | .ret _, _, h, _ => by simp [walk1] at h

/-- **A call event of a path** names a function a statement of the block names. -/
theorem walk_calls {g : FnId} {args rets : List V} :
    ∀ (ss : List Stmt) {es : List Ev}, walk σ ss = .fall es →
    Ev.call g args rets ∈ es → (g, args, rets) ∈ callsL ss
  | [], es, h, he => by
    simp only [walk, Out.fall.injEq] at h
    subst h
    simp at he
  | s :: ss, es, h, he => by
    rw [walk] at h
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rw [callsL]
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ (walk1_calls s h1 he)
    · exact List.mem_append_right _ (walk_calls ss h2 he)

private theorem walkArms_calls {g : FnId} {args rets : List V} (x : V) :
    ∀ (arms : List (List Stmt)) (j : ℕ)
    {es : List Ev}, walkArms σ x j arms = .fall es → Ev.call g args rets ∈ es →
    (g, args, rets) ∈ callsA arms
  | [], _, _, h, _ => by simp [walkArms] at h
  | a :: as, j, es, h, he => by
    unfold walkArms at h
    rw [callsA]
    split_ifs at h
    · exact List.mem_append_left _ (walk_calls a h he)
    · exact List.mem_append_right _ (walkArms_calls x as (j + 1) h he)
end

end

end LeanVM.Guest.CoreMode.Own.pcs_claim
