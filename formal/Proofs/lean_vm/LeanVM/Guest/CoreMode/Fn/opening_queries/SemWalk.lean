/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk

  The path of a flat block with calls (`B1.FlatC`): what the semantic contracts' obligations of the opening functions
  read of it.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesFlatC
public import LeanVM.Core.Memory.Eval

/-!
# The path of a flat block

A block of atoms, `match`es of atom arms, calls and dispatches (`B1.FlatC`) never returns: its path falls through or
is stuck (`walk_flatC`). On a path that falls through:

* each statement fell through, its events among the block's (`stmt_mem_walk`);
* each top-level atom is an event (`atom_mem_walk`), and each top-level call (`callS_mem_walk`);
* a dispatch's callee is at the index whose power of `g` is the selector's word (`pick_fall_idx`);
* each call event is a top-level call's, or a dispatch's on one of its callees, with its words (`call_mem_walk`);
* each dispatch has its call event (`dispatch_mem_walk`);
* events that hold make the block hold, statement by statement, calls in any relation (`blockOkC_of_walk`).

`walk_flatC_ret` splits a path that returns at a flat block's end; `prefix_of_mem` reads the events before a call.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.B1

public section

variable {σ : Val}

/-- **A prefix before an element it does not hold**: of `pre ++ x :: post = la ++ lb` with `x ∉ la`, `la`'s
elements are `pre`'s (a path's events before a call). -/
theorem prefix_of_mem {α : Type} {pre post la lb : List α} {x : α} (h : pre ++ x :: post = la ++ lb) (hx : x ∉ la) :
    (∀ e ∈ la, e ∈ pre) ∧ x ∈ lb := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2⟩ | ⟨c', rfl, h2⟩
  · cases a' with
    | nil =>
      rw [List.nil_append] at h2
      simp only [List.append_nil] at hx ⊢
      exact ⟨fun e he ↦ he, by rw [← h2]; exact List.mem_cons_self⟩
    | cons y a' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (List.mem_append_right _ (h2.1 ▸ List.mem_cons_self)) hx
  · exact ⟨fun e he ↦ List.mem_append_left _ he, by rw [h2]; simp⟩

private theorem walk_atoms_fall : ∀ {ss : List Stmt}, AllAtoms ss → ∃ es, walk σ ss = .fall es
  | [], _ => ⟨[], rfl⟩
  | s :: ss, h => by
    obtain ⟨a, rfl⟩ := h s (by simp)
    obtain ⟨es, hes⟩ := walk_atoms_fall (ss := ss) fun t ht ↦ h t (List.mem_cons_of_mem _ ht)
    exact ⟨.atom a :: es, by simp only [walk, walk1, hes, Out.seq, Out.pre, List.singleton_append]⟩

private theorem walkArms_atoms {x : V} : ∀ {arms : List (List Stmt)} (j : ℕ), (∀ a ∈ arms, AllAtoms a) →
    (∃ es, walkArms σ x j arms = .fall es) ∨ walkArms σ x j arms = .stuck
  | [], _, _ => .inr rfl
  | a :: as, j, h => by
    unfold walkArms
    split_ifs
    · exact .inl (walk_atoms_fall (h a (by simp)))
    · exact walkArms_atoms (j + 1) fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

private theorem pick_fall {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ),
    (∃ g ∈ fs, pick σ x args rets j fs = .fall [.call g args rets]) ∨ pick σ x args rets j fs = .stuck
  | [], _ => .inr rfl
  | f :: fs, j => by
    unfold pick
    split_ifs
    · exact .inl ⟨f, by simp, rfl⟩
    · rcases pick_fall fs (j + 1) with ⟨g, hg, h⟩ | h
      · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
      · exact .inr h

/-- What a statement of a flat block with calls does: an atom's, a call's or a picked callee's event, a `match`'s
arm's atoms, or stuck. -/
private theorem walk1_flatC {s : Stmt}
    (hs : (∃ a, s = .atom a) ∨ (∃ x arms, s = .match_ x arms ∧ ∀ arm ∈ arms, AllAtoms arm) ∨
      (∃ f args rets, s = .call f args rets) ∨ ∃ x fs args rets, s = .dispatch x fs args rets) :
    (∃ es, walk1 σ s = .fall es) ∨ walk1 σ s = .stuck := by
  rcases hs with ⟨a, rfl⟩ | ⟨x, arms, rfl, ha⟩ | ⟨f, args, rets, rfl⟩ | ⟨x, fs, args, rets, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact walkArms_atoms 0 ha
  · exact .inl ⟨_, rfl⟩
  · rcases pick_fall (σ := σ) (x := x) (args := args) (rets := rets) fs 0 with ⟨g, -, h⟩ | h
    · exact .inl ⟨_, h⟩
    · exact .inr h

/-- **A flat block with calls falls through or is stuck.** -/
theorem walk_flatC : ∀ {ss : List Stmt}, FlatC ss → (∃ es, walk σ ss = .fall es) ∨ walk σ ss = .stuck
  | [], _ => .inl ⟨[], rfl⟩
  | s :: ss, h => by
    rcases walk1_flatC (σ := σ) (h s (by simp)) with ⟨e1, h1⟩ | h1
    · rcases walk_flatC (flatC_cons h) with ⟨e2, h2⟩ | h2
      · exact .inl ⟨e1 ++ e2, by simp only [walk, h1, h2, Out.seq, Out.pre]⟩
      · exact .inr (by simp only [walk, h1, h2, Out.seq, Out.pre])
    · exact .inr (by simp only [walk, h1, Out.seq])

/-- **A path returning after a flat block** falls through the block. -/
theorem walk_flatC_ret {A B : List Stmt} (hA : FlatC A) {es : List Ev} {vs : List V}
    (h : walk σ (A ++ B) = .ret es vs) :
    ∃ esA esB, walk σ A = .fall esA ∧ walk σ B = .ret esB vs ∧ es = esA ++ esB := by
  rw [walk_append] at h
  rcases walk_flatC (σ := σ) hA with ⟨esA, hA'⟩ | hA'
  · rw [hA', Out.seq] at h
    cases hB : walk σ B with
    | fall _ => rw [hB] at h; simp [Out.pre] at h
    | ret esB vs' =>
      rw [hB] at h
      simp only [Out.pre, Out.ret.injEq] at h
      exact ⟨esA, esB, hA', by rw [h.2], h.1.symm⟩
    | stuck => rw [hB] at h; simp [Out.pre] at h
  · rw [hA'] at h; simp [Out.seq] at h

/-- **A statement of a block that falls through** falls through, its events among the block's. -/
theorem stmt_mem_walk {s : Stmt} : ∀ {ss : List Stmt} {es : List Ev}, walk σ ss = .fall es → s ∈ ss →
    ∃ es1, walk1 σ s = .fall es1 ∧ ∀ e ∈ es1, e ∈ es
  | [], _, _, h => by simp at h
  | a :: ss, es, h, hs => by
    rw [walk] at h
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨e1, h1, fun e he ↦ List.mem_append_left _ he⟩
    · obtain ⟨es1, hw, hsub⟩ := stmt_mem_walk h2 hs
      exact ⟨es1, hw, fun e he ↦ List.mem_append_right _ (hsub e he)⟩

/-- **A top-level call of a block that falls through is an event.** -/
theorem callS_mem_walk {g : FnId} {args rets : List V} {ss : List Stmt} {es : List Ev}
    (h : walk σ ss = .fall es) (hm : Stmt.call g args rets ∈ ss) : Ev.call g args rets ∈ es := by
  obtain ⟨es1, h1, hsub⟩ := stmt_mem_walk h hm
  simp only [walk1, Out.fall.injEq] at h1
  exact hsub _ (by rw [← h1]; exact List.mem_singleton_self _)

/-- The callee a dispatch picks is at the index whose power of `g` is the selector's word. -/
theorem pick_fall_idx {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ) {es : List Ev},
    pick σ x args rets j fs = .fall es →
      ∃ a, ∃ h : a < fs.length, σ x = ofK (addressOfIndex (j + a)) ∧ es = [.call fs[a] args rets]
  | [], _, _, h => by simp [pick] at h
  | f :: fs, j, es, h => by
    unfold pick at h
    split_ifs at h with hx
    · simp only [Out.fall.injEq] at h
      exact ⟨0, Nat.zero_lt_succ _, hx, h.symm⟩
    · obtain ⟨a, ha, hxa, rfl⟩ := pick_fall_idx fs (j + 1) h
      exact ⟨a + 1, Nat.succ_lt_succ ha, by rw [hxa, show j + 1 + a = j + (a + 1) by omega], rfl⟩

/-- **A top-level atom of a block that falls through is an event.** -/
theorem atom_mem_walk {a : Atom} : ∀ {ss : List Stmt} {es : List Ev}, walk σ ss = .fall es → Stmt.atom a ∈ ss →
    Ev.atom a ∈ es
  | [], _, _, h => by simp at h
  | s :: ss, es, h, ha => by
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [walk1, Out.fall.injEq] at h1
      exact List.mem_append_left _ (by rw [← h1]; exact List.mem_singleton_self _)
    · exact List.mem_append_right _ (atom_mem_walk h2 ha)

private theorem atoms_evs : ∀ {ss : List Stmt} {es : List Ev}, AllAtoms ss → walk σ ss = .fall es →
    ∀ e ∈ es, ∃ a, e = .atom a
  | [], es, _, h => by simp only [walk, Out.fall.injEq] at h; subst h; simp
  | s :: ss, es, hA, h => by
    obtain ⟨a, rfl⟩ := hA s (by simp)
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    simp only [walk1, Out.fall.injEq] at h1
    subst h1
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ⟨a, List.mem_singleton.mp he⟩
    · exact atoms_evs (fun t ht ↦ hA t (List.mem_cons_of_mem _ ht)) h2 e he

private theorem walkArms_evs {x : V} : ∀ {arms : List (List Stmt)} (j : ℕ) {es : List Ev}, (∀ a ∈ arms, AllAtoms a) →
    walkArms σ x j arms = .fall es → ∀ e ∈ es, ∃ a, e = .atom a
  | [], _, _, _, h => by simp [walkArms] at h
  | a :: as, j, es, hA, h => by
    unfold walkArms at h
    split_ifs at h
    · exact atoms_evs (hA a (by simp)) h
    · exact walkArms_evs (j + 1) (fun b hb ↦ hA b (List.mem_cons_of_mem _ hb)) h

private theorem pick_evs {x : V} {args rets : List V} : ∀ (fs : List FnId) (j : ℕ) {es : List Ev},
    pick σ x args rets j fs = .fall es → ∃ g ∈ fs, es = [.call g args rets]
  | [], _, _, h => by simp [pick] at h
  | f :: fs, j, es, h => by
    unfold pick at h
    split_ifs at h
    · simp only [Out.fall.injEq] at h; exact ⟨f, by simp, h.symm⟩
    · obtain ⟨g, hg, rfl⟩ := pick_evs fs (j + 1) h
      exact ⟨g, List.mem_cons_of_mem _ hg, rfl⟩

/-- **A call event of a flat block** is a top-level call's, or a dispatch's on one of its callees. -/
theorem call_mem_walk {g : FnId} {args rets : List V} : ∀ {ss : List Stmt} {es : List Ev}, FlatC ss →
    walk σ ss = .fall es → Ev.call g args rets ∈ es →
      Stmt.call g args rets ∈ ss ∨ ∃ x fs, Stmt.dispatch x fs args rets ∈ ss ∧ g ∈ fs
  | [], _, _, h, he => by simp only [walk, Out.fall.injEq] at h; subst h; simp at he
  | s :: ss, es, hF, h, he => by
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_append.mp he with he | he
    · rcases hF s (by simp) with ⟨a, rfl⟩ | ⟨x, arms, rfl, ha⟩ | ⟨f, a', r', rfl⟩ | ⟨x, fs, a', r', rfl⟩
      · simp only [walk1, Out.fall.injEq] at h1; subst h1; simp at he
      · obtain ⟨a, ha⟩ := walkArms_evs 0 ha h1 _ he
        cases ha
      · simp only [walk1, Out.fall.injEq] at h1
        subst h1
        rw [List.mem_singleton, Ev.call.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact .inl (by simp)
      · obtain ⟨g', hg', rfl⟩ := pick_evs fs 0 h1
        rw [List.mem_singleton, Ev.call.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact .inr ⟨x, fs, by simp, hg'⟩
    · rcases call_mem_walk (flatC_cons hF) h2 he with h | ⟨x, fs, h, hg⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨x, fs, List.mem_cons_of_mem _ h, hg⟩

/-- **A dispatch of a block that falls through** has its call event, on one of its callees. -/
theorem dispatch_mem_walk {x : V} {fs : List FnId} {args rets : List V} : ∀ {ss : List Stmt} {es : List Ev},
    walk σ ss = .fall es → Stmt.dispatch x fs args rets ∈ ss → ∃ g ∈ fs, Ev.call g args rets ∈ es
  | [], _, _, hd => by simp at hd
  | s :: ss, es, h, hd => by
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨g, hg, rfl⟩ := pick_evs fs 0 h1
      exact ⟨g, hg, List.mem_append_left _ (List.mem_singleton_self _)⟩
    · obtain ⟨g, hg, he⟩ := dispatch_mem_walk h2 hd
      exact ⟨g, hg, List.mem_append_right _ he⟩

/-- **A flat block whose path's events hold holds**, statement by statement, calls in any relation. -/
theorem blockOkC_of_walk {C : CallRel} {rd : Reader} {ss : List Stmt} (hF : FlatC ss) {es : List Ev}
    (h : walk σ ss = .fall es) (hh : ∀ e ∈ es, e.Holds rd σ) (hC : ∀ f a r, C f a r) : BlockOkC C rd σ ss := by
  have hs : (walk σ ss).Sat C rd σ True (fun _ ↦ True) := by
    rw [h]
    exact ⟨fun e he ↦ ⟨hh e he, fun f a r _ ↦ hC _ _ _⟩, trivial⟩
  exact ((holdsList_flatC hF True (fun _ ↦ True)).mp (holdsList_of_walk ss hs)).1

end

end LeanVM.Guest.CoreMode.Own.opening_queries
