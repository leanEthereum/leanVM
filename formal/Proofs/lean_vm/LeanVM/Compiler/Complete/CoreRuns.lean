/-
  LeanVM.Compiler.Complete.CoreRuns

  A path's atoms are its body's, and what the places of a `frameAddr` give.
-/

module

public import LeanVM.Compiler.Complete.ProgPlace
public import LeanVM.Compiler.Moded

/-!
# The atoms of a path

A path's atoms are its body's (`walk_atomsK`), so what holds of every `frameAddr` of a placed body
(`RunIn`, in `FnConds.runs`) holds on every path: its run is in consecutive cells, and its pointer,
if kept shifted, is shifted by the run's first cell (`RunIn.addrBase`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

section Atoms

variable {σ : Val}

theorem evs_seq_memK {o k : Out} {e : Ev} (h : e ∈ (o.seq k).evs) : e ∈ o.evs ∨ e ∈ k.evs := by
  rcases o with es | ⟨es, vs⟩ | _ <;> rcases k with es' | ⟨es', vs'⟩ | _ <;>
    simp_all [Out.seq, Out.pre, Out.evs]

theorem evs_pre_memK {o : Out} {es : List Ev} {e : Ev} (h : e ∈ (o.pre es).evs) :
    e ∈ es ∨ e ∈ o.evs := by
  rcases o with es' | ⟨es', vs⟩ | _ <;> simp_all [Out.pre, Out.evs]

theorem pick_noAtomK {x : V} {args rets : List V} : ∀ (gs : List FnId) (j : ℕ) {a : Atom},
    Ev.atom a ∉ (pick σ x args rets j gs).evs
  | [], _, a => by simp [pick, Out.evs]
  | g :: gs, j, a => by
    unfold pick
    split_ifs
    · simp [Out.evs]
    · exact pick_noAtomK gs (j + 1)

mutual
/-- **A statement's path's atoms are its atoms.** -/
theorem walk1_atomsK : ∀ (s : Stmt) {a : Atom}, Ev.atom a ∈ (walk1 σ s).evs → a ∈ atomsOfS s
  | .atom b, a, h => by
    simp only [walk1, Out.evs, List.mem_singleton, Ev.atom.injEq] at h
    simp [atomsOfS, h]
  | .ite c z m, a, h => by
    rw [walk1] at h
    rcases evs_pre_memK h with h | h
    · simp at h
    · simp only [atomsOfS, List.mem_append]
      split_ifs at h
      · exact Or.inl (walk_atomsK z h)
      · exact Or.inr (walk_atomsK m h)
  | .match_ x arms, a, h => by
    rw [walk1] at h
    exact walkArms_atomsK x arms 0 h
  | .call .., a, h => by simp [walk1, Out.evs] at h
  | .callIf c f args, a, h => by
    rw [walk1] at h
    split_ifs at h <;> simp [Out.evs] at h
  | .dispatch x gs args rets, a, h => by
    rw [walk1] at h
    exact absurd h (pick_noAtomK gs 0)
  | .ret _, a, h => by simp [walk1, Out.evs] at h

/-- **A block's path's atoms are its atoms.** -/
theorem walk_atomsK : ∀ (ss : List Stmt) {a : Atom}, Ev.atom a ∈ (walk σ ss).evs → a ∈ atomsOfL ss
  | [], a, h => by simp [walk, Out.evs] at h
  | s :: ss, a, h => by
    rw [walk] at h
    simp only [atomsOfL, List.mem_append]
    rcases evs_seq_memK h with h | h
    · exact Or.inl (walk1_atomsK s h)
    · exact Or.inr (walk_atomsK ss h)

theorem walkArms_atomsK (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {a : Atom},
    Ev.atom a ∈ (walkArms σ x j arms).evs → a ∈ atomsOfA arms
  | [], _, a, h => by simp [walkArms, Out.evs] at h
  | b :: bs, j, a, h => by
    unfold walkArms at h
    simp only [atomsOfA, List.mem_append]
    split_ifs at h
    · exact Or.inl (walk_atomsK b h)
    · exact Or.inr (walkArms_atomsK x bs (j + 1) h)
end

end Atoms

/-! ## Runs in consecutive cells -/

/-- The first cell of a run whose pointer is kept shifted. -/
theorem RunIn.addrBase {p : V} {run : List V} {locs : VMap Loc} (h : RunIn p run locs) {n e : ℕ}
    (hl : locs[p]? = some (.shifted n e)) :
    ∃ r0 rs, run = r0 :: rs ∧ locs[r0]? = some (.cell e) := by
  obtain ⟨b, hb, x, hx, he⟩ := h
  rw [hl] at hx
  cases hx
  obtain ⟨rfl, hne⟩ := he n e rfl
  obtain ⟨r0, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h0 := hb 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at h0
  exact ⟨r0, rs, rfl, h0⟩

end
end LeanVM.Compiler.Complete
