/-
  LeanVM.Core.Memory.Atoms

  The atoms of a block, and that a path's atoms are its block's.
-/

module

public import LeanVM.Core.Memory.Fresh
import Mathlib.Tactic.SplitIfs

/-!
# A path's atoms

`stmtAtoms`, `blockAtoms`, `armsAtoms`: the atoms a statement, a block, arms hold, those of their branches included; the
atoms of the path a valuation takes through a block are its block's (`walk_blockAtoms`).
-/

namespace LeanVM.Core.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-! ## The atoms of a block -/

mutual
/-- The atoms of a statement. -/
def stmtAtoms : Stmt → List Atom
  | .atom a => [a]
  | .ite _ z n => blockAtoms z ++ blockAtoms n
  | .match_ _ arms => armsAtoms arms
  | _ => []

/-- The atoms of a block. -/
def blockAtoms : List Stmt → List Atom
  | [] => []
  | s :: ss => stmtAtoms s ++ blockAtoms ss

/-- The atoms of arms. -/
def armsAtoms : List (List Stmt) → List Atom
  | [] => []
  | a :: as => blockAtoms a ++ armsAtoms as
end

/-- An atom statement of a block is among the atoms `blockAtoms` collects. -/
theorem mem_blockAtoms {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ blockAtoms ss
  | [], h => absurd h (by simp)
  | s :: ss, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [blockAtoms, stmtAtoms]
    · simp [blockAtoms, mem_blockAtoms h]

section Atoms

variable {σ : Val}

theorem evs_seq_mem {o k : Out} {e : Ev} (h : e ∈ (o.seq k).evs) : e ∈ o.evs ∨ e ∈ k.evs := by
  rcases o with es | ⟨es, vs⟩ | _ <;> rcases k with es' | ⟨es', vs'⟩ | _ <;>
    simp_all [Out.seq, Out.pre, Out.evs]

theorem evs_pre_mem {o : Out} {es : List Ev} {e : Ev} (h : e ∈ (o.pre es).evs) : e ∈ es ∨ e ∈ o.evs := by
  rcases o with es' | ⟨es', vs⟩ | _ <;> simp_all [Out.pre, Out.evs]

theorem pick_noAtom {x : V} {args rets : List V} : ∀ (gs : List FnId) (j : ℕ) {a : Atom},
    Ev.atom a ∉ (pick σ x args rets j gs).evs
  | [], _, a => by simp [pick, Out.evs]
  | g :: gs, j, a => by
    unfold pick
    split_ifs
    · simp [Out.evs]
    · exact pick_noAtom gs (j + 1)

mutual
/-- **A statement's path's atoms are its atoms.** -/
theorem walk1_blockAtoms : ∀ (s : Stmt) {a : Atom}, Ev.atom a ∈ (walk1 σ s).evs → a ∈ stmtAtoms s
  | .atom b, a, h => by
    simp only [walk1, Out.evs, List.mem_singleton, Ev.atom.injEq] at h
    simp [stmtAtoms, h]
  | .ite c z m, a, h => by
    rw [walk1] at h
    rcases evs_pre_mem h with h | h
    · simp at h
    · simp only [stmtAtoms, List.mem_append]
      split_ifs at h
      · exact Or.inl (walk_blockAtoms z h)
      · exact Or.inr (walk_blockAtoms m h)
  | .match_ x arms, a, h => by
    rw [walk1] at h
    exact walkArms_blockAtoms x arms 0 h
  | .call .., a, h => by simp [walk1, Out.evs] at h
  | .callIf c f args, a, h => by
    rw [walk1] at h
    split_ifs at h <;> simp [Out.evs] at h
  | .dispatch x gs args rets, a, h => by
    rw [walk1] at h
    exact absurd h (pick_noAtom gs 0)
  | .ret _, a, h => by simp [walk1, Out.evs] at h

/-- **A block's path's atoms are its atoms.** -/
theorem walk_blockAtoms : ∀ (ss : List Stmt) {a : Atom}, Ev.atom a ∈ (walk σ ss).evs → a ∈ blockAtoms ss
  | [], a, h => by simp [walk, Out.evs] at h
  | s :: ss, a, h => by
    rw [walk] at h
    simp only [blockAtoms, List.mem_append]
    rcases evs_seq_mem h with h | h
    · exact Or.inl (walk1_blockAtoms s h)
    · exact Or.inr (walk_blockAtoms ss h)

theorem walkArms_blockAtoms (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {a : Atom},
    Ev.atom a ∈ (walkArms σ x j arms).evs → a ∈ armsAtoms arms
  | [], _, a, h => by simp [walkArms, Out.evs] at h
  | b :: bs, j, a, h => by
    unfold walkArms at h
    simp only [armsAtoms, List.mem_append]
    split_ifs at h
    · exact Or.inl (walk_blockAtoms b h)
    · exact Or.inr (walkArms_blockAtoms x bs (j + 1) h)
end

end Atoms

end
end LeanVM.Core.Memory
