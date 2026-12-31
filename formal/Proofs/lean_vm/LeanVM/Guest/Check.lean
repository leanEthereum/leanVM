/-
  LeanVM.Guest.Check

  A list's trie, and the lemmas on lists and limbs that the kernel-evaluated checks' proofs share.
-/

module

public import LeanVM.Guest.ExecCore
public import LeanVM.Core
public import Common.KBits
import Mathlib.Util.CompileInductive

/-!
# What the checks share

`trieGo` stores a list of keys and values into a trie (`LeanVM/Core/Trie.lean`), for the checks the kernel evaluates;
the lemmas on lists and limbs those checks' proofs share are here too.
-/

namespace LeanVM.Guest.Check

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-! ## A list's trie -/

section

variable {α : Type}

/-- A list's entries stored into the trie `t`, each evaluated, a later entry winning over an earlier
one of its key. -/
noncomputable def trieGo (l : List (ℕ × α)) : Trie α → Trie α :=
  List.rec (motive := fun _ ↦ Trie α → Trie α) (fun t ↦ t) (fun p _ k t ↦ (Trie.setD p.2 Exec.indexDepth t p.1).seq k) l

theorem trieGo_cons (p : ℕ × α) (l : List (ℕ × α)) (t : Trie α) :
    trieGo (p :: l) t = trieGo l (Trie.setD p.2 Exec.indexDepth t p.1) := Trie.seq_eq _ _

/-- **A key's value in a list stored into a trie** is one of the list's entries, or the trie's own. -/
theorem trieGo_get : ∀ (l : List (ℕ × α)) (t : Trie α) {k : ℕ} {v : α},
    Trie.get (trieGo l t) k = some v → (k, v) ∈ l ∨ Trie.get t k = some v
  | [], _, _, _, h => .inr h
  | p :: l, t, _, _, h => by
    rw [trieGo_cons] at h
    rcases trieGo_get l _ h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases Trie.get_setD_some h with ⟨rfl, rfl⟩ | h
      · exact .inl (by simp)
      · exact .inr h

end

/-! ## Lists -/

theorem nth_eq {α : Type} {l : List α} {n : ℕ} {d : α} (h : n < l.length) : listElementOrDefault l n
    d = l[n] :=
  Option.some.inj ((nth_eq_getElem? d h).symm.trans (List.getElem?_eq_getElem h))

theorem nth_of_le {α : Type} : ∀ {l : List α} {n : ℕ} {d : α}, l.length ≤ n → listElementOrDefault l
    n d = d
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (by simp)
  | _ :: as, n + 1, _, h => nth_of_le (l := as) (by simpa using h)

/-! ## Limbs -/

/-- The bits of a limb. -/
def limbNat (x : E) (i : Fin 3) : ℕ := (x.limb i).toBitVec.toNat

end
end LeanVM.Guest.Check
