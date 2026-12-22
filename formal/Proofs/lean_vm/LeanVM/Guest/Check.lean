/-
  LeanVM.Guest.Check

  Tries keyed by `ℕ` (`ExecCore.lean`) read and written by raw numerals, for the kernel.
-/

module

public import LeanVM.Guest.ExecCore
public import LeanVM.Core
public import Common.KBits
import Mathlib.Util.CompileInductive

/-!
# Fast tries

`getF` and `setF` are `Trie.get` and `Trie.set` on the recursors and raw `Nat` operations, for the checks the kernel
evaluates; the lemmas on lists and limbs those checks' proofs share are here too.
-/

namespace LeanVM.Guest.Check

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-! ## Fast tries

`Trie.get` and `Trie.set` on the recursors and raw `Nat` operations, which the kernel evaluates
several times faster than the instance-based forms; equal to them (`getF_eq`, `setF_eq`). -/

section Fast

variable {α : Type}

/-- `Trie.get`, for the kernel. -/
noncomputable def getF (t : Trie α) : ℕ → Option α :=
  Trie.rec (motive := fun _ ↦ ℕ → Option α) (fun _ ↦ none)
    (fun v _ _ gl gr n ↦ Nat.rec (motive := fun _ ↦ Option α) v
      (fun m _ ↦ Bool.rec (gr (Nat.div m 2)) (gl (Nat.div m 2)) (Nat.beq (Nat.mod m 2) 0)) n) t

/-- `Trie.set`, for the kernel: the trie cased and the new child forced (`Trie.seq` unfolded) by `Trie.rec`
itself. The trie is evaluated by a nested call: hand it on evaluated (`Trie.seq`), not as a fold's
unevaluated accumulator. -/
noncomputable def setF (a : α) (d : ℕ) : Trie α → ℕ → Trie α :=
  Nat.rec (motive := fun _ ↦ Trie α → ℕ → Trie α) (fun t _ ↦ t)
    (fun _ s t n ↦ Trie.rec (motive := fun _ ↦ Trie α)
      (Nat.rec (motive := fun _ ↦ Trie α) (.node (some a) .nil .nil)
        (fun m _ ↦ Bool.rec
          (Trie.rec (motive := fun _ ↦ Trie α) (.node none .nil .nil)
            (fun v' l' r' _ _ ↦ .node none .nil (.node v' l' r')) (s .nil (Nat.div m 2)))
          (Trie.rec (motive := fun _ ↦ Trie α) (.node none .nil .nil)
            (fun v' l' r' _ _ ↦ .node none (.node v' l' r') .nil) (s .nil (Nat.div m 2)))
          (Nat.beq (Nat.mod m 2) 0)) n)
      (fun v l r _ _ ↦ Nat.rec (motive := fun _ ↦ Trie α) (.node (some a) l r)
        (fun m _ ↦ Bool.rec
          (Trie.rec (motive := fun _ ↦ Trie α) (.node v l .nil)
            (fun v' l' r' _ _ ↦ .node v l (.node v' l' r')) (s r (Nat.div m 2)))
          (Trie.rec (motive := fun _ ↦ Trie α) (.node v .nil r)
            (fun v' l' r' _ _ ↦ .node v (.node v' l' r') r) (s l (Nat.div m 2)))
          (Nat.beq (Nat.mod m 2) 0)) n) t) d

/-- A list's entries stored into the trie `t`, each evaluated, a later entry winning over an earlier
one of its key. -/
noncomputable def trieGo (l : List (ℕ × α)) : Trie α → Trie α :=
  List.rec (motive := fun _ ↦ Trie α → Trie α) (fun t ↦ t) (fun p _ k t ↦ (setF p.2 Exec.indexDepth t p.1).seq k) l

theorem trieGo_cons (p : ℕ × α) (l : List (ℕ × α)) (t : Trie α) :
    trieGo (p :: l) t = trieGo l (setF p.2 Exec.indexDepth t p.1) := Trie.seq_eq _ _

/-- The child a key `m + 1` goes to: the left one at `m` even, the right one otherwise, at
`m / 2`. -/
theorem key_succ (m : ℕ) : (Nat.beq (Nat.mod m 2) 0 = true ∧ (m + 1) % 2 = 1 ∧ (m + 1) / 2 = m / 2) ∨
    (Nat.beq (Nat.mod m 2) 0 = false ∧ (m + 1) % 2 ≠ 1 ∧ (m + 1) / 2 - 1 = m / 2) := by
  cases hb : Nat.beq (Nat.mod m 2) 0
  · have h : m % 2 ≠ 0 := Nat.ne_of_beq_eq_false hb
    exact Or.inr ⟨rfl, by omega, by omega⟩
  · have h : m % 2 = 0 := Nat.eq_of_beq_eq_true hb
    exact Or.inl ⟨rfl, by omega, by omega⟩

theorem getF_eq (t : Trie α) (n : ℕ) : getF t n = t.get n := by
  induction t generalizing n with
  | nil => rfl
  | node v l r ihl ihr =>
    rw [Trie.get_node]
    cases n with
    | zero => rfl
    | succ m =>
      show @Bool.rec (fun _ ↦ Option α) (getF r (Nat.div m 2)) (getF l (Nat.div m 2))
        (Nat.beq (Nat.mod m 2) 0) = _
      rw [ihl, ihr, ite_eq_right (Nat.succ_ne_zero m)]
      rcases key_succ m with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
      · rw [hb, ite_eq_left h1, h2]
        rfl
      · rw [hb, ite_eq_right h1, h2]
        rfl

theorem setF_eq (a : α) (d : ℕ) : ∀ (t : Trie α) (n : ℕ), setF a d t n = t.set a d n := by
  induction d with
  | zero => intro t n; rfl
  | succ d ih =>
    intro t n
    rw [Trie.set_succ]
    cases t with
    | nil =>
      cases n with
      | zero => rfl
      | succ m =>
        show @Bool.rec (fun _ ↦ Trie α) ((setF a d .nil (Nat.div m 2)).seq fun r ↦ Trie.node none .nil r)
          ((setF a d .nil (Nat.div m 2)).seq fun l ↦ Trie.node none l .nil)
          (Nat.beq (Nat.mod m 2) 0) = _
        rw [ih, Trie.seq_eq, Trie.seq_eq, ite_eq_right (Nat.succ_ne_zero m)]
        rcases key_succ m with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
        · rw [hb, ite_eq_left h1, h2]
          rfl
        · rw [hb, ite_eq_right h1, h2]
          rfl
    | node v l r =>
      cases n with
      | zero => rfl
      | succ m =>
        show @Bool.rec (fun _ ↦ Trie α) ((setF a d r (Nat.div m 2)).seq fun r ↦ Trie.node v l r)
          ((setF a d l (Nat.div m 2)).seq fun l ↦ Trie.node v l r)
          (Nat.beq (Nat.mod m 2) 0) = _
        rw [ih, ih, Trie.seq_eq, Trie.seq_eq, ite_eq_right (Nat.succ_ne_zero m)]
        rcases key_succ m with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
        · rw [hb, ite_eq_left h1, h2]
          rfl
        · rw [hb, ite_eq_right h1, h2]
          rfl

end Fast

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
