/-
  LeanVM.Guest.B1.Sig.PlacedZeroChunks

  `PlacedZero`'s check on a block cut into chunks: the values of a long body's check, one kernel
  run per chunk, from the states between them.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZero

/-!
# A check in chunks

The check of a body of some hundred thousand statements (`main_loop2`) is too much for one kernel
run. A body cut into chunks (`pieces`) has its facts (`anL`) and its check (`chkL`) given chunk by
chunk: a chunk's claim is its result from the state its predecessor's claim ends in. `anL_chain`
and `chkL_chain` join the claims, the last chunk's the one the chain ends in.
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Guest.Core

@[expose] public section

/-- A body cut into chunks of the given lengths, and what remains after them. -/
def pieces : List ℕ → List Stmt → List (List Stmt) × List Stmt
  | [], b => ([], b)
  | n :: ns, b =>
    match pieces ns (b.drop n) with
    | (cs, l) => (b.take n :: cs, l)

theorem pieces_length : ∀ (ns : List ℕ) (b : List Stmt), (pieces ns b).1.length = ns.length
  | [], _ => rfl
  | n :: ns, b => by simp [pieces, pieces_length ns]

theorem pieces_flatten : ∀ (ns : List ℕ) (b : List Stmt), (pieces ns b).1.flatten ++ (pieces ns b).2 = b
  | [], _ => rfl
  | n :: ns, b => by
    have := pieces_flatten ns (b.drop n)
    simp only [pieces, List.flatten_cons, List.append_assoc, this, List.take_append_drop]

variable (sm rp : FnId → List ℕ) (rp0 : List ℕ)

theorem meetO_assoc (a b c : Option ℕ) : meetO (meetO a b) c = meetO a (meetO b c) := by
  cases a <;> cases b <;> cases c <;> simp [meetO, Nat.and_assoc]

/-- **A block's facts, by its parts**: the facts of `A` and then those of `B` from where `A` falls through. -/
theorem anL_append (S : ℕ) : ∀ (A B : List Stmt), anL sm rp0 S (A ++ B) =
    (match (anL sm rp0 S A).1 with
      | none => none
      | some S' => (anL sm rp0 S' B).1,
     match (anL sm rp0 S A).1 with
      | none => (anL sm rp0 S A).2
      | some S' => meetO (anL sm rp0 S A).2 (anL sm rp0 S' B).2)
  | [], B => by simp [anL, meetO]
  | x :: A, B => by
    rw [List.cons_append]
    cases h : (an1 sm rp0 S x).1 with
    | none => simp [anL, h]
    | some S1 =>
      have ih := anL_append S1 A B
      cases h1 : (anL sm rp0 S1 A).1 with
      | none => simp [anL, h, ih, h1]
      | some S' => simp [anL, h, ih, h1, meetO_assoc]

/-- **`n` chunks' facts, then a last block's**: each chunk's claim from the state its predecessor's ends in,
`S i` the state before chunk `i`. -/
theorem anL_chain : ∀ (cs : List (List Stmt)) (S : ℕ → ℕ) (r : ℕ → Option ℕ) (l : List Stmt),
    (∀ i < cs.length, anL sm rp0 (S i) (cs.getD i []) = (some (S (i + 1)), r i)) →
    anL sm rp0 (S 0) (cs.flatten ++ l) =
      ((anL sm rp0 (S cs.length) l).1,
       (List.range cs.length).foldr (fun i a ↦ meetO (r i) a) (anL sm rp0 (S cs.length) l).2)
  | [], S, r, l, _ => by simp
  | c :: cs, S, r, l, h => by
    have h0 := h 0 (by simp)
    have ih := anL_chain cs (fun i ↦ S (i + 1)) (fun i ↦ r (i + 1)) l fun i hi ↦ by
      simpa using h (i + 1) (by simpa using hi)
    rw [List.flatten_cons, List.append_assoc, anL_append]
    simp only [List.getD_cons_zero] at h0
    rw [h0]
    simp only [ih, List.length_cons, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

/-- The check of a block up to where `A` ends: its bad values so far and the state it ends in, none when it
does not fall through. -/
def chkP (S : ℕ) (nF nR : List Tag) : List Stmt → List Tag × Option (ℕ × List Tag)
  | [] => ([], some (S, nF))
  | x :: xs =>
    match (an1 sm rp0 S x).1 with
    | none => ((chk1 sm rp rp0 S nF nR x).2, none)
    | some S1 =>
      match chkP S1 (chk1 sm rp rp0 S nF nR x).1 nR xs with
      | (b, st) => ((chk1 sm rp rp0 S nF nR x).2 ++ b, st)

/-- **A block's check, by its parts.** -/
theorem chkL_append (nR : List Tag) : ∀ (S : ℕ) (nF : List Tag) (A B : List Stmt),
    chkL sm rp rp0 S nF nR (A ++ B) = (chkP sm rp rp0 S nF nR A).1 ++
      match (chkP sm rp rp0 S nF nR A).2 with
      | none => []
      | some (S', nF') => chkL sm rp rp0 S' nF' nR B
  | S, nF, [], B => by simp [chkP]
  | S, nF, x :: A, B => by
    rw [List.cons_append]
    cases h : (an1 sm rp0 S x).1 with
    | none => simp [chkL, chkP, h]
    | some S1 =>
      have ih := chkL_append nR S1 (chk1 sm rp rp0 S nF nR x).1 A B
      simp only [chkL, chkP, h, ih]
      rcases chkP sm rp rp0 S1 (chk1 sm rp rp0 S nF nR x).1 nR A with ⟨b, st⟩
      simp

/-- **`n` chunks' checks, then a last block's**: chunk `i` from the state `S i` and needs `nF i` ends in the next
ones, all its bad values satisfying `Q`, and so do the last block's. -/
theorem chkL_chain (nR : List Tag) (Q : Tag → Prop) : ∀ (cs : List (List Stmt)) (S : ℕ → ℕ) (nF : ℕ → List Tag)
    (l : List Stmt),
    (∀ i < cs.length, (chkP sm rp rp0 (S i) (nF i) nR (cs.getD i [])).2 = some (S (i + 1), nF (i + 1)) ∧
      ∀ p ∈ (chkP sm rp rp0 (S i) (nF i) nR (cs.getD i [])).1, Q p) →
    (∀ p ∈ chkL sm rp rp0 (S cs.length) (nF cs.length) nR l, Q p) →
    ∀ p ∈ chkL sm rp rp0 (S 0) (nF 0) nR (cs.flatten ++ l), Q p
  | [], S, nF, l, _, hl => by simpa using hl
  | c :: cs, S, nF, l, h, hl => by
    have h0 := h 0 (by simp)
    have ih := chkL_chain nR Q cs (fun i ↦ S (i + 1)) (fun i ↦ nF (i + 1)) l (fun i hi ↦ by
      simpa using h (i + 1) (by simpa using hi)) (by simpa using hl)
    rw [List.flatten_cons, List.append_assoc, chkL_append]
    simp only [List.getD_cons_zero] at h0
    rw [h0.1]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h0.2 p hp
    · exact ih p hp

end

end LeanVM.Guest.B1.Sig.PlacedZero
