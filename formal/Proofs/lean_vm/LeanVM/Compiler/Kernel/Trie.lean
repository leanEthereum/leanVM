/-
  LeanVM.Compiler.Kernel.Trie

  Maps from positions for the kernel's evaluation: a list's entries by index in a trie, read in
  logarithmic steps where `Array.getD` and `List.getD` take linear ones.
-/

module

public import LeanVM.Compiler.Map

/-!
# Lists by index

The kernel evaluates an `Array` as the list it wraps: reading entry `i` walks `i` cells, and a
loop over the indices of an array reads each entry so, quadratic in its length. `NMap.ofList l`
holds entry `i` of `l` at key `i` of a trie (`Compiler.Map`), whose reads take as many steps as
the key has binary digits (`get?_ofList`).

`ofList` stores the entries one by one, each down a path from the root, and the kernel rebuilds
the trie at each store: on a list of a few thousand entries that is most of a check. `ofListK`
builds the same map down from the root, entry `0` there and the others split between the
children (`halves`), only as far as a read reaches (`get?_ofListK`). `listAt l d i` reads entry
`i` of `l` so; compiled, it reads `ofList` (`listAt_eq_listAtC`).
-/

namespace LeanVM.Compiler.NMap

variable {α : Type}

/-- The entries of `l` stored from key `k` on, into `m`. -/
@[expose] public def ofListFrom (m : NMap α) (k : ℕ) : List α → NMap α
  | [] => m
  | a :: as => ofListFrom (m.insert k a) (k + 1) as

/-- The entries of `l`, entry `i` at key `i`. -/
@[expose] public def ofList (l : List α) : NMap α := ofListFrom {} 0 l

public theorem get?_ofListFrom : ∀ (l : List α) (m : NMap α) (k i : ℕ),
    (ofListFrom m k l).get? i = if k ≤ i then l[i - k]?.or (m.get? i) else m.get? i
  | [], m, k, i => by simp [ofListFrom]
  | a :: as, m, k, i => by
      rw [ofListFrom, get?_ofListFrom as, get?_insert]
      by_cases h : i = k
      · subst h
        simp
      · by_cases h' : k ≤ i
        · obtain ⟨d, rfl⟩ : ∃ d, i = k + (d + 1) := ⟨i - k - 1, by omega⟩
          simp [show k + 1 ≤ k + (d + 1) by omega, show k + (d + 1) - (k + 1) = d by omega,
            show k + (d + 1) - k = d + 1 by omega]
        · simp [h, h', show ¬k + 1 ≤ i by omega]

/-- **Entry `i` of `l` is at key `i`.** -/
public theorem get?_ofList (l : List α) (i : ℕ) : (ofList l).get? i = l[i]? := by
  rw [ofList, get?_ofListFrom]
  simp

/-- The cells of a list at even and at odd positions. -/
@[expose] public noncomputable def halves (l : List α) : List α × List α :=
  List.rec (motive := fun _ => List α × List α) ([], []) (fun a _ r => (a :: r.2, r.1)) l

public theorem halves_get : ∀ (l : List α) (m : ℕ),
    (halves l).1[m]? = l[2 * m]? ∧ (halves l).2[m]? = l[2 * m + 1]?
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, m => by
      change (a :: (halves l).2)[m]? = _ ∧ (halves l).1[m]? = _
      refine ⟨?_, by rw [(halves_get l m).1, List.getElem?_cons_succ]⟩
      cases m with
      | zero => rfl
      | succ m =>
        rw [List.getElem?_cons_succ, (halves_get l m).2, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          List.getElem?_cons_succ]

public theorem halves_length (l : List α) :
    (halves l).1.length ≤ l.length ∧ (halves l).2.length ≤ l.length := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons a l ih =>
    change (halves l).2.length + 1 ≤ l.length + 1 ∧ (halves l).1.length ≤ l.length + 1
    omega

/-- The trie of `l`, entry `i` at key `i`, built down from the root, `f` levels at most. -/
@[expose] public noncomputable def trieOf : ℕ → List α → Trie α :=
  Nat.rec (motive := fun _ => List α → Trie α) (fun _ => .nil)
    (fun _ ih l => List.casesOn (motive := fun _ => Trie α) l .nil fun a t =>
      .node (some a) (ih (halves t).1) (ih (halves t).2))

public theorem get_trieOf : ∀ (f : ℕ) (l : List α), l.length ≤ f → ∀ i, (trieOf f l).getC i = l[i]?
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => absurd h (by simp)
  | _ + 1, [], _, _ => rfl
  | f + 1, a :: t, h, i => by
      have ht := halves_length t
      have h1 : (halves t).1.length ≤ f := by simp at h; omega
      have h2 : (halves t).2.length ≤ f := by simp at h; omega
      change Trie.getC (.node (some a) (trieOf f (halves t).1) (trieOf f (halves t).2)) i = _
      rw [Trie.getC]
      by_cases h0 : i = 0
      · subst h0
        rfl
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [ite_eq_right h0, List.getElem?_cons_succ]
        by_cases hj : (j + 1) % 2 = 1
        · rw [ite_eq_left hj, get_trieOf f _ h1, (halves_get t _).1, show 2 * ((j + 1) / 2) = j by omega]
        · rw [ite_eq_right hj, get_trieOf f _ h2, (halves_get t _).2, show 2 * ((j + 1) / 2 - 1) + 1 = j by omega]

/-- **Entry `i` of `l` at key `i`**, the trie built down from its root. -/
@[expose] public noncomputable def ofListK (l : List α) : NMap α := ⟨trieOf l.length l⟩

public theorem get?_ofListK (l : List α) (i : ℕ) : (ofListK l).get? i = l[i]? := by
  change (trieOf l.length l).get i = _
  rw [Trie.get_eq_getC, get_trieOf _ _ (Nat.le_refl _)]

end LeanVM.Compiler.NMap

namespace LeanVM.Compiler

variable {α : Type}

/-- **Entry `i` of `l`**, `d` past its end, read from `NMap.ofListK`. -/
@[expose] public noncomputable def listAt (l : List α) (d : α) (i : ℕ) : α :=
  ((NMap.ofListK l).get? i).getD d

/-- `listAt`, compiled: the trie built by `NMap.ofList`. -/
@[expose] public def listAtC (l : List α) (d : α) : ℕ → α :=
  let t := NMap.ofList l
  fun i => (t.get? i).getD d

public theorem listAt_eq (l : List α) (d : α) (i : ℕ) : listAt l d i = l.getD i d := by
  simp [listAt, NMap.get?_ofListK, List.getD_eq_getElem?_getD]

@[csimp] public theorem listAt_eq_listAtC : @listAt = @listAtC := by
  funext α l d i
  simp [listAt_eq, listAtC, NMap.get?_ofList, List.getD_eq_getElem?_getD]

end LeanVM.Compiler
