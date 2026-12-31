/-
  LeanVM.Compiler.Kernel.Moded

  The hints of a function by position and the jump tables' slots, read as the kernel reads them.
-/

module

public import LeanVM.Compiler.Moded
public import LeanVM.Compiler.Kernel.Hints
public import LeanVM.Compiler.Kernel.Trie

/-!
# What the modedness check reads, for the kernel

`modedB` takes a function's hints as a map from positions. `hintsOf (hintsTrieS hs)` reads them from a trie that holds
the nonempty hint lists `hs` by position (`hintsSparse`): `hintsOf_sparse`, it is the list they come from.

`tablesBK` is `tablesB` on the slots as a list (`tablesBK_eq`): the kernel evaluates an array as the list it wraps.
-/

namespace LeanVM.Compiler

open LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## The hints in a trie -/

/-- The hint lists `hs` from position `i` on, added to `m`: each nonempty list at its position. -/
def hintsTrieFrom : Nat → NMap (List LHint) → List (List LHint) → NMap (List LHint)
  | _, m, [] => m
  | i, m, x :: xs => hintsTrieFrom (i + 1) (if x.isEmpty then m else m.insert i x) xs

/-- The trie of hints given by position (`hintsSparse`). -/
def hintsTrieS (hs : List (Nat × List LHint)) : NMap (List LHint) :=
  hs.foldl (fun m x => m.insert x.1 x.2) {}

theorem hintsTrieFrom_sparse : ∀ (xs : List (List LHint)) (i : Nat) (m : NMap (List LHint)),
    hintsTrieFrom i m xs = (hintsSparse i xs).foldl (fun m x => m.insert x.1 x.2) m
  | [], _, _ => rfl
  | x :: xs, i, m => by
      rw [hintsTrieFrom, hintsSparse, hintsTrieFrom_sparse xs]
      split <;> rfl

/-- The hints at position `pos` the trie gives. -/
def hintsOf (m : NMap (List LHint)) (pos : Nat) : List LHint := (m.get? pos).getD []

theorem hintsOf_from : ∀ (xs : List (List LHint)) (i : Nat) (m : NMap (List LHint)),
    (∀ q, i ≤ q → m.get? q = none) → ∀ p,
    hintsOf (hintsTrieFrom i m xs) p = if p < i then hintsOf m p else xs.getD (p - i) []
  | [], i, m, hm, p => by
      simp only [hintsTrieFrom, List.getD_nil]
      by_cases h : p < i
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, hintsOf, hm p (by omega), Option.getD_none]
  | x :: xs, i, m, hm, p => by
      have hm' : ∀ q, i + 1 ≤ q →
          (if x.isEmpty then m else m.insert i x).get? q = none := by
        intro q hq
        split
        · exact hm q (by omega)
        · simp only [NMap.get?_insert, show q ≠ i by omega, ↓reduceIte, hm q (by omega)]
      rw [hintsTrieFrom, hintsOf_from xs (i + 1) _ hm' p]
      rcases Nat.lt_trichotomy p i with h1 | h2 | h3
      · have h4 : p < i + 1 := by omega
        simp only [h4, h1, ↓reduceIte, hintsOf]
        split
        · rfl
        · simp only [NMap.get?_insert, show p ≠ i by omega, ↓reduceIte]
      · subst h2
        have h4 : p < p + 1 := Nat.lt_succ_self p
        simp only [h4, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.getD_cons_zero, hintsOf]
        split
        · next he => simp [hm p (Nat.le_refl _), List.isEmpty_iff.mp he]
        · simp [NMap.get?_insert]
      · have h4 : ¬ p < i + 1 := by omega
        have h5 : ¬ p < i := by omega
        simp only [h4, h5, ↓reduceIte]
        obtain ⟨k, hk⟩ : ∃ k, p - i = k + 1 := ⟨p - i - 1, by omega⟩
        rw [hk, show p - (i + 1) = k by omega]
        simp

/-- **The trie of the nonempty hint lists by position reads the lists.** -/
theorem hintsOf_sparse (hs : List (List LHint)) : hintsOf (hintsTrieS (hintsSparse 0 hs)) = fun p => hs.getD p [] := by
  funext p
  rw [hintsTrieS, ← hintsTrieFrom_sparse, hintsOf_from _ 0 {} (fun _ _ => rfl) p]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

/-! ## The jump tables' slots -/

/-- A slot holds what a table entry asks: `some f` the entry of `f`. -/
def tableSlotOk (s : Option KVal) : Option FnId → Bool
  | some f => s == some (.entry f)
  | none => true

/-- The slots from `r` on hold the entries `es`: as many slots, each as `tableSlotOk` asks. -/
def tableSlotsFrom : List KVal → List (Option FnId) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | s :: rs, e :: es => tableSlotOk (some s) e && tableSlotsFrom rs es

theorem tableSlotsFrom_iff : ∀ (r : List KVal) (es : List (Option FnId)), es.length ≤ r.length →
    (tableSlotsFrom r es = true ↔ ∀ i (h : i < es.length), tableSlotOk r[i]? es[i] = true)
  | _, [], _ => by simp [tableSlotsFrom]
  | [], _ :: _, h => by simp at h
  | s :: rs, e :: es, h => by
      simp only [tableSlotsFrom, Bool.and_eq_true, tableSlotsFrom_iff rs es (by simpa using h)]
      constructor
      · rintro ⟨h0, hr⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => simpa using hr i (by simpa using hi)
      · intro hall
        exact ⟨hall 0 (by simp), fun i hi => hall (i + 1) (by simpa using hi)⟩

/-- **`tablesB` for the kernel**: the slots as a list, their number `n`, each table's entries read
walking the slots from its first. -/
def tablesBK (S : Slots) (f : FnId) (slots : List KVal) (n : Nat) (body : List PStmt) : Bool :=
  (tablesOf body).all fun t => decide (t.1 + t.2.length ≤ n) && S.seesRun (S.keys.fn f) t.1 t.2.length &&
    tableSlotsFrom (slots.drop t.1) t.2

theorem tablesBK_eq (S : Slots) (f : FnId) (body : List PStmt) :
    tablesBK S f S.vals.toList S.size body = tablesB S f body := by
  unfold tablesBK tablesB
  congr 1
  funext t
  by_cases hn : t.1 + t.2.length ≤ S.size
  · simp only [hn, decide_true, Bool.true_and]
    congr 1
    have hn : t.1 + t.2.length ≤ S.vals.size := hn
    rw [Bool.eq_iff_iff, tableSlotsFrom_iff _ _ (by simp; omega), List.all_eq_true]
    have hq : ∀ q : Option FnId × Nat, (match q.1 with
        | some f => S.vals[t.1 + q.2]? == some (KVal.entry f)
        | none => true) = tableSlotOk (S.vals.toList.drop t.1)[q.2]? q.1 := by
      intro q
      rw [List.getElem?_drop, Array.getElem?_toList]
      cases q.1 <;> rfl
    constructor
    · intro h q hm
      rw [List.mem_zipIdx_iff_getElem?] at hm
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hm
      refine (hq q).trans ?_
      rw [← he]
      exact h q.2 hi
    · intro h i hi
      exact (hq (t.2[i], i)).symm.trans
        (h (t.2[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))
  · simp [hn]

end
end LeanVM.Compiler
