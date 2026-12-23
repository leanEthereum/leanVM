module

public import NativeVm.Transcript.Sort
public import NativeRustcVm.Transcript.Frame

/-!
# `insD` as `ins_d` computes it

`ins_d` scans for the first position not below `x` (`k`: every earlier one below, the one at `k`
not), then keeps the list if `x` is there, or inserts `x` at `k` (`insD_of_scan`). It moves the
words up from the top down: the words at `idx ≤ j` the list's, those above its `idx - 1`-th
(`shifted ps j`), until `j = k`, where it stores `x` (`final`).

The words at `p` as a partial map from indices (`ArrAt`): a list's words (`ArrAt.wordsAt`,
`ArrAt.of_wordsAt`).
-/

namespace NativeVm.Transcript

@[expose] public section

/-- The words at `idx ≤ j` the list's, those above its `idx - 1`-th. -/
def shifted (ps : List UInt64) (j idx : Nat) : Option UInt64 :=
  if idx ≤ j then ps[idx]? else ps[idx - 1]?

end

public section

theorem lt_total_u64 {a x : UInt64} (h1 : ¬ x < a) (h2 : x ≠ a) : a < x := by
  rw [UInt64.lt_iff_toNat_lt] at h1 ⊢
  have : x.toNat ≠ a.toNat := fun e ↦ h2 (UInt64.toNat_inj.mp e)
  omega

/-- **`insD` from its scan**: `k` the first position not below `x`. -/
theorem insD_of_scan {x : UInt64} : ∀ {l : List UInt64} {k : Nat} (_hk : k ≤ l.length)
    (_hlt : ∀ k' < k, ∀ y, l[k']? = some y → y < x) (_hge : ∀ y, l[k]? = some y → ¬ y < x),
    insD l x = if l[k]? = some x then l else l.take k ++ x :: l.drop k
  | [], k, hk, _, _ => by
    obtain rfl : k = 0 := by simpa using hk
    simp [insD]
  | a :: l, 0, _, _, hge => by
    have ha : ¬ a < x := hge a rfl
    unfold insD
    by_cases hxa : x < a
    · have : a ≠ x := fun e ↦ by subst e; exact UInt64.lt_irrefl _ hxa
      simp [hxa, this]
    · have hx : x = a := by
        by_contra hne
        exact ha (lt_total_u64 hxa hne)
      subst hx
      simp [hxa]
  | a :: l, k + 1, hk, hlt, hge => by
    have ha : a < x := hlt 0 (by omega) a rfl
    have hxa : ¬ x < a := fun h ↦ UInt64.lt_asymm h ha
    have hne : x ≠ a := fun e ↦ by subst e; exact UInt64.lt_irrefl _ ha
    have ih := insD_of_scan (l := l) (k := k) (by simp at hk; omega)
      (fun k' h y hy ↦ hlt (k' + 1) (by omega) y (by simpa using hy))
      (fun y hy ↦ hge y (by simpa using hy))
    unfold insD
    simp only [hxa, ↓reduceIte, hne, ih, List.getElem?_cons_succ, List.take_succ_cons,
      List.drop_succ_cons]
    split <;> simp

theorem shifted_top (ps : List UInt64) : shifted ps ps.length = fun idx ↦ ps[idx]? := by
  funext idx
  unfold shifted
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The words after `x` is stored at `i`, all moved. -/
theorem shifted_final (ps : List UInt64) {i : Nat} (hi : i ≤ ps.length) (x : UInt64) :
    Function.update (shifted ps i) i (some x) = fun idx ↦ (ps.take i ++ x :: ps.drop i)[idx]? := by
  funext idx
  unfold shifted
  rcases Nat.lt_trichotomy idx i with h | rfl | h
  · rw [Function.update_of_ne (by omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt h]
    simp [show idx ≤ i by omega]
  · rw [Function.update_self, List.getElem?_append_right (by simp)]
    simp [Nat.min_eq_left hi]
  · rw [Function.update_of_ne (by omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_take, Nat.min_eq_left hi, show ¬ idx ≤ i by omega, ↓reduceIte]
    rw [show idx - i = (idx - i - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop,
      show i + (idx - i - 1) = idx - 1 by omega]

/-- Two words moved up: from `j` down to `j - 2`. -/
theorem shifted_step (ps : List UInt64) {j : Nat} (hj : 2 ≤ j) :
    Function.update (Function.update (shifted ps j) j (ps[j - 1]?)) (j - 1) (ps[j - 2]?) =
      shifted ps (j - 2) := by
  funext idx
  unfold shifted
  by_cases h1 : idx = j - 1
  · subst h1
    simp only [Function.update_self, show ¬ j - 1 ≤ j - 2 by omega, ↓reduceIte,
      show j - 1 - 1 = j - 2 by omega]
  rw [Function.update_of_ne h1]
  by_cases h2 : idx = j
  · subst h2
    simp only [Function.update_self, show ¬ idx ≤ idx - 2 by omega, ↓reduceIte]
  rw [Function.update_of_ne h2]
  by_cases h3 : idx ≤ j - 2
  · simp only [h3, show idx ≤ j by omega, ↓reduceIte]
  · simp only [h3, show ¬ idx ≤ j by omega, ↓reduceIte]

/-- One word moved up: from `j` to `j - 1`. -/
theorem shifted_one (ps : List UInt64) {j : Nat} (hj : 1 ≤ j) :
    Function.update (shifted ps j) j (ps[j - 1]?) = shifted ps (j - 1) := by
  funext idx
  unfold shifted
  by_cases h2 : idx = j
  · subst h2
    simp only [Function.update_self, show ¬ idx ≤ idx - 1 by omega, ↓reduceIte]
  rw [Function.update_of_ne h2]
  by_cases h3 : idx ≤ j - 1
  · simp only [h3, show idx ≤ j by omega, ↓reduceIte]
  · simp only [h3, show ¬ idx ≤ j by omega, ↓reduceIte]

end

end NativeVm.Transcript

namespace NativeRustcVm.Transcript

open NativeVm

@[expose] public section

/-- The words at `p`, as a partial map from their indices. -/
def ArrAt (d : Mem 64) (p : BitVec 64) (g : Nat → Option UInt64) : Prop :=
  ∀ idx w, g idx = some w → WordAt d (off p (8 * idx)) w

end

public section

variable {d d' : Mem 64} {p : BitVec 64}

theorem ArrAt.of_wordsAt {l : List UInt64} (h : WordsAt d p l) : ArrAt d p fun idx ↦ l[idx]? :=
  fun idx w hw ↦ by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hw
    exact wordsAt_iff.mp h idx hi

theorem ArrAt.wordsAt {l : List UInt64} (h : ArrAt d p fun idx ↦ l[idx]?) : WordsAt d p l :=
  wordsAt_iff.mpr fun idx hi ↦ h idx _ (List.getElem?_eq_getElem hi)

theorem ArrAt.update {g : Nat → Option UInt64} (h : ArrAt d' p g) {j : Nat} {w : UInt64}
    (hw : WordAt d' (off p (8 * j)) w) : ArrAt d' p (Function.update g j (some w)) :=
  fun idx v hv ↦ by
    by_cases e : idx = j
    · subst e
      rw [Function.update_self] at hv
      cases hv
      exact hw
    · rw [Function.update_of_ne e] at hv
      exact h idx v hv

/-- **The words kept** where the memory changed only at other offsets `W` of the `N` bytes from
`p`, and outside them. -/
theorem ArrAt.keep {N : Nat} {W : Nat → Prop} {R : BitVec 64 → Prop} {g : Nat → Option UInt64}
    (h : ArrAt d p g) (hN : NoWrap p N) (hR : ∀ q, R q → ¬ InRange p N q)
    (hs : SameOutside d d' (fun q ↦ Touch p N W q ∨ R q))
    (hg : ∀ idx w, g idx = some w → 8 * idx + 8 ≤ N ∧ ∀ i < 8, ¬ W (8 * idx + i)) :
    ArrAt d' p g := fun idx w hw ↦
  wordAt_keep hN hR hs (hg idx w hw).1 (hg idx w hw).2 (h idx w hw)

end

end NativeRustcVm.Transcript
