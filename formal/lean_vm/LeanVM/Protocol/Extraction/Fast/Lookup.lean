module

import Statement.LeanVm
public import LeanVM.Protocol.Extraction.Extractor
public import LeanVM.Protocol.Extraction.Fast.SortedMap

open EthLib.Cryptography.Hash.Keccak (Lanes4)

/-!
# The extractor's lookups, indexed

The statement's Merkle inversion reads the answered pairs through `preimage pairs d len`, a scan of
all pairs per node, and the pairs come from `answerPairs answers keys`, one call of `answers` per
key; in the random-permutation model `answers` is `lookupEvaluation P`, a scan of the paths `P`.
For `N` paths of up to `L` bytes that is `N²·L` for the pairs and `N` per node. Here:

* `firstAnswers P`: a sorted map (`SortedMap`) from each key to its first answer, so
  `answerPairs (lookupEvaluation P) keys = answerPairs ((firstAnswers P).get?) keys`
  (`answerPairs_firstAnswers`);
* `preimageIndex pairs`: a sorted map from `(digest, length)` to what the pairs with that digest and
  length answer (`Hits`: nothing, one byte string, or several), so
  `preimageIn (preimageIndex pairs) d len = preimage pairs d len` (`preimageIn_preimageIndex`);
* `subtreeLeavesWith pre`: the Merkle inversion reading the preimages through `pre`, equal to
  `subtreeLeaves` at `preimage pairs` (`subtreeLeavesWith_preimage`), and depending on `pre` only at
  the lengths `64` and `8·width` (`subtreeLeavesWith_congr`).
-/

namespace LeanVM.Extraction.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir LeanVM.Protocol.KeccakHash LeanVM.Extraction

public section

attribute [local instance] lexOrd

/-! ## First answers -/

/-- `m` with `v` at `k`, unless `m` has a value at `k`. -/
@[expose] def insertIfNew {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] (m : SortedMap α β) (k : α) (v : β) :
    SortedMap α β :=
  if m.contains k then m else m.insert k v

/-- The first answer of each key among the pairs `P`. -/
@[expose] def firstAnswers (P : List (Bytes × Lanes4)) : SortedMap Bytes Lanes4 :=
  P.foldl (fun m p ↦ insertIfNew m p.1 p.2) .empty

private theorem foldl_insertIfNew (P : List (Bytes × Lanes4)) (m : SortedMap Bytes Lanes4)
    (x : Bytes) :
    (P.foldl (fun m p ↦ insertIfNew m p.1 p.2) m).get? x = (m.get? x).or (lookupEvaluation P x) := by
  induction P generalizing m with
  | nil => simp [lookupEvaluation]
  | cons p P ih =>
    rw [List.foldl_cons, ih, insertIfNew]
    by_cases hm : m.contains p.1 = true
    · simp only [hm, ↓reduceIte]
      by_cases hx : p.1 = x
      · subst hx
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
        simp [hv]
      · simp [hx, lookupEvaluation]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, SortedMap.get?_insert]
      by_cases hx : p.1 = x
      · subst hx
        have hn : m.get? p.1 = none := by simpa [SortedMap.contains] using hm
        simp [hn, lookupEvaluation]
      · simp [hx, lookupEvaluation]

theorem firstAnswers_get? (P : List (Bytes × Lanes4)) (x : Bytes) :
    (firstAnswers P).get? x = lookupEvaluation P x := by
  rw [firstAnswers, foldl_insertIfNew, SortedMap.get?_empty, Option.none_or]

theorem answerPairs_firstAnswers (P : List (Bytes × Lanes4)) (keys : List Bytes) :
    answerPairs (firstAnswers P).get? keys = answerPairs (lookupEvaluation P) keys := by
  rw [funext (firstAnswers_get? P)]

/-! ## The preimage index -/

/-- What the pairs with one digest and one length answer: no byte string, one, or several. -/
inductive Hits where
  | none
  | one (x : Bytes)
  | many
  deriving DecidableEq

/-- The answer of two sets of pairs together. -/
@[expose] def Hits.merge : Hits → Hits → Hits
  | .none, h => h
  | h, .none => h
  | .one x, .one y => if x = y then .one x else .many
  | _, _ => .many

/-- The byte string answered, if exactly one is. -/
@[expose] def Hits.toOption : Hits → Option Bytes
  | .one x => some x
  | _ => Option.none

theorem Hits.merge_assoc (a b c : Hits) : (a.merge b).merge c = a.merge (b.merge c) := by
  cases a <;> cases b <;> cases c <;> simp only [Hits.merge] <;> split_ifs <;> simp_all

@[simp] theorem Hits.many_merge (h : Hits) : Hits.many.merge h = .many := by cases h <;> rfl

@[simp] theorem Hits.none_merge (h : Hits) : Hits.none.merge h = h := rfl

@[simp] theorem Hits.merge_none (h : Hits) : h.merge .none = h := by cases h <;> rfl

@[simp] theorem Hits.one_merge_one (x y : Bytes) :
    (Hits.one x).merge (.one y) = if x = y then .one x else .many := rfl

/-- The four words of a digest, as an index key. -/
@[expose] def keyOf (d : Lanes4) : List UInt64 := [d.w0, d.w1, d.w2, d.w3]

@[simp] theorem keyOf_inj {a b : Lanes4} : keyOf a = keyOf b ↔ a = b := by
  cases a; cases b; simp [keyOf]

/-- A pair's index key: its digest's words and its byte string's length. -/
@[expose] def hitKey (p : Bytes × Lanes4) : List UInt64 × ℕ := ((keyOf p.2), p.1.length)

/-- What the pairs answer at key `k`. -/
@[expose] def hitsOf : List (Bytes × Lanes4) → List UInt64 × ℕ → Hits
  | [], _ => .none
  | p :: l, k => (if hitKey p = k then Hits.one p.1 else Hits.none).merge (hitsOf l k)

/-- **The preimage index** of the pairs: at each key, what the pairs with that key answer. -/
@[expose] def preimageIndex (pairs : List (Bytes × Lanes4)) :
    SortedMap (List UInt64 × ℕ) Hits :=
  pairs.foldl (fun m p ↦ m.insert (hitKey p) ((m.getD (hitKey p) .none).merge (.one p.1))) .empty

/-- `preimage`, read off an index. -/
@[expose] def preimageIn (idx : SortedMap (List UInt64 × ℕ) Hits) (d : Lanes4) (len : ℕ) :
    Option Bytes :=
  (idx.getD ((keyOf d), len) .none).toOption

private theorem getD_foldl (l : List (Bytes × Lanes4)) (m : SortedMap (List UInt64 × ℕ) Hits)
    (k : List UInt64 × ℕ) :
    (l.foldl (fun m p ↦ m.insert (hitKey p) ((m.getD (hitKey p) .none).merge (.one p.1))) m).getD
      k .none = (m.getD k .none).merge (hitsOf l k) := by
  induction l generalizing m with
  | nil => simp [hitsOf]
  | cons p l ih =>
    rw [List.foldl_cons, ih, SortedMap.getD_insert, hitsOf]
    by_cases hk : hitKey p = k
    · subst hk
      simp only [↓reduceIte, Hits.merge_assoc]
    · simp only [hk, ↓reduceIte]
      rfl

private theorem one_merge_hitsOf (l : List (Bytes × Lanes4)) (d : Lanes4) (len : ℕ) (x : Bytes) :
    (Hits.one x).merge (hitsOf l ((keyOf d), len)) =
      if l.all (fun p' ↦ !(decide (p'.2 = d) && decide (p'.1.length = len)) ||
          decide (p'.1 = x)) then .one x else .many := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [hitsOf, ← Hits.merge_assoc, List.all_cons]
    by_cases hq : q.2 = d ∧ q.1.length = len
    · have hk : hitKey q = ((keyOf d), len) := by simp [hitKey, hq]
      simp only [hk, ↓reduceIte, Hits.one_merge_one, hq, decide_true, Bool.and_self,
        Bool.not_true, Bool.false_or]
      by_cases hx : x = q.1
      · simp only [hx, ↓reduceIte, decide_true, Bool.true_and]
        rw [← hx, ih]
      · simp [hx, Ne.symm hx]
    · have hk : hitKey q ≠ ((keyOf d), len) := fun h ↦ hq (by simpa [hitKey] using h)
      have hb : (!(decide (q.2 = d) && decide (q.1.length = len)) ||
          decide (q.1 = x)) = true := by
        by_cases h1 : q.2 = d <;> simp_all
      simp only [hk, ↓reduceIte, Hits.merge_none, ih, hb, Bool.true_and]

theorem preimage_eq_hitsOf (pairs : List (Bytes × Lanes4)) (d : Lanes4) (len : ℕ) :
    preimage pairs d len = (hitsOf pairs ((keyOf d), len)).toOption := by
  induction pairs with
  | nil => rfl
  | cons p l ih =>
    rw [hitsOf]
    by_cases hp : hitKey p = ((keyOf d), len)
    · simp only [hitKey, Prod.mk.injEq, keyOf_inj] at hp
      obtain ⟨hp1, hp2⟩ := hp
      simp only [preimage, List.find?_cons, hp1, hp2, decide_true, Bool.and_self, List.all_cons,
        Bool.not_true, Bool.false_or, Bool.true_and, hitKey, ↓reduceIte]
      rw [one_merge_hitsOf]
      split <;> rfl
    · have hh : (decide (p.2 = d) && decide (p.1.length = len)) = false := by
        by_cases h1 : p.2 = d <;> simp_all [hitKey]
      simp only [hp, ↓reduceIte, Hits.none_merge, ← ih]
      simp only [preimage, List.find?_cons, hh, List.all_cons, Bool.not_false, Bool.true_or,
        Bool.true_and]

/-- **The index answers as `preimage` does.** -/
theorem preimageIn_preimageIndex (pairs : List (Bytes × Lanes4)) :
    preimageIn (preimageIndex pairs) = preimage pairs := by
  funext d len
  rw [preimageIn, preimageIndex, getD_foldl, SortedMap.getD_empty, preimage_eq_hitsOf]
  rfl

/-! ## The extractor with a preimage lookup -/

/-- `leafOf`, with the preimages from `pre`. -/
@[expose] def leafOfWith (pre : Lanes4 → ℕ → Option Bytes) (w : ℕ) (d : Lanes4) : List K :=
  match pre d (8 * w) with
  | some x => bytesWords w x
  | none => List.replicate w 0

/-- `subtreeLeaves`, with the preimages from `pre`. -/
@[expose] def subtreeLeavesWith (pre : Lanes4 → ℕ → Option Bytes) (w : ℕ) :
    ℕ → Lanes4 → Array (List K)
  | 0, d => #[leafOfWith pre w d]
  | h + 1, d =>
    match pre d 64 with
    | some x =>
      subtreeLeavesWith pre w h (splitNode x).1 ++ subtreeLeavesWith pre w h (splitNode x).2
    | none => Array.replicate (2 ^ (h + 1)) (List.replicate w 0)

theorem subtreeLeavesWith_preimage (pairs : List (Bytes × Lanes4)) (w h : ℕ) (d : Lanes4) :
    subtreeLeavesWith (preimage pairs) w h d = subtreeLeaves pairs w h d := by
  induction h generalizing d with
  | zero => rfl
  | succ h ih =>
    simp only [subtreeLeavesWith, subtreeLeaves, ih]
    cases preimage pairs d 64 <;> rfl

theorem subtreeLeavesWith_congr {pre pre' : Lanes4 → ℕ → Option Bytes} {w : ℕ}
    (h64 : ∀ d, pre d 64 = pre' d 64) (hw : ∀ d, pre d (8 * w) = pre' d (8 * w)) (h : ℕ)
    (d : Lanes4) : subtreeLeavesWith pre w h d = subtreeLeavesWith pre' w h d := by
  induction h generalizing d with
  | zero => simp only [subtreeLeavesWith, leafOfWith, hw]
  | succ h ih => simp only [subtreeLeavesWith, h64, ih]

end

end LeanVM.Extraction.Fast
