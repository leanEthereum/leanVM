module

public import Init

/-!
# `coverage::sorted_firsts`, as the Rust computes it

`sorted_firsts(claims)` (`crates/aggregation/src/coverage.rs`): `sort::order_by_key(n, |i| &claims[i])`, a bottom-up
merge sort of the indices whose left run takes ties, then `dedup_by_key`, which keeps the first index of each run of
equal claims. A claim is `[[u8; 32]; 2]`, ordered as its 64 bytes lexicographically (`lexLe`). `orderByKey` follows
the Rust's loops: widths `1, 2, 4, ...` while below `n`, each pass merging the blocks `[lo, lo + 2 width)` into a
fresh order (`pass`, `merge`).
-/

namespace X86.Pilot.CovModel

@[expose] public section

/-- `a <= b`, lexicographically (`Ord` of byte arrays of one length). -/
def lexLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if x = y then lexLe xs ys else false

/-- `s` slots of the merge of `[i, mid)` and `[j, hi)`: the left run takes ties. -/
def merge (le : Nat → Nat → Bool) (ord : List Nat) (mid hi : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | s + 1, i, j =>
    if j = hi ∨ (i < mid ∧ le (ord.getD i 0) (ord.getD j 0) = true) then ord.getD i 0 :: merge le ord mid hi s (i + 1) j
    else ord.getD j 0 :: merge le ord mid hi s i (j + 1)

/-- The blocks from `lo` on, at most `b` of them. -/
def passAux (le : Nat → Nat → Bool) (ord : List Nat) (n w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | b + 1, lo =>
    if lo < n then merge le ord (min (lo + w) n) (min (lo + 2 * w) n) (min (lo + 2 * w) n - lo) lo (min (lo + w) n) ++
      passAux le ord n w b (lo + 2 * w)
    else []

/-- One pass at width `w`: every block `[lo, lo + 2 w)` merged. -/
def pass (le : Nat → Nat → Bool) (ord : List Nat) (n w : Nat) : List Nat := passAux le ord n w n 0

/-- The passes from width `w`, at most `f` of them. -/
def sortAux (le : Nat → Nat → Bool) (n : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, ord => ord
  | f + 1, w, ord => if w < n then sortAux le n f (2 * w) (pass le ord n w) else ord

/-- `sort::order_by_key(n, key)`: the indices `0..n` stably sorted by `le`. -/
def orderByKey (le : Nat → Nat → Bool) (n : Nat) : List Nat := sortAux le n n 1 (List.range n)

/-- `dedup_by_key` after the last index kept. -/
def dedupFrom (eq : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | _, [] => []
  | last, b :: t => if eq last b then dedupFrom eq last t else b :: dedupFrom eq b t

/-- `Vec::dedup_by_key`: the first of each run of equal keys, each compared with the last one kept. -/
def dedup (eq : Nat → Nat → Bool) : List Nat → List Nat
  | [] => []
  | a :: t => a :: dedupFrom eq a t

/-- `sorted_firsts(claims)`, claim `i`'s 64 bytes `key i`. -/
def sortedFirsts (key : Nat → List UInt8) (n : Nat) : List Nat :=
  dedup (fun a b => key a == key b) (orderByKey (fun a b => lexLe (key a) (key b)) n)

theorem merge_length (le : Nat → Nat → Bool) (ord : List Nat) (mid hi : Nat) :
    ∀ s i j, (merge le ord mid hi s i j).length = s
  | 0, _, _ => rfl
  | s + 1, i, j => by
    unfold merge
    split <;> simp [merge_length le ord mid hi s]

/-- Seven claims, two repeats: the order of first occurrences. -/
example : sortedFirsts (fun i => [([3, 1, 4, 1, 5, 9, 1] : List UInt8)[i]!]) 7 = [1, 0, 2, 4, 5] := by decide

end

end X86.Pilot.CovModel
