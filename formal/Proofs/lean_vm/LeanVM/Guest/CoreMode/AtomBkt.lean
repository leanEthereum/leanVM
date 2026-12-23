/-
  LeanVM.Guest.CoreMode.AtomBkt

  A function's atoms in buckets by a key (`keyT`, `bkt`), a bucket the atoms of its key in order (`bkt_eq`), so that a
  scan of it finds what the scan of all the atoms does (`findSome?_bkt`, `any_bkt`).
-/

module

public import LeanVM.Guest.Check

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-! ## Buckets -/

/-- **Entries by key**, within `d` levels: key `k`'s entries `(k, a)`, in order, at key `k` of the
trie. A level is built when a read reaches it. -/
noncomputable def bucketT {α : Type} (d : ℕ) : List (ℕ × α) → Exec.Trie (List α) :=
  Nat.rec (motive := fun _ ↦ List (ℕ × α) → Exec.Trie (List α)) (fun _ ↦ .nil)
    (fun _ b l ↦ List.casesOn (motive := fun _ ↦ Exec.Trie (List α)) l .nil fun _ _ ↦
      .node (some (l.filterMap fun p ↦ bif Nat.beq p.1 0 then some p.2 else none))
        (b (l.filterMap fun p ↦ bif Nat.beq (Nat.mod p.1 2) 1 then some (Nat.div p.1 2, p.2) else none))
        (b (l.filterMap fun p ↦
          bif !Nat.beq p.1 0 && Nat.beq (Nat.mod p.1 2) 0 then some (Nat.sub (Nat.div p.1 2) 1, p.2) else none))) d

theorem bucketT_get {α : Type} : ∀ (d : ℕ) (l : List (ℕ × α)) (n : ℕ), n + 1 < 2 ^ d →
    ((bucketT d l).get n).getD [] = l.filterMap fun p ↦ if p.1 = n then some p.2 else none
  | 0, _, n, h => by simp at h
  | d + 1, [], _, _ => rfl
  | d + 1, q :: l, n, h => by
    have hb : ∀ a b, Nat.beq a b = decide (a = b) := fun a b ↦ Bool.eq_iff_iff.2 (by simp)
    have e : bucketT (d + 1) (q :: l) =
        .node (some ((q :: l).filterMap fun p ↦ if p.1 = 0 then some p.2 else none))
          (bucketT d ((q :: l).filterMap fun p ↦ if p.1 % 2 = 1 then some (p.1 / 2, p.2) else none))
          (bucketT d ((q :: l).filterMap fun p ↦
            if p.1 ≠ 0 ∧ p.1 % 2 = 0 then some (p.1 / 2 - 1, p.2) else none)) := by
      show Exec.Trie.node _ (bucketT d _) (bucketT d _) = _
      simp only [hb, Bool.cond_decide, ← Bool.decide_and, ← decide_not]
      rfl
    rw [e, Exec.Trie.get_node]
    rw [Nat.pow_succ] at h
    split
    · subst n; rfl
    · split <;> rw [bucketT_get d _ _ (by omega), List.filterMap_filterMap] <;>
        refine congrArg (fun f ↦ List.filterMap f _) (funext fun p ↦ ?_) <;>
        by_cases hq : p.1 = n <;> simp only [hq, ↓reduceIte] <;> split <;> simp <;> omega

/-- The depth of an index's tries. -/
def ixDepth : ℕ := 32

/-- The atoms of `as` by `key`: the trie of `bucketT`. -/
noncomputable def keyT (key : Atom → Option ℕ) (as : List Atom) : Exec.Trie (List Atom) :=
  bucketT ixDepth (as.filterMap fun a ↦ match key a with
    | some k => some (k, a)
    | none => none)

/-- **The atoms of `as` of key `v.idx`**, read from `t`, the atoms' trie by `key`. -/
noncomputable def bkt (key : Atom → Option ℕ) (t : Exec.Trie (List Atom)) (as : List Atom) (v : V) : List Atom :=
  bif Nat.blt (v.idx + 1) (2 ^ ixDepth) then (Check.getF t v.idx).getD [] else as.filter fun a ↦ key a == some v.idx

theorem bkt_eq (key : Atom → Option ℕ) (as : List Atom) (v : V) :
    bkt key (keyT key as) as v = as.filter fun a ↦ key a == some v.idx := by
  unfold bkt
  cases h : Nat.blt (v.idx + 1) (2 ^ ixDepth)
  · rfl
  · rw [Bool.cond_true, Check.getF_eq, keyT, bucketT_get _ _ _ (Nat.blt_eq.mp h), List.filterMap_filterMap]
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.filterMap_cons, List.filter_cons, ih]
      cases key a with
      | none => rfl
      | some k => by_cases hk : k = v.idx <;> simp [hk]

/-! ## Scans of a bucket -/

theorem findSome?_filter_of {α β : Type} {p : α → Bool} {f : α → Option β}
    (h : ∀ a, (f a).isSome → p a = true) :
    ∀ l : List α, (l.filter p).findSome? f = l.findSome? f
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.findSome?_cons]
    cases hp : p a
    · cases hf : f a with
      | none => exact findSome?_filter_of h l
      | some _ => exact absurd (h a (by rw [hf]; rfl)) (by rw [hp]; native_decide)
    · simp only [↓reduceIte, List.findSome?_cons, findSome?_filter_of h l]

theorem any_filter_of {α : Type} {p f : α → Bool} (h : ∀ a, f a = true → p a = true) :
    ∀ l : List α, (l.filter p).any f = l.any f
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.any_cons]
    cases hp : p a
    · cases hf : f a
      · exact any_filter_of h l
      · exact absurd (h a hf) (by rw [hp]; native_decide)
    · simp only [↓reduceIte, List.any_cons, any_filter_of h l]

/-- A scan that finds only atoms of key `v.idx` finds in `v`'s bucket what it finds in `as`. -/
theorem findSome?_bkt {β : Type} {key : Atom → Option ℕ} {f : Atom → Option β} (as : List Atom) {v : V}
    (h : ∀ a, (f a).isSome → key a = some v.idx) : (bkt key (keyT key as) as v).findSome? f = as.findSome? f := by
  rw [bkt_eq, findSome?_filter_of (fun a ha ↦ by simp [h a ha])]

/-- `findSome?_bkt` for `List.any`. -/
theorem any_bkt {key : Atom → Option ℕ} {f : Atom → Bool} (as : List Atom) {v : V}
    (h : ∀ a, f a = true → key a = some v.idx) : (bkt key (keyT key as) as v).any f = as.any f := by
  rw [bkt_eq, any_filter_of (fun a ha ↦ by simp [h a ha])]

/-- A `DEREF`'s pointer. -/
def ixLd : Atom → Option ℕ
  | .load _ p _ => some p.idx
  | .touch _ p => some p.idx
  | _ => none

end

end LeanVM.Guest.CoreMode
