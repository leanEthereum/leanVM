module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.InsertMath

/-!
# `stable_partition`, on lists

`stable_partition(v, scratch, pivot_pos, pivot_goes_left, is_less)` sends each element of `v` to the
left part or to the right one, keeping their order: the left part is `filter q`, the right part
`filter (! q)`, where `q x` is `is_less(x, p)` for the first partition (`ltP`) and `!is_less(p, x)`
for the equal partition (`leP`), `p` the pivot. The element at `pivot_pos` is `p` itself, which
`q` sends where `pivot_goes_left` says (`ltP_self`, `leP_self`).

- `keySort_split`: when every element of the left part is at most every element of the right one,
  the sort of `v` is the left part's sort and then the right part's (`keySort_ltP`).
- `leP_left`: when an ancestor pivot `a` is at most every element and not below `p`, the equal
  partition's left part is `[p]` (`stable_partition`'s equal elements, each `p`, `v` having no
  repeated word).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

/-- The first partition's side: `is_less(x, p)`. -/
def ltP (sizes : List Nat) (p x : Nat) : Bool := decide (KeyLt sizes x p)

/-- The equal partition's side: `!is_less(p, x)`. -/
def leP (sizes : List Nat) (p x : Nat) : Bool := !decide (KeyLt sizes p x)

variable {sizes : List Nat}

theorem ltP_self (p : Nat) : ltP sizes p p = false := by
  simp [ltP, KeyLt]

theorem leP_self (p : Nat) : leP sizes p p = true := by
  simp [leP, KeyLt]

/-- A partition is a permutation. -/
theorem filter_perm (q : Nat → Bool) (xs : List Nat) :
    (xs.filter q ++ xs.filter fun x => !q x).Perm xs :=
  List.filter_append_perm q xs

/-- Sorting a permutation. -/
theorem keySort_perm_eq {xs ys : List Nat} (h : xs.Perm ys) : keySort sizes xs = keySort sizes ys :=
  eq_keySort sizes ((keySort_perm sizes xs).trans h) (keySort_sorted sizes xs)

/-- **The sort of two parts**, each element of the first at most each of the second. -/
theorem keySort_split {l r : List Nat} (h : ∀ a ∈ l, ∀ b ∈ r, KeyLe sizes a b) :
    keySort sizes (l ++ r) = keySort sizes l ++ keySort sizes r := by
  refine (eq_keySort sizes ((keySort_perm sizes l).append (keySort_perm sizes r))
    (List.pairwise_append.mpr ⟨keySort_sorted sizes l, keySort_sorted sizes r, fun a ha b hb => ?_⟩)).symm
  exact h a ((keySort_perm sizes l).mem_iff.mp ha) b ((keySort_perm sizes r).mem_iff.mp hb)

/-- **The first partition**: the sort is the left part's, then the right part's. -/
theorem keySort_ltP (p : Nat) (xs : List Nat) :
    keySort sizes xs = keySort sizes (xs.filter (ltP sizes p)) ++
      keySort sizes (xs.filter fun x => !ltP sizes p x) := by
  rw [← keySort_split, keySort_perm_eq (filter_perm _ xs)]
  intro a ha b hb
  simp only [List.mem_filter, ltP, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
  unfold KeyLt at ha hb
  unfold KeyLe
  omega

/-- **The equal partition**: the sort is the left part's, then the right part's. -/
theorem keySort_leP (p : Nat) (xs : List Nat) :
    keySort sizes xs = keySort sizes (xs.filter (leP sizes p)) ++
      keySort sizes (xs.filter fun x => !leP sizes p x) := by
  rw [← keySort_split, keySort_perm_eq (filter_perm _ xs)]
  intro a ha b hb
  simp only [List.mem_filter, leP, Bool.not_not, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at ha hb
  unfold KeyLt at ha hb
  unfold KeyLe
  omega

/-- **The equal partition's left part** is the pivot alone, when an ancestor `a`, at most every
element, is not below the pivot. -/
theorem leP_left {a p : Nat} {xs : List Nat} (hp : p ∈ xs) (hnd : xs.Nodup)
    (ha : ∀ x ∈ xs, KeyLe sizes a x) (hap : ¬KeyLt sizes a p) : xs.filter (leP sizes p) = [p] := by
  have hall : ∀ x ∈ xs.filter (leP sizes p), x = p := fun x hx => by
    simp only [List.mem_filter, leP, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    have := ha x hx.1
    unfold KeyLt at hx hap
    unfold KeyLe at this
    omega
  have hmem : p ∈ xs.filter (leP sizes p) := List.mem_filter.mpr ⟨hp, leP_self p⟩
  have hnd' := hnd.filter (leP sizes p)
  generalize xs.filter (leP sizes p) = l at hall hmem hnd'
  match l, hall, hmem, hnd' with
  | [], _, hm, _ => cases hm
  | y :: t, hall, _, hn =>
    have hy := hall y (List.mem_cons_self ..)
    have ht : t = [] := List.eq_nil_iff_forall_not_mem.mpr fun z hz => (List.nodup_cons.mp hn).1 (by
      have := hall z (List.mem_cons_of_mem _ hz)
      rw [hy, ← this]
      exact hz)
    rw [hy, ht]

/-- **No element below the pivot**: the equal partition's left part is the pivot alone. -/
theorem leP_left_of_ltP_nil {p : Nat} {xs : List Nat} (hp : p ∈ xs) (hnd : xs.Nodup)
    (h0 : xs.filter (ltP sizes p) = []) : xs.filter (leP sizes p) = [p] :=
  leP_left (a := p) hp hnd (fun x hx => by
    have : ltP sizes p x = false := by
      by_contra hc
      have : x ∈ xs.filter (ltP sizes p) := List.mem_filter.mpr ⟨hx, by simpa using hc⟩
      rw [h0] at this
      cases this
    simp only [ltP, decide_eq_false_iff_not] at this
    exact keyLe_of_not_lt this) (by simp [KeyLt])

end ProverAsm.Bus.X64.LayoutOf.StackOffsets

end
