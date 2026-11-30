module

/-!
# `child::group_order`: the model

`group_order(members)` (`crates/aggregation/src/child.rs`): each member `((a, b), starts)` gets the group
`groups + starts - 1` (`groups` counting the starts so far), pushed and moved down by swaps past every earlier entry
whose place is larger (an insertion sort, `srt`); then one run per maximal block of one group in that order
(`runs`), each `count(group)`.

Entries are `(a, b, group)` words. `gtE x e`: `x`'s place is larger than `e`'s, as `usize` pairs.
-/

namespace X86.Pilot.GrpOrd

@[expose] public section

/-- An entry of `order`: the place's two words and the group. -/
abbrev El := BitVec 64 × BitVec 64 × BitVec 64

/-- `x.0 > e.0` for places compared as `(usize, usize)`. -/
def gtE (x e : El) : Bool := (x.1 != e.1 && BitVec.ult e.1 x.1) || (x.1 == e.1 && BitVec.ult e.2.1 x.2.1)

/-- Where the inner loop stops, counting down from `j`: the first `j` whose predecessor is not larger. -/
def stopAt (f : Nat → El) (e : El) : Nat → Nat
  | 0 => 0
  | j + 1 => if gtE (f j) e then stopAt f e j else j + 1

/-- `e` inserted at `j`: entries from `j` on moved up one. -/
def insAt (f : Nat → El) (j : Nat) (e : El) (q : Nat) : El :=
  if q < j then f q else if q = j then e else f (q - 1)

/-- The order after the members `0..i`, from their entries `el`. -/
def srt (el : Nat → El) : Nat → Nat → El
  | 0 => fun _ => (0, 0, 0)
  | i + 1 => insAt (srt el i) (stopAt (srt el i) (el i) i) (el i)

/-- The runs' groups among the first `i` entries of `f`. -/
def runs (f : Nat → El) : Nat → List (BitVec 64)
  | 0 => []
  | i + 1 => if i ≠ 0 ∧ (f (i - 1)).2.2 = (f i).2.2 then runs f i else runs f i ++ [(f i).2.2]

theorem stopAt_le (f : Nat → El) (e : El) : ∀ j, stopAt f e j ≤ j
  | 0 => Nat.le_refl _
  | j + 1 => by
    unfold stopAt
    split
    · exact Nat.le_succ_of_le (stopAt_le f e j)
    · exact Nat.le_refl _

theorem stopAt_gt {f : Nat → El} {e : El} {j : Nat} (h : gtE (f j) e = true) :
    stopAt f e (j + 1) = stopAt f e j := by
  simp only [stopAt, h, ite_true]

theorem stopAt_ngt {f : Nat → El} {e : El} {j : Nat} (h : gtE (f j) e = false) : stopAt f e (j + 1) = j + 1 := by
  simp only [stopAt, h, Bool.false_eq_true, ite_false]

/-- The swap: `e` at `j + 1` becomes `e` at `j`, `f j` moved up. -/
theorem insAt_swap (f : Nat → El) (e : El) (j q : Nat) :
    insAt f j e q = if q = j then e else if q = j + 1 then f j else insAt f (j + 1) e q := by
  unfold insAt
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (congr 1; omega)

theorem insAt_lt {f : Nat → El} {j q : Nat} (e : El) (h : q < j) : insAt f j e q = f q := by
  simp [insAt, h]

theorem insAt_eq (f : Nat → El) (j : Nat) (e : El) : insAt f j e j = e := by
  simp [insAt]

theorem runs_eq (f : Nat → El) (i : Nat) : runs f (i + 1) =
    if i ≠ 0 ∧ (f (i - 1)).2.2 = (f i).2.2 then runs f i else runs f i ++ [(f i).2.2] := rfl

/-- Pushing the last entry: the runs one longer or the same. -/
theorem runs_succ (f : Nat → El) (i : Nat) :
    runs f (i + 1) = runs f i ∨ runs f (i + 1) = runs f i ++ [(f i).2.2] := by
  rw [runs_eq]
  split
  · exact .inl rfl
  · exact .inr rfl

theorem runs_len_mono (f : Nat → El) {i i' : Nat} (h : i ≤ i') : (runs f i).length ≤ (runs f i').length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rcases runs_succ f _ with e | e <;> rw [e]
    · exact ih
    · simp only [List.length_append, List.length_singleton]; omega

/-- A push at `i`: the list grows by `f i`'s group. -/
theorem runs_push {f : Nat → El} {i : Nat} (h : ¬(i ≠ 0 ∧ (f (i - 1)).2.2 = (f i).2.2)) :
    runs f (i + 1) = runs f i ++ [(f i).2.2] := by
  rw [runs_eq, ite_eq_right_iff.mpr (fun h' => absurd h' h)]

theorem runs_skip {f : Nat → El} {i : Nat} (h : i ≠ 0 ∧ (f (i - 1)).2.2 = (f i).2.2) : runs f (i + 1) = runs f i := by
  rw [runs_eq, ite_eq_left_iff.mpr (fun h' => absurd h h')]

/-- Elements kept by a push. -/
theorem getD_append_lt (l : List (BitVec 64)) (x : BitVec 64) {r : Nat} (h : r < l.length) :
    (l ++ [x]).getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq (l : List (BitVec 64)) (x : BitVec 64) : (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

end

end X86.Pilot.GrpOrd
