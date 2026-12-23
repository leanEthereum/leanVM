module

public import ProverAsm.Model.Gkr.Products.Rows

/-!
# `fold_scalar`'s window: the rows' iterator, in the model

`folded(base, n)` is `runs(base..base + n, identity)` flattened: a front run `cur..cend` with its
flag (the code's RBX, `2` none), the position `pos` past the runs found (`at`), the runs' slice
peeked or not (R15, `2` the runs done). `ItOk`: at the next row `p`, the front's rows are its flag's
(`Covered`), the runs before `ν` end at or before `pos` and run `ν` past it (`Ahead`). A run found
from `pos` (`next_none`, `next_in`, `next_gap`) is not empty and keeps it.

The window's rows: the first `k` of `foldedRows` (`rowsL_take`), four scalars a row.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open LeanVM.Parameters ProverAsm.Model.Gkr

@[expose] public section

/-- The runs ahead of `pos`: those below `ν` end at or before it, run `ν` past it. -/
def Ahead (id : List (Nat × Nat)) (pos ν : Nat) : Prop :=
  ν ≤ id.length ∧ (∀ j (hj : j < id.length), j < ν → id[j].2 ≤ pos) ∧ ∀ h : ν < id.length, pos < id[ν].2

/-- **The iterator at the next row `p`** of the rows `.. E`: the front's flag `fl`, its rows
`cur .. cend`, the position `pos`, the peek's state `pk`, the next run `ν`. -/
structure ItOk (id : List (Nat × Nat)) (E p fl cur cend pos pk ν : Nat) : Prop where
  pE : p ≤ E
  none : fl = 2 → pos = p
  front : fl ≠ 2 → fl ≤ 1 ∧ cur = p ∧ p ≤ cend ∧ cend = pos ∧ cend ≤ E ∧
    ∀ row, p ≤ row → row < cend → (Covered id row ↔ fl = 1)
  done : pk = 2 → E ≤ pos
  runs : pk ≠ 2 → pos < E → Ahead id pos ν


/-! ## The window's rows -/

/-- Row `row`'s four scalars, folded or the identity. -/
def rowOut (values : Array E) (r : E) (id : List (Nat × Nat)) (row : Nat) : List E :=
  (LayerState.foldRow values r row (decide (Covered id row))).toList

theorem rowOut_length (values : Array E) (r : E) (id : List (Nat × Nat)) (row : Nat) :
    (rowOut values r id row).length = 4 := by
  unfold rowOut LayerState.foldRow; split <;> simp

/-- The rows `b .. b + k`, their scalars. -/
def rowsL (values : Array E) (r : E) (id : List (Nat × Nat)) (b k : Nat) : List E :=
  (List.range' b k).flatMap (rowOut values r id)

end

public section

/-- The runs that end at or before `s` come first. -/
theorem ahead_init (s : Nat) : ∀ id : List (Nat × Nat),
    Ahead id s (id.takeWhile fun r => decide (r.2 ≤ s)).length
  | [] => ⟨by simp, fun j hj => by simp at hj, fun h => by simp at h⟩
  | x :: id => by
    have ih := ahead_init s id
    by_cases hx : x.2 ≤ s
    · rw [List.takeWhile_cons_of_pos (by simpa using hx), List.length_cons]
      refine ⟨by simpa using ih.1, fun j hj hj' => ?_, fun h => ?_⟩
      · cases j with
        | zero => simpa using hx
        | succ j => exact ih.2.1 j (by simpa using hj) (by omega)
      · exact ih.2.2 (by simpa using h)
    · rw [List.takeWhile_cons_of_neg (by simpa using hx)]
      exact ⟨by simp, fun j hj hj' => absurd hj' (by simp), fun _ => by simp; omega⟩

theorem sorted_get {id : List (Nat × Nat)} (hs : Sorted id) {i j : Nat} (hi : i < id.length) (hj : j < id.length)
    (hij : i < j) : id[i].2 ≤ id[j].1 :=
  List.pairwise_iff_getElem.mp hs.1 i j hi hj hij

theorem sorted_lt {id : List (Nat × Nat)} (hs : Sorted id) {i : Nat} (hi : i < id.length) : id[i].1 < id[i].2 :=
  hs.2 _ (List.getElem_mem hi)

/-- A run past `pos` from `ν` on. -/
theorem ahead_get {id : List (Nat × Nat)} (hs : Sorted id) {pos ν : Nat} (h : Ahead id pos ν) {j : Nat}
    (hj : j < id.length) (hνj : ν ≤ j) : pos < id[j].2 := by
  rcases Nat.lt_or_ge ν j with h' | h'
  · have := sorted_get hs (i := ν) (by omega) hj h'
    have := h.2.2 (by omega)
    have := sorted_lt hs hj
    omega
  · have e : j = ν := by omega
    subst e; exact h.2.2 hj

/-- **No run left**: the rows from `pos` are not covered. -/
theorem next_none {id : List (Nat × Nat)} {pos : Nat} (h : Ahead id pos id.length) {row : Nat}
    (hr : pos ≤ row) : ¬Covered id row := by
  rintro ⟨q, hq, h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have := h.2.1 j hj hj
  omega

theorem ahead_none {id : List (Nat × Nat)} {pos pos' : Nat} (h : Ahead id pos id.length) (hp : pos ≤ pos') :
    Ahead id pos' id.length :=
  ⟨le_rfl, fun j hj hj' => by have := h.2.1 j hj hj'; omega, fun h => absurd h (Nat.lt_irrefl _)⟩

/-- **The next run holds `pos`**: its rows to its end are covered; past it, the runs after it. -/
theorem next_in {id : List (Nat × Nat)} {pos ν : Nat}
    (hν : ν < id.length) (hst : id[ν].1 ≤ pos) {row : Nat} (hr : pos ≤ row) (hr' : row < id[ν].2) :
    Covered id row :=
  ⟨id[ν], List.getElem_mem hν, by omega, hr'⟩

theorem ahead_in {id : List (Nat × Nat)} (hs : Sorted id) {pos ν : Nat} (h : Ahead id pos ν)
    (hν : ν < id.length) : Ahead id id[ν].2 (ν + 1) := by
  refine ⟨hν, fun j hj hj' => ?_, fun h' => ?_⟩
  · rcases Nat.lt_or_ge j ν with h1 | h1
    · have := h.2.1 j hj h1; have := h.2.2 hν; omega
    · have e : j = ν := by omega
      subst e; exact le_rfl
  · have := sorted_get hs (i := ν) hν h' (by omega)
    have := sorted_lt hs h'
    omega

/-- **The next run starts after `pos`**: the rows before it are not covered. -/
theorem next_gap {id : List (Nat × Nat)} (hs : Sorted id) {pos ν : Nat} (h : Ahead id pos ν)
    (hν : ν < id.length) {row : Nat} (hr : pos ≤ row) (hr' : row < id[ν].1) : ¬Covered id row := by
  rintro ⟨q, hq, h1, h2⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  rcases Nat.lt_or_ge j ν with h' | h'
  · have := h.2.1 j hj h'; omega
  · rcases Nat.lt_or_ge ν j with h'' | h''
    · have := sorted_get hs hν hj h''
      have := sorted_lt hs hν
      omega
    · have e : j = ν := by omega
      subst e; omega

theorem ahead_gap {id : List (Nat × Nat)} (hs : Sorted id) {pos pos' ν : Nat} (h : Ahead id pos ν)
    (hν : ν < id.length) (hp : pos ≤ pos') (hp' : pos' ≤ id[ν].1) : Ahead id pos' ν :=
  ⟨h.1, fun j hj hj' => by have := h.2.1 j hj hj'; omega, fun h' => by have := sorted_lt hs h'; have := h.2.2 h'; omega⟩

theorem rowsL_succ (values : Array E) (r : E) (id : List (Nat × Nat)) (b k : Nat) :
    rowsL values r id b (k + 1) = rowsL values r id b k ++ rowOut values r id (b + k) := by
  unfold rowsL
  rw [List.range'_concat, List.flatMap_append, List.flatMap_singleton, Nat.one_mul]

theorem rowsL_length (values : Array E) (r : E) (id : List (Nat × Nat)) (b k : Nat) :
    (rowsL values r id b k).length = 4 * k := by
  induction k with
  | zero => simp [rowsL]
  | succ k ih =>
    rw [rowsL_succ, List.length_append, ih, rowOut_length]; omega

/-- `j` rows from `b`, then `j'` more. -/
theorem rowsL_add (values : Array E) (r : E) (id : List (Nat × Nat)) (b j j' : Nat) :
    rowsL values r id b (j + j') = rowsL values r id b j ++ rowsL values r id (b + j) j' := by
  unfold rowsL
  rw [← List.flatMap_append, List.range'_append_1]

theorem foldedRows_eq {values : Array E} {r : E} {id : List (Nat × Nat)} (hs : Sorted id) (b n : Nat) :
    (LayerState.foldedRows values r id b n).toList = rowsL values r id b n := by
  rw [foldedRows_flags _ _ hs]; rfl

end

end ProverAsm.Bus.X64.FoldWindow
