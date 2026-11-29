module

public import X86.Pilot.CovModel

/-!
# `coverage::sorted_firsts`: the model's facts the binary's invariants use

- The sort: every pass and so `orderByKey` permute their input (`merge_perm`, `pass_perm`, `orderByKey_perm`), so the
  order has length `n`, entries below `n` and no repeat; a pass's output as the binary builds it, a block and a slot at
  a time (`pass` is `passAux` from block 0; `passAux_step`, `passAux_done`, `merge_succ`); the passes as the binary
  runs them (`sortAux_step`, `sortAux_stop`, `fuel_pos`, `state_perm`); the binary's block count (`blocks_iff`).
- The comparison: `lexLe` of two lists of one length decided by their first differing byte (`lexLe_at`), or `true` when
  they agree (`lexLe_refl`).
- The dedup, as the binary runs it: its state is a kept prefix and the last kept index (`dedup_start`, `dedupFrom_step`,
  `dedupFrom_nil`).
-/

namespace X86.Pilot.CovModel

@[expose] public section

theorem iteT {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem iteF {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

/-! ## Segments -/

/-- `ord`'s entries from `i` to `j`. -/
def seg (ord : List Nat) (i j : Nat) : List Nat := (ord.drop i).take (j - i)

theorem seg_self (ord : List Nat) (i : Nat) : seg ord i i = [] := by
  simp [seg]

theorem seg_cons {ord : List Nat} {i j : Nat} (hij : i < j) (hj : j ≤ ord.length) :
    seg ord i j = ord.getD i 0 :: seg ord (i + 1) j := by
  have hi : i < ord.length := by omega
  unfold seg
  rw [List.drop_eq_getElem_cons hi, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem seg_append_drop (ord : List Nat) {i j : Nat} (hij : i ≤ j) : seg ord i j ++ ord.drop j = ord.drop i := by
  unfold seg
  conv => rhs; rw [← List.take_append_drop (j - i) (ord.drop i)]
  rw [List.drop_drop, show i + (j - i) = j by omega]

theorem seg_append (ord : List Nat) {i j l : Nat} (hij : i ≤ j) (hjl : j ≤ l) :
    seg ord i j ++ seg ord j l = seg ord i l := by
  unfold seg
  rw [show l - i = (j - i) + (l - j) by omega, List.take_add, List.drop_drop, show i + (j - i) = j by omega]

/-! ## The sort permutes -/

theorem merge_perm (le : Nat → Nat → Bool) (ord : List Nat) (mid hi : Nat) (hhi : hi ≤ ord.length) :
    ∀ s i j, i ≤ mid → mid ≤ j → j ≤ hi → s = (mid - i) + (hi - j) →
      (merge le ord mid hi s i j).Perm (seg ord i mid ++ seg ord j hi)
  | 0, i, j, h1, h2, h3, hs => by
    rw [show i = mid by omega, show j = hi by omega, seg_self, seg_self]
    exact List.Perm.refl _
  | s + 1, i, j, h1, h2, h3, hs => by
    unfold merge
    split
    · rename_i hc
      have hlt : i < mid := by rcases hc with hc | hc <;> omega
      rw [seg_cons hlt (by omega)]
      exact (merge_perm le ord mid hi hhi s (i + 1) j hlt h2 h3 (by omega)).cons _
    · rename_i hc
      have hj : j < hi := by
        rcases Nat.lt_or_ge j hi with h | h
        · exact h
        · exact absurd (.inl (by omega)) hc
      rw [seg_cons hj hhi]
      exact ((merge_perm le ord mid hi hhi s i (j + 1) h1 (by omega) hj (by omega)).cons _).trans
        List.perm_middle.symm

/-- One slot of a merge: its head, then the rest. -/
theorem merge_succ (le : Nat → Nat → Bool) (ord : List Nat) (mid hi s i j : Nat) :
    merge le ord mid hi (s + 1) i j = if j = hi ∨ (i < mid ∧ le (ord.getD i 0) (ord.getD j 0) = true) then
      ord.getD i 0 :: merge le ord mid hi s (i + 1) j else ord.getD j 0 :: merge le ord mid hi s i (j + 1) := rfl

section
variable (le : Nat → Nat → Bool) (ord : List Nat) (n w : Nat)

/-- The block at `lo`, merged. -/
abbrev block (lo : Nat) : List Nat :=
  merge le ord (min (lo + w) n) (min (lo + 2 * w) n) (min (lo + 2 * w) n - lo) lo (min (lo + w) n)

theorem passAux_perm (hw : 0 < w) (hn : ord.length = n) :
    ∀ b lo, n - lo ≤ b → (passAux le ord n w b lo).Perm (ord.drop lo)
  | 0, lo, hb => by
    rw [passAux.eq_1, List.drop_eq_nil_of_le (by omega)]
  | b + 1, lo, hb => by
    unfold passAux
    split
    · rename_i hlo
      have h1 := merge_perm le ord (min (lo + w) n) (min (lo + 2 * w) n) (by omega) (min (lo + 2 * w) n - lo) lo
        (min (lo + w) n)
        (by omega) (Nat.le_refl _) (by omega) (by omega)
      have h2 := passAux_perm hw hn b (lo + 2 * w) (by omega)
      have h3 : ord.drop (lo + 2 * w) = ord.drop (min (lo + 2 * w) n) := by
        rcases Nat.le_total (lo + 2 * w) n with h | h
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [h3] at h2
      refine (h1.append h2).trans ?_
      rw [List.append_assoc, seg_append_drop _ (by omega), seg_append_drop _ (by omega)]
    · rename_i hlo
      rw [List.drop_eq_nil_of_le (by omega)]

theorem passAux_length (hw : 0 < w) (hn : ord.length = n) {b lo : Nat} (hb : n - lo ≤ b) :
    (passAux le ord n w b lo).length = n - lo := by
  rw [(passAux_perm le ord n w hw hn b lo hb).length_eq, List.length_drop, hn]

/-- Enough fuel gives one result. -/
theorem passAux_fuel (hw : 0 < w) : ∀ b b' lo, n - lo ≤ b → n - lo ≤ b' →
    passAux le ord n w b lo = passAux le ord n w b' lo
  | 0, 0, _, _, _ => rfl
  | 0, b' + 1, lo, hb, _ => by
    rw [passAux.eq_2, iteF (by omega)]
    rfl
  | b + 1, 0, lo, _, hb' => by
    rw [passAux.eq_2, iteF (by omega)]
    rfl
  | b + 1, b' + 1, lo, hb, hb' => by
    rw [passAux.eq_2, passAux.eq_2]
    split
    · rw [passAux_fuel hw b b' (lo + 2 * w) (by omega) (by omega)]
    · rfl

/-- The pass from block `lo` on: its block, then the rest. -/
theorem passAux_step (hw : 0 < w) {lo : Nat} (hlo : lo < n) :
    passAux le ord n w n lo = block le ord n w lo ++ passAux le ord n w n (lo + 2 * w) := by
  conv => lhs; rw [passAux_fuel le ord n w hw n (n - lo) lo (by omega) (by omega)]
  rw [show n - lo = (n - lo - 1) + 1 by omega, passAux.eq_2, iteT hlo,
    passAux_fuel le ord n w hw (n - lo - 1) n (lo + 2 * w) (by omega) (by omega)]

theorem passAux_done {lo : Nat} (hlo : n ≤ lo) : passAux le ord n w n lo = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [passAux.eq_2, iteF (by omega)]

theorem pass_perm (hw : 0 < w) (hn : ord.length = n) : (pass le ord n w).Perm ord :=
  (passAux_perm le ord n w hw hn n 0 (by omega)).trans (by rw [List.drop_zero])

theorem pass_length (hw : 0 < w) (hn : ord.length = n) : (pass le ord n w).length = n := by
  rw [(pass_perm le ord n w hw hn).length_eq, hn]

end

theorem sortAux_perm (le : Nat → Nat → Bool) (n : Nat) :
    ∀ f w ord, 0 < w → ord.length = n → (sortAux le n f w ord).Perm ord
  | 0, _, _, _, _ => List.Perm.refl _
  | f + 1, w, ord, hw, hn => by
    unfold sortAux
    split
    · exact (sortAux_perm le n f (2 * w) _ (by omega) (pass_length le ord n w hw hn)).trans
        (pass_perm le ord n w hw hn)
    · exact List.Perm.refl _

theorem orderByKey_perm (le : Nat → Nat → Bool) (n : Nat) : (orderByKey le n).Perm (List.range n) :=
  sortAux_perm le n n 1 _ (by omega) List.length_range

theorem orderByKey_length (le : Nat → Nat → Bool) (n : Nat) : (orderByKey le n).length = n := by
  rw [(orderByKey_perm le n).length_eq, List.length_range]

theorem orderByKey_lt (le : Nat → Nat → Bool) (n : Nat) {x : Nat} (h : x ∈ orderByKey le n) : x < n :=
  List.mem_range.mp ((orderByKey_perm le n).mem_iff.mp h)

theorem orderByKey_nodup (le : Nat → Nat → Bool) (n : Nat) : (orderByKey le n).Nodup :=
  (orderByKey_perm le n).nodup_iff.mpr List.nodup_range

/-- A pass while the width is below `n`, the fuel not spent. -/
theorem sortAux_step (le : Nat → Nat → Bool) (n f w : Nat) (ord : List Nat) (hw : w < n) :
    sortAux le n (f + 1) w ord = sortAux le n f (2 * w) (pass le ord n w) := by
  rw [sortAux.eq_2, iteT hw]

theorem sortAux_stop (le : Nat → Nat → Bool) (n f w : Nat) (ord : List Nat) (hw : n ≤ w) :
    sortAux le n f w ord = ord := by
  cases f with
  | zero => rfl
  | succ f => rw [sortAux.eq_2, iteF (show ¬w < n by omega)]

/-- The binary's state after `k` passes: width `2 ^ k`, fuel `n - k` left; while `2 ^ k < n` some fuel is left. -/
theorem fuel_pos {n k : Nat} (h : 2 ^ k < n) : 0 < n - k := by
  have : k < 2 ^ k := Nat.lt_two_pow_self
  omega

/-- The state's permutation: every state the binary reaches permutes `range n`. -/
theorem state_perm (le : Nat → Nat → Bool) {n w : Nat} {ord : List Nat} (hw : 0 < w)
    (hp : ord.Perm (List.range n)) :
    (pass le ord n w).Perm (List.range n) :=
  (pass_perm le ord n w hw (by rw [hp.length_eq, List.length_range])).trans hp

/-- The binary's block count `(n - 1 + 2 w) / (2 w)`: block `t` starts below `n` exactly before it. -/
theorem blocks_iff {n c t : Nat} (hn : 0 < n) (hc : 0 < c) : c * t < n ↔ t < (n - 1 + c) / c := by
  constructor
  · intro h
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.succ_mul, Nat.mul_comm t c]; omega))
  · intro h
    have := (Nat.le_div_iff_mul_le hc).mp (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul, Nat.mul_comm t c] at this
    omega

/-! ## The comparison -/

theorem lexLe_refl : ∀ l : List UInt8, lexLe l l = true
  | [] => rfl
  | x :: xs => by
    simp [lexLe, lexLe_refl xs]

theorem lexLe_append (x y : UInt8) (xs ys : List UInt8) :
    ∀ p : List UInt8, lexLe (p ++ x :: xs) (p ++ y :: ys) = lexLe (x :: xs) (y :: ys)
  | [] => rfl
  | a :: p => by
    simp [lexLe, lexLe_append x y xs ys p]

/-- Two lists of one length that agree before `t` and differ at `t`: `lexLe` is the order of their bytes at `t`. -/
theorem lexLe_at {xs ys : List UInt8} (hl : xs.length = ys.length) {t : Nat} (ht : t < xs.length)
    (hpre : ∀ k (hk : k < t), xs[k]'(by omega) = ys[k]'(by omega)) (hne : xs[t] ≠ ys[t]'(by omega)) :
    lexLe xs ys = decide (xs[t] < ys[t]'(by omega)) := by
  have hy : t < ys.length := by omega
  have htake : xs.take t = ys.take t := List.ext_getElem (by simp; omega) fun k h1 h2 => by
    simp only [List.getElem_take]
    exact hpre k (by simp at h1; omega)
  have hx : xs.take t ++ xs[t] :: xs.drop (t + 1) = xs := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  have hy' : ys.take t ++ ys[t] :: ys.drop (t + 1) = ys := by
    rw [← List.drop_eq_getElem_cons hy, List.take_append_drop]
  have e : lexLe xs ys = lexLe (xs.take t ++ xs[t] :: xs.drop (t + 1)) (ys.take t ++ ys[t] :: ys.drop (t + 1)) := by
    rw [hx, hy']
  rw [e, htake, lexLe_append]
  simp only [lexLe]
  by_cases h : xs[t] < ys[t]
  · simp [h]
  · simp [h, hne]

/-! ## The dedup -/

theorem dedup_start (eq : Nat → Nat → Bool) {ord : List Nat} (h : 0 < ord.length) :
    dedup eq ord = ord.take 1 ++ dedupFrom eq (ord.getD 0 0) (ord.drop 1) := by
  cases ord with
  | nil => simp at h
  | cons a t => rfl

/-- One read of the dedup: the entry at `r` dropped or kept. -/
theorem dedupFrom_step (eq : Nat → Nat → Bool) {ord : List Nat} (last : Nat) {r : Nat} (hr : r < ord.length) :
    dedupFrom eq last (ord.drop r) = if eq last (ord.getD r 0) then dedupFrom eq last (ord.drop (r + 1)) else
      ord.getD r 0 :: dedupFrom eq (ord.getD r 0) (ord.drop (r + 1)) := by
  rw [List.drop_eq_getElem_cons hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  rfl

theorem dedupFrom_nil (eq : Nat → Nat → Bool) {ord : List Nat} (last : Nat) {r : Nat} (hr : ord.length ≤ r) :
    dedupFrom eq last (ord.drop r) = [] := by
  rw [List.drop_eq_nil_of_le hr]
  rfl

theorem dedup_short (eq : Nat → Nat → Bool) {ord : List Nat} (h : ord.length < 2) : dedup eq ord = ord := by
  match ord, h with
  | [], _ => rfl
  | [_], _ => rfl

end

end X86.Pilot.CovModel
