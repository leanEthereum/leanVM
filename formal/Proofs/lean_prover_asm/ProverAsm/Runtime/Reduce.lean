module

public import ProverAsm.Runtime.Order

/-!
# Reductions do not depend on the claims

The schemas for the reductions (`map_reduce`, `fold_reduce`, `map_reduce_with_state`,
`map_reduce_chunks_mut`) and for `find_first`, on Rust-shaped models of their claims:

- A reduction (`drain_into_slots`) gives each worker a slot; a claim folds its tasks' values into its
  worker's slot (`reduceClaim`), and the dispatcher combines the slots in worker order. For an
  associative and commutative combine with a neutral element (`CommOp`), XOR in the prover, the
  result is the fold of every task's value, whatever the tiling, the workers and the order
  (`reduce_deterministic`). Rust's slots are `Option`s, seeded by the first value so that the
  neutral element stays off the per-task path; with a neutral element that is the same fold.
- `find_first` shares one word, updated by `fetch_min`; a claim scans its tasks in order and stops
  at a task at or past the word, or at its first hit (`findClaim`). The result is the first hit in
  `[0, n)` (`findFirst_deterministic`), whatever the tiling, the workers and the order.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- An associative and commutative operation with a neutral element. -/
structure CommOp {β : Type} (op : β → β → β) (e : β) : Prop where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  e_op : ∀ a, op e a = a

/-- XOR on words is one. -/
theorem commOp_xor (w : Nat) : CommOp (fun a b : BitVec w ↦ a ^^^ b) 0 :=
  ⟨fun a b c ↦ BitVec.xor_assoc a b c, fun a b ↦ BitVec.xor_comm a b, fun a ↦ by simp⟩

variable {β : Type} {op : β → β → β} {e : β}

/-- The fold of a list's values, in order, from `a`. -/
def fold (op : β → β → β) (a : β) (l : List β) : β := l.foldl op a

theorem fold_append (op : β → β → β) (a : β) (l l' : List β) :
    fold op a (l ++ l') = fold op (fold op a l) l' := List.foldl_append ..

theorem fold_op (h : CommOp op e) (a b : β) (l : List β) :
    fold op (op a b) l = op a (fold op b l) := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => simp only [fold, List.foldl_cons] at ih ⊢; rw [h.assoc, ih]

/-- A claim of a reduction: the claim's worker folds the values of its tasks into its slot. -/
def reduceClaim (op : β → β → β) (value : Nat → β) (c : Claim) (s : Nat → β) : Nat → β :=
  fun w ↦ if w = c.worker then
    fold op (s w) ((List.range' c.start (c.stop - c.start)).map value) else s w

/-- The dispatcher's combine: the slots of the `T` workers folded in worker order. -/
def combine (op : β → β → β) (e : β) (T : Nat) (s : Nat → β) : β :=
  fold op e ((List.range T).map s)

theorem reduceClaim_commute (op : β → β → β) (value : Nat → β) :
    Commute (reduceClaim op value) := by
  intro c c' hc s
  funext w
  simp only [reduceClaim]
  have hne : c'.worker ≠ c.worker := fun h ↦ hc.1 h.symm
  by_cases h' : w = c'.worker <;> by_cases h : w = c.worker
  · exact absurd (h.symm.trans h') hc.1
  all_goals simp [h, h', hc.1, hne]

theorem fold_eq (h : CommOp op e) (b : β) (l : List β) : fold op b l = op b (fold op e l) := by
  rw [← fold_op h, h.comm b e, h.e_op]

theorem fold_const (h : CommOp op e) : ∀ l : List Nat, fold op e (l.map fun _ ↦ e) = e
  | [] => rfl
  | _ :: l => by
    simp only [List.map_cons, fold, List.foldl_cons, h.e_op]
    exact fold_const h l

/-- Updating one slot of a list of distinct slots by a fold adds the fold to the combine. -/
theorem fold_map_update (h : CommOp op e) (s : Nat → β) (w : Nat) (vs : List β) :
    ∀ (l : List Nat) (a : β), l.Nodup → w ∈ l →
      fold op a (l.map fun w' ↦ if w' = w then fold op (s w') vs else s w') =
        fold op (fold op a (l.map s)) vs
  | [], _, _, hw => by simp at hw
  | x :: l, a, hn, hw => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons]
    by_cases hxw : x = w
    · subst hxw
      have hl : (l.map fun w' ↦ if w' = x then fold op (s w') vs else s w') = l.map s :=
        List.map_congr_left fun w' hw' ↦ by
          have : w' ≠ x := fun h ↦ hx (h ▸ hw')
          simp only [this, ↓reduceIte]
      simp only [↓reduceIte]
      rw [hl]
      show fold op (op a (fold op (s x) vs)) (l.map s) =
        fold op (fold op (op a (s x)) (l.map s)) vs
      rw [fold_eq h (op a (fold op (s x) vs)) (l.map s), fold_eq h (s x) vs,
        fold_eq h (fold op (op a (s x)) (l.map s)) vs, fold_eq h (op a (s x)) (l.map s)]
      simp only [h.assoc]
      rw [h.comm (fold op e vs)]
    · simp only [hxw, ↓reduceIte]
      exact fold_map_update h s w vs l (op a (s x)) hn
        ((List.mem_cons.mp hw).resolve_left (fun h ↦ hxw h.symm))

/-- A claim run by a worker below `T` adds the fold of its values to the combine. -/
theorem combine_reduceClaim (h : CommOp op e) (value : Nat → β) {T : Nat} {c : Claim}
    (hc : c.worker < T) (s : Nat → β) :
    combine op e T (reduceClaim op value c s) =
      fold op (combine op e T s) ((List.range' c.start (c.stop - c.start)).map value) :=
  fold_map_update h s c.worker _ (List.range T) e List.nodup_range (List.mem_range.mpr hc)

/-- The claims of a tiling from `c` to `n`, run in order, add the values of `[c, n)`. -/
theorem Tiles.combine_reduce (h : CommOp op e) (value : Nat → β) {T c n : Nat}
    {cs : List Claim} (ht : Tiles T c n cs) (s : Nat → β) :
    combine op e T (runClaims (reduceClaim op value) cs s) =
      fold op (combine op e T s) ((List.range' c (n - c)).map value) := by
  induction cs generalizing c s with
  | nil =>
    have : n - c = 0 := by have : n ≤ c := ht; omega
    simp [runClaims, this, fold]
  | cons k ks ih =>
    obtain ⟨hs, hlt, hle, hw, ht⟩ := ht
    rw [runClaims, ih ht, combine_reduceClaim h value hw, ← fold_append, ← List.map_append, hs]
    have := List.range'_append (s := c) (m := k.stop - c) (n := n - k.stop) (step := 1)
    rw [show c + 1 * (k.stop - c) = k.stop by omega,
      show k.stop - c + (n - k.stop) = n - c by omega] at this
    rw [this]

/-- **A reduction is deterministic**: from empty slots, every tiling of `[0, n)` among `T` workers
and every order that keeps each worker's claims in order combine to the fold of every task's
value. -/
theorem reduce_deterministic (h : CommOp op e) (value : Nat → β) {T n : Nat}
    {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) :
    combine op e T (runClaims (reduceClaim op value) π fun _ ↦ e) =
      fold op e ((List.range n).map value) := by
  rw [runClaims_reorder (reduceClaim_commute op value) ht.pairwise hr, ht.combine_reduce h,
    Nat.sub_zero, ← List.range_eq_range']
  rw [combine, fold_const h]

/-! ## `find_first` -/

/-- `usize::MAX`. -/
def usizeMax : Nat := 18446744073709551615

/-- A claim's scan of its tasks in `find_first`: it stops at a task at or past the shared word `b`,
or at its first hit, which it takes into `b` by `fetch_min`. -/
def findScan (pred : Nat → Bool) : List Nat → Nat → Nat
  | [], b => b
  | i :: is, b => if b ≤ i then b else if pred i then min b i else findScan pred is b

/-- A claim of `find_first`. -/
def findClaim (pred : Nat → Bool) (c : Claim) (b : Nat) : Nat :=
  findScan pred (List.range' c.start (c.stop - c.start)) b

/-- The word after a list's first hit is taken in. -/
def hitMin (pred : Nat → Bool) (l : List Nat) (b : Nat) : Nat :=
  match l.find? pred with
  | some h => min b h
  | none => b

theorem findScan_eq (pred : Nat → Bool) :
    ∀ (l : List Nat) (b : Nat), l.Pairwise (· < ·) → findScan pred l b = hitMin pred l b
  | [], _, _ => rfl
  | i :: is, b, hp => by
    obtain ⟨hlt, hp⟩ := List.pairwise_cons.mp hp
    cases hpi : pred i
    · have hcons : hitMin pred (i :: is) b = hitMin pred is b := by
        simp [hitMin, hpi]
      rw [hcons]
      simp only [findScan, hpi, Bool.false_eq_true, ite_false]
      by_cases hb : b ≤ i
      · simp only [hb, ↓reduceIte]
        rw [hitMin]
        split
        · rename_i x hx
          have := hlt x (List.mem_of_find?_eq_some hx)
          omega
        · rfl
      · simp only [hb, ↓reduceIte]
        exact findScan_eq pred is b hp
    · have hcons : hitMin pred (i :: is) b = min b i := by
        simp [hitMin, hpi]
      rw [hcons]
      by_cases hb : b ≤ i <;> simp [findScan, hpi, hb] <;> omega

theorem findClaim_eq (pred : Nat → Bool) (c : Claim) (b : Nat) :
    findClaim pred c b = hitMin pred (List.range' c.start (c.stop - c.start)) b :=
  findScan_eq pred _ b List.pairwise_lt_range'

theorem hitMin_append (pred : Nat → Bool) (l l' : List Nat) (b : Nat)
    (hll : ∀ x ∈ l, ∀ y ∈ l', x < y) :
    hitMin pred l' (hitMin pred l b) = hitMin pred (l ++ l') b := by
  cases hf : l.find? pred <;> cases hf' : l'.find? pred <;>
    simp [hitMin, List.find?_append, hf, hf']
  rename_i x y
  have := hll x (List.mem_of_find?_eq_some hf) y (List.mem_of_find?_eq_some hf')
  omega

theorem findClaim_commute (pred : Nat → Bool) : Commute (findClaim pred) := by
  intro c c' _ b
  rw [findClaim_eq, findClaim_eq, findClaim_eq, findClaim_eq]
  unfold hitMin
  cases (List.range' c.start (c.stop - c.start)).find? pred <;>
    cases (List.range' c'.start (c'.stop - c'.start)).find? pred <;> simp <;> omega

/-- The claims of a tiling from `c` to `n`, run in order, take in the first hit of `[c, n)`. -/
theorem Tiles.runClaims_find (pred : Nat → Bool) {T c n : Nat} {cs : List Claim}
    (ht : Tiles T c n cs) (b : Nat) :
    runClaims (findClaim pred) cs b = hitMin pred (List.range' c (n - c)) b := by
  induction cs generalizing c b with
  | nil =>
    have : n - c = 0 := by have : n ≤ c := ht; omega
    simp [runClaims, this, hitMin]
  | cons k ks ih =>
    obtain ⟨hs, hlt, hle, -, ht⟩ := ht
    rw [runClaims, ih ht, findClaim_eq, hitMin_append, hs]
    · have := List.range'_append (s := c) (m := k.stop - c) (n := n - k.stop) (step := 1)
      rw [show c + 1 * (k.stop - c) = k.stop by omega,
        show k.stop - c + (n - k.stop) = n - c by omega] at this
      rw [this]
    · intro x hx y hy
      simp only [List.mem_range'_1] at hx hy
      omega

/-- **`find_first` is deterministic**: from `usize::MAX`, every tiling of `[0, n)` among `T`
workers and every order that keeps each worker's claims in order leave in the word the first task
of `[0, n)` that satisfies `pred`, or `usize::MAX` if none does, when `n ≤ usize::MAX`. -/
theorem findFirst_deterministic (pred : Nat → Bool) {T n : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (hn : n ≤ usizeMax) :
    runClaims (findClaim pred) π usizeMax = ((List.range n).find? pred).getD usizeMax := by
  rw [runClaims_reorder (findClaim_commute pred) ht.pairwise hr, ht.runClaims_find,
    Nat.sub_zero, ← List.range_eq_range']
  unfold hitMin
  cases hf : (List.range n).find? pred with
  | none => rfl
  | some x =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some, usizeMax] at hn ⊢
    omega

end

end ProverAsm.Runtime
