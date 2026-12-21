module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Perm.Basic

/-!
# Loops over buffers, sums, and the pool's reduction

The Rust-shaped models of `ProverAsm.Mle` write into buffers (`Buf`, a slice as its element at each
index) by loops over a range (`forRange`). A loop whose `j`-th body writes only inside its own block
`[s + j·W, s + (j + 1)·W)` leaves the rest of the buffer alone (`forRange_frame`), and leaves in each
block what its body wrote there (`forRange_value`); nested loops, as a parallel dispatch's chunks
of rows of four-lane stores, are read by applying both at each level.

The pool's `parallel::map_reduce` runs as a sequential loop over the tasks (`mapReduce`). Each worker
reduces the indices it claims into one partial and the dispatcher reduces the partials
(`mapReduceSched`); when the reduction is the sum of a commutative monoid with `0` as its identity,
any split of the tasks among the workers gives the sequential loop's result (`mapReduceSched_eq`).
-/

namespace ProverAsm.Mle

@[expose] public section

/-! ## Buffers and loops -/

/-- A buffer: its element at each index. -/
abbrev Buf (α : Type) := Nat → α

/-- `for j in 0..n { b = body(j, b) }`. -/
def forRange {β : Type} (n : Nat) (body : Nat → β → β) (b : β) : β :=
  (List.range n).foldl (fun b j ↦ body j b) b

@[simp] theorem forRange_zero {β : Type} (body : Nat → β → β) (b : β) : forRange 0 body b = b :=
  rfl

theorem forRange_succ {β : Type} (n : Nat) (body : Nat → β → β) (b : β) :
    forRange (n + 1) body b = body n (forRange n body b) := by
  rw [forRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- The store of `n` values `f 0, …, f (n - 1)` at `s, …, s + n - 1` (a `copy_from_slice`, or a
vector store of `n` lanes). -/
def writeRange {α : Type} (b : Buf α) (s n : Nat) (f : Nat → α) : Buf α :=
  fun x ↦ if s ≤ x ∧ x < s + n then f (x - s) else b x

theorem writeRange_of_lt {α : Type} (b : Buf α) (s n : Nat) (f : Nat → α) {o : Nat} (ho : o < n) :
    writeRange b s n f (s + o) = f o := by
  unfold writeRange
  split_ifs with h
  · rw [Nat.add_sub_cancel_left]
  · omega

theorem writeRange_of_not_mem {α : Type} (b : Buf α) (s n : Nat) (f : Nat → α) {x : Nat}
    (hx : x < s ∨ s + n ≤ x) : writeRange b s n f x = b x := by
  unfold writeRange
  split_ifs with h
  · omega
  · rfl

private theorem add_mul_succ (s j W : Nat) : s + (j + 1) * W = s + j * W + W := by
  rw [Nat.succ_mul, Nat.add_assoc]

/-- A loop whose `j`-th body writes only in `[s + j·W, s + (j + 1)·W)` writes nothing outside
`[s, s + m·W)`. -/
theorem forRange_frame {α : Type} (body : Nat → Buf α → Buf α) (s W : Nat)
    (hframe : ∀ j b x, x < s + j * W ∨ s + j * W + W ≤ x → body j b x = b x) (b : Buf α) :
    ∀ (m x : Nat), x < s ∨ s + m * W ≤ x → forRange m body b x = b x := by
  intro m
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x hx
    have hmW : s + m * W ≤ s + (m + 1) * W := by
      rw [add_mul_succ]; exact Nat.le_add_right _ _
    rw [forRange_succ, hframe m _ x (by rw [← add_mul_succ]; omega), ih x (by omega)]

/-- A loop whose `j`-th body writes only in its block `[s + j·W, s + (j + 1)·W)` and leaves
`f j o` at offset `o < len j ≤ W` of it, whatever the buffer, leaves `f j o` there. -/
theorem forRange_value {α : Type} (body : Nat → Buf α → Buf α) (s W : Nat) (len : Nat → Nat)
    (f : Nat → Nat → α) (hlen : ∀ j, len j ≤ W)
    (hframe : ∀ j b x, x < s + j * W ∨ s + j * W + W ≤ x → body j b x = b x)
    (hval : ∀ j b o, o < len j → body j b (s + j * W + o) = f j o) (b : Buf α) :
    ∀ (m j o : Nat), j < m → o < len j → forRange m body b (s + j * W + o) = f j o := by
  intro m
  induction m with
  | zero => intro j o hj; omega
  | succ m ih =>
    intro j o hj ho
    rw [forRange_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hle : (j + 1) * W ≤ m * W := Nat.mul_le_mul_right W hj
      have hjW : s + j * W + W ≤ s + m * W := by rw [← add_mul_succ]; omega
      rw [hframe m _ _ (Or.inl (by have := hlen j; omega)), ih j o hj ho]
    · exact hval j _ o ho

/-- `forRange_value` at an index given by its block and offset as a quotient and a remainder. -/
theorem forRange_value_div {α : Type} (body : Nat → Buf α → Buf α) (s W : Nat) (len : Nat → Nat)
    (f : Nat → Nat → α) (hlen : ∀ j, len j ≤ W)
    (hframe : ∀ j b x, x < s + j * W ∨ s + j * W + W ≤ x → body j b x = b x)
    (hval : ∀ j b o, o < len j → body j b (s + j * W + o) = f j o) (b : Buf α) (m x : Nat)
    (hx : s ≤ x) (hj : (x - s) / W < m) (ho : (x - s) % W < len ((x - s) / W)) :
    forRange m body b x = f ((x - s) / W) ((x - s) % W) := by
  have hxs : x = s + (x - s) / W * W + (x - s) % W := by
    have := Nat.div_add_mod (x - s) W
    rw [Nat.mul_comm] at this
    omega
  conv_lhs => rw [hxs]
  exact forRange_value body s W len f hlen hframe hval b m _ _ hj ho

/-- A store of `n ≤ W` values at the start of block `j` writes only in that block. -/
theorem writeRange_frame {α : Type} (s W n : Nat) (hn : n ≤ W) (f : Nat → Nat → α) (j : Nat)
    (b : Buf α) (x : Nat) (hx : x < s + j * W ∨ s + j * W + W ≤ x) :
    writeRange b (s + j * W) n (f j) x = b x :=
  writeRange_of_not_mem _ _ _ _ (by omega)

/-! ## Arrays -/

/-- An entry of an `Array.ofFn`, read by `getD`. -/
theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) {i : Nat} (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- An entry of an array in range, read by `getD`. -/
theorem getD_of_lt {α : Type} (t : Array α) (d : α) {i : Nat} (h : i < t.size) :
    t.getD i d = t[i] := by
  simp [Array.getD_eq_getD_getElem?, h]

/-! ## Sums -/

open Finset in
/-- A loop adding `f i` for `i` in a list, from `a`. -/
theorem foldl_add_eq {M : Type} [AddCommMonoid M] (f : Nat → M) (l : List Nat) (a : M) :
    l.foldl (fun acc i ↦ acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

open Finset in
/-- The sum over `List.range n` is the `Finset` sum over `range n`. -/
theorem sum_map_range {M : Type} [AddCommMonoid M] (f : Nat → M) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

open Finset in
/-- A loop adding `f t` for the `t < n` that pass a test, from `0`. -/
theorem foldl_if_add_eq_sum {M : Type} [AddCommMonoid M] (p : Nat → Prop) [DecidablePred p]
    (f : Nat → M) (n : Nat) :
    (List.range n).foldl (fun acc t ↦ if p t then acc + f t else acc) 0 =
      ∑ t ∈ range n, if p t then f t else 0 := by
  have h : (fun acc t ↦ if p t then acc + f t else acc) =
      fun acc t ↦ acc + (if p t then f t else 0) := by
    funext acc t
    split_ifs <;> simp
  rw [h, foldl_add_eq, zero_add, sum_map_range]

open Finset in
/-- `Σ_{i < n} f i` as a loop from `0`. -/
theorem forRange_add_eq_sum {M : Type} [AddCommMonoid M] (f : Nat → M) (n : Nat) :
    forRange n (fun i acc ↦ acc + f i) 0 = ∑ i ∈ range n, f i := by
  rw [forRange, foldl_add_eq, zero_add, sum_map_range]

open Finset in
/-- A sum over `2·m` indices, by pairs. -/
theorem sum_range_two_mul {M : Type} [AddCommMonoid M] (f : Nat → M) (m : Nat) :
    ∑ i ∈ range (2 * m), f i = ∑ j ∈ range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

open Finset in
/-- A sum over `m·W` indices, by blocks of `W`. -/
theorem sum_range_mul_blocks {M : Type} [AddCommMonoid M] (f : Nat → M) (m W : Nat) :
    ∑ i ∈ range (m * W), f i = ∑ j ∈ range m, ∑ o ∈ range W, f (j * W + o) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

open Finset in
/-- A sum over `n ≥ k` indices of a function zero from `k` on is its sum over `k` indices. -/
theorem sum_range_of_zero {M : Type} [AddCommMonoid M] (f : Nat → M) {k n : Nat} (hkn : k ≤ n)
    (hz : ∀ i, k ≤ i → f i = 0) : ∑ i ∈ range n, f i = ∑ i ∈ range k, f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [sum_range_add, Finset.sum_eq_zero (fun i _ ↦ hz (k + i) (Nat.le_add_right _ _)), add_zero]

/-! ## The pool's reduction -/

/-- `parallel::map_reduce(n, || identity, map, reduce)` as a sequential loop over the tasks. -/
def mapReduce {α : Type} (n : Nat) (identity : α) (map : Nat → α) (reduce : α → α → α) : α :=
  forRange n (fun i acc ↦ reduce acc (map i)) identity

/-- A worker's partial in `parallel::map_reduce`: `none` if it claimed no task, otherwise the
first task's value with the others it claimed, in its order, reduced into it. -/
def workerPartial {α : Type} (map : Nat → α) (reduce : α → α → α) : List Nat → Option α
  | [] => none
  | i :: is => some (is.foldl (fun acc j ↦ reduce acc (map j)) (map i))

/-- `parallel::map_reduce` under one schedule: `workers` lists each worker's tasks in the order it
ran them, and the dispatcher reduces the workers' partials, in its slots' order, into
`identity`. -/
def mapReduceSched {α : Type} (workers : List (List Nat)) (identity : α) (map : Nat → α)
    (reduce : α → α → α) : α :=
  (workers.filterMap (workerPartial map reduce)).foldl reduce identity

private theorem foldl_add_partials {M : Type} [AddCommMonoid M] (map : Nat → M)
    (workers : List (List Nat)) (a : M) :
    (workers.filterMap (workerPartial map (· + ·))).foldl (· + ·) a =
      a + (workers.flatten.map map).sum := by
  induction workers generalizing a with
  | nil => simp
  | cons w ws ih =>
    cases w with
    | nil => rw [List.filterMap_cons_none rfl, ih, List.flatten_cons, List.nil_append]
    | cons i is =>
      have hw : workerPartial map (· + ·) (i :: is) = some (map i + (is.map map).sum) :=
        congrArg some (foldl_add_eq map is (map i))
      rw [List.filterMap_cons_some hw, List.foldl_cons, ih]
      simp only [List.flatten_cons, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, add_assoc]

/-- **The pool's reduction does not depend on the schedule.** If the workers' tasks are the tasks
`0, …, n - 1`, each once, in any split and any order, the scheduled sum is the sequential loop's. -/
theorem mapReduceSched_eq {M : Type} [AddCommMonoid M] (map : Nat → M) (n : Nat)
    (workers : List (List Nat)) (h : workers.flatten.Perm (List.range n)) :
    mapReduceSched workers 0 map (· + ·) = mapReduce n 0 map (· + ·) := by
  rw [mapReduceSched, foldl_add_partials, mapReduce, forRange, foldl_add_eq, (h.map map).sum_eq]

end

end ProverAsm.Mle
