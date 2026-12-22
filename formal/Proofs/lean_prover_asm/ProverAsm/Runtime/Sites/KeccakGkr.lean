module

public import ProverAsm.Runtime.Sites.Common

/-!
# The dispatch sites of `keccak_gkr` (C9)

The fourteen dispatches of `crates/prover/keccak_gkr` in the pinned prover, at the model level
(`ProverAsm/Runtime/Sites.md`). Every combine is XOR on words (`Sums::merge`, `F192Unreduced`'s
`^`, `add_mul`'s polynomials), so `CommOp` holds by `commOp_xor`.

- Blocks (`witness::run`, `Witness::from_committed`): `for_each` over the blocks, block `g` writing
  its own slot and its own words of every committed lane (`blocks_deterministic`).
- One slot per task (`open::step_sums`' folds, `map_collect` of a `BitFold` per group):
  `stepFolds_deterministic`.
- Chunks updated in place (`open::step_sums`' sums, `chunks_mut` in chunks of `STEP_CHUNK`, each
  adding its blocks' folded sums to its own entries): `stepSums_deterministic`.
- Reductions (`prover::Layer::skip_sums`, `pack_products_buckets`, `open::slot_slices`,
  `AtInstance::value`): `map_reduce_with_state` or `fold_reduce`, each task's value independent of
  the worker's scratch (`xorReduce_deterministic`).
- Reductions that publish rows: a task writes its own rows of the output and folds into its
  worker's accumulator, rows that follow each other (`prover::Round::pass`, twice:
  `roundPass_deterministic`, its layout `passConsecutive`) or chunks of `ROW_CHUNK` rows (`open::rows_and_sums`, twice, by
  `map_reduce_chunks_mut`: `chunksReduce_deterministic`).
-/

namespace ProverAsm.Runtime

public section

variable {β S : Type} {op : β → β → β} {e : β}

/-- **The blocks' dispatch is deterministic** (`witness::run`, `Witness::from_committed`): every
tiling of the `n` blocks writes block `g`'s own data as `block g`. -/
theorem blocks_deterministic {B : Type} (block : Nat → B) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → B) :
    runClaims (loopEff (mapRange id (· + 1) (fun g _ ↦ block g))) π v =
      fun g ↦ if g < n then block g else v g :=
  slots_deterministic _ ht hr v

/-- **`step_sums`' folds are deterministic**: every tiling of the groups writes group `i`'s
`BitFold` as `fold i`. -/
theorem stepFolds_deterministic {B : Type} (fold : Nat → B) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → B) :
    runClaims (loopEff (mapRange id (· + 1) (fun i _ ↦ fold i))) π v =
      fun i ↦ if i < n then fold i else v i :=
  slots_deterministic _ ht hr v

/-- **`step_sums`' sums are deterministic**: every tiling of the chunks of `w > 0` entries adds
entry `j`'s folded sums (`add j`) to it, for every entry below `n`. -/
theorem stepSums_deterministic {E : Type} (add : Nat → E → E) {w n T : Nat} (hw : 0 < w)
    {cs π : List Claim} (ht : Tiles T 0 ((n + w - 1) / w) cs) (hr : Reorder cs π) (v : Nat → E) :
    runClaims (loopEff (mapRange (chunkLo w) (chunkHi w n) add)) π v =
      fun j ↦ if j < n then add j (v j) else v j :=
  chunks_deterministic hw add ht hr v

/-- **An XOR reduction with scratch is deterministic** (`skip_sums`, `pack_products_buckets`,
`slot_slices`, `AtInstance::value`): from any scratch and zero accumulators, the workers'
accumulators combine to the XOR of every task's value. -/
theorem xorReduce_deterministic (h : CommOp op e) (value : Nat → β) (scr : Nat → S → S)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (s0 : Nat → S) :
    combine op e T (fun w ↦ (runClaims (reduceStateClaim op value scr) π
        (fun w ↦ (s0 w, e)) w).2) =
      fold op e ((List.range n).map value) :=
  reduceState_deterministic h value scr ht hr s0

/-- **A reduction that publishes rows is deterministic** (`Round::pass`, `rows_and_sums`): task
`t` writes the `len t` rows from `pos t` as `row` and folds its value into its worker's
accumulator. Every tiling of the `n` tasks, in every order that keeps each worker's claims in
order, writes every row from `pos 0` to `pos n` and combines the accumulators to the fold of every
task's value. -/
theorem publishReduce_deterministic {R : Type} (h : CommOp op e) {pos len : Nat → Nat}
    (hc : Consecutive pos len) (row : Nat → R) (value : Nat → β) (scr : Nat → S → S)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → R)
    (s0 : Nat → S) :
    let out := runClaims (pairEff (loopEff (mapRange pos (fun t ↦ pos t + len t)
      (fun i _ ↦ row i))) (reduceStateClaim op value scr)) π (v, fun w ↦ (s0 w, e))
    out.1 = (fun i ↦ if pos 0 ≤ i ∧ i < pos n then row i else v i) ∧
      combine op e T (fun w ↦ (out.2 w).2) = fold op e ((List.range n).map value) := by
  simp only [runClaims_pairEff]
  exact ⟨consecutive_deterministic hc _ ht hr v, reduceState_deterministic h value scr ht hr s0⟩

/-- **A reduction over chunks that it writes is deterministic** (`rows_and_sums`): task `t` writes
its chunk of `w > 0` rows among `len` as `row` and folds its value into its worker's accumulator.
Every tiling of the chunks writes every row below `len` and combines the accumulators to the fold
of every chunk's value. -/
theorem chunksReduce_deterministic {R : Type} (h : CommOp op e) {w len : Nat} (hw : 0 < w)
    (row : Nat → R) (value : Nat → β) (scr : Nat → S → S) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + w - 1) / w) cs) (hr : Reorder cs π) (v : Nat → R) (s0 : Nat → S) :
    let out := runClaims (pairEff (loopEff (mapRange (chunkLo w) (chunkHi w len)
      (fun i _ ↦ row i))) (reduceStateClaim op value scr)) π (v, fun w ↦ (s0 w, e))
    out.1 = (fun i ↦ if i < len then row i else v i) ∧
      combine op e T (fun w ↦ (out.2 w).2) =
        fold op e ((List.range ((len + w - 1) / w)).map value) := by
  simp only [runClaims_pairEff]
  exact ⟨chunks_deterministic hw _ ht hr v, reduceState_deterministic h value scr ht hr s0⟩

/-! ## `Round::pass`'s rows -/

/-- `Round::pass`'s task `τ` writes from row `live · segment + group · t`, of `ROW` words each:
`segment = τ / k` and `t = τ % k`, with `k = ⌈live / group⌉` tasks per segment. -/
def passPos (ROW live group k τ : Nat) : Nat := ROW * (live * (τ / k) + group * (τ % k))

/-- `Round::pass`'s task `τ` writes `min group (live - group · t)` rows (`n`), the last task of a
segment the rest of its `live` rows. -/
def passLen (ROW live group k τ : Nat) : Nat := ROW * min group (live - group * (τ % k))

/-- `k = ⌈live / group⌉` tasks per segment: `group · (k - 1) < live ≤ group · k`. -/
theorem passTasks {live group : Nat} (hg : 0 < group) (hl : 0 < live) :
    group * ((live + group - 1) / group - 1) < live ∧ live ≤ group * ((live + group - 1) / group) := by
  have h1 := Nat.div_add_mod (live + group - 1) group
  have h2 := Nat.mod_lt (live + group - 1) hg
  generalize (live + group - 1) / group = k at *
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel]
    rw [Nat.mul_succ] at h1 ⊢
    omega

/-- **`Round::pass`'s rows follow each other**: each task's rows start where the previous task's
stop, from segment to segment. -/
theorem passConsecutive {ROW live group k : Nat} (hk : group * (k - 1) < live)
    (hk' : live ≤ group * k) : Consecutive (passPos ROW live group k) (passLen ROW live group k) := by
  have hk0 : 0 < k := by
    cases k with
    | zero => simp at hk hk'; omega
    | succ k => exact Nat.succ_pos k
  intro τ
  have hτ := Nat.div_add_mod τ k
  have ht := Nat.mod_lt τ hk0
  simp only [passPos, passLen]
  generalize τ / k = s at *
  generalize τ % k = t at *
  subst hτ
  by_cases h : t + 1 < k
  · have e : k * s + t + 1 = (t + 1) + k * s := by omega
    rw [e, Nat.add_mul_div_left _ _ hk0, Nat.div_eq_of_lt h, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    have hle : group * (t + 1) ≤ group * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hle
    rw [Nat.min_eq_left (by omega), Nat.mul_succ, ← Nat.add_assoc, Nat.mul_add]
  · have htk : t + 1 = k := by omega
    have e : k * s + t + 1 = 0 + k * (s + 1) := by rw [Nat.mul_succ]; omega
    rw [e, Nat.add_mul_div_left _ _ hk0, Nat.zero_div, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
    have hlt : group * t < live := by rw [← htk, Nat.add_sub_cancel] at hk; exact hk
    have hle : live ≤ group * t + group := by rw [← htk, Nat.mul_succ] at hk'; exact hk'
    rw [Nat.min_eq_right (by omega)]
    have e2 : ROW * live = ROW * (group * t) + ROW * (live - group * t) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [Nat.mul_succ, Nat.mul_add, Nat.mul_add, e2]
    omega

/-- **`Round::pass` is deterministic**: with `0 < group` and `0 < live`, its `segments · k` tasks
write every row from `0` to `live · segments` (in words, `ROW` per row) and combine their sums by
XOR to the fold of every task's value, whatever the tiling, the workers and the order. -/
theorem roundPass_deterministic {R : Type} (h : CommOp op e) {ROW live group segments : Nat}
    (hg : 0 < group) (hl : 0 < live) (row : Nat → R) (value : Nat → β) (scr : Nat → S → S)
    {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (segments * ((live + group - 1) / group)) cs) (hr : Reorder cs π)
    (v : Nat → R) (s0 : Nat → S) :
    let k := (live + group - 1) / group
    let out := runClaims (pairEff (loopEff (mapRange (passPos ROW live group k)
      (fun t ↦ passPos ROW live group k t + passLen ROW live group k t) (fun i _ ↦ row i)))
      (reduceStateClaim op value scr)) π (v, fun w ↦ (s0 w, e))
    out.1 = (fun i ↦ if passPos ROW live group k 0 ≤ i ∧
        i < passPos ROW live group k (segments * k) then row i else v i) ∧
      combine op e T (fun w ↦ (out.2 w).2) =
        fold op e ((List.range (segments * k)).map value) :=
  publishReduce_deterministic h (passConsecutive (passTasks hg hl).1 (passTasks hg hl).2) row
    value scr ht hr v s0

/-- The rows that `Round::pass`'s tasks write: from `0` to `ROW · live · segments`. -/
theorem passPos_range {ROW live group segments : Nat} (hg : 0 < group) (hl : 0 < live) :
    passPos ROW live group ((live + group - 1) / group) 0 = 0 ∧
      passPos ROW live group ((live + group - 1) / group)
        (segments * ((live + group - 1) / group)) = ROW * (live * segments) := by
  have hk0 : 0 < (live + group - 1) / group := by
    have := (passTasks hg hl).2
    generalize (live + group - 1) / group = k at *
    cases k with
    | zero => simp at this; omega
    | succ k => exact Nat.succ_pos k
  refine ⟨by simp [passPos], ?_⟩
  simp only [passPos]
  rw [Nat.mul_comm segments, Nat.mul_div_cancel_left _ hk0, Nat.mul_mod_right, Nat.mul_zero,
    Nat.add_zero]

end

end ProverAsm.Runtime
