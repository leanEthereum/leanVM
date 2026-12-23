module

public import ProverAsm.Runtime.Sites.Commit.Merkle

/-!
# The Merkle builder's absorbs, as atomic steps

The deep pass's tasks absorb their blocks concurrently (`Commit/Merkle.lean`). An absorb is a
sequence of atomic steps (`AbsorbPc`, `absorbStep`), cut where `Builder.absorb` and `complete` touch
memory another task can see:

- `start`: the claim (`Progress::claim`'s `swap` of the block's flag): nothing in the model's builder,
  which has no block flags; the task is then `claimed`. The flag's `swap` is an atomic access, after
  which other tasks step, so the claim is its own step.
- `claimed`: the block's leaves hashed and, in a cut tree, its groups climbed to the cut: node writes
  of the block's own subtree (`hashLeaves`, `climb`).
- `node`: `complete`'s climb of `n` nodes of a level, writes of their own parents only; or a whole
  level's climb to the root.
- `arrive`: the unit's `fetch_add` (`Progress::arrive`, `merkle.rs:288`), whose result says whether
  this is the unit's last arrival, which then climbs the unit (`node` again), reading the nodes the
  other arrivals wrote.

The claims' `swap`s only assert distinct blocks, which the dispatch's tiling gives.

`runTrace` runs the steps of the tasks a list names, one at a time on one store. A task's steps
alone are `Builder.absorb` (`runAbsorb_start`), and the blocks' tasks one after the other are
`absorbAll` (`runTrace_sequential`). `MerkleInterleave/Linearize.lean` proves every interleaving the
same as the sequential run.
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- Where an absorb is: before its first step (the claim), claimed before the block's leaves, before
`complete`'s climb of `n` nodes of `level` from `first` (with `fuel`), before the arrival of `n` nodes
of `level` from `first` at their unit, or finished. -/
inductive AbsorbPc where
  | start (first : Nat) (rows : List (List UInt8))
  | claimed (first : Nat) (rows : List (List UInt8))
  | node (fuel level first n : Nat)
  | arrive (fuel level first n : Nat)
  | done

variable (π : KeccakState → KeccakState)

/-- One atomic step of an absorb: the store after it and where the absorb is then. -/
def absorbStep : AbsorbPc → Builder → Builder × AbsorbPc
  | .start first rows, st => (st, .claimed first rows)
  | .claimed first rows, st =>
    let n := rows.length
    let st := st.hashLeaves π first rows
    if st.cut = 0 then (st, .node 64 0 first n)
    else
      let chunk := min n scratchLeaves
      let st := (List.range (n / chunk)).foldl
        (fun st k ↦ st.climb π 0 (first + k * chunk) chunk st.cut) st
      (st, .node 64 st.cut (first >>> st.cut) (n >>> st.cut))
  | .node 0 _ _ _, st => (st, .done)
  | .node (fuel + 1) level first n, st =>
    if n = st.width level then (st.climb π level 0 n (Nat.log2 n), .done)
    else
      let height := Nat.log2 (max (n / st.lanes) 1)
      (st.climb π level first n height, .arrive fuel (level + height) (first >>> height) (n >>> height))
  | .arrive fuel level first n, st =>
    let unit := min unitNodes (st.width level)
    let count := st.units level (first / unit) + n
    ({ st with units := fun l u ↦ if l = level ∧ u = first / unit then count else st.units l u },
      if count = unit then .node fuel level (first - first % unit) unit else .done)
  | .done, st => (st, .done)

/-- `k` steps of one absorb, alone. -/
def runAbsorb : Nat → AbsorbPc → Builder → Builder × AbsorbPc
  | 0, pc, st => (st, pc)
  | k + 1, pc, st => runAbsorb k (absorbStep π pc st).2 (absorbStep π pc st).1

theorem runAbsorb_done : ∀ (k : Nat) (st : Builder), runAbsorb π k .done st = (st, .done)
  | 0, _ => rfl
  | k + 1, st => runAbsorb_done k st

/-- `complete`'s steps, alone, are `complete`. -/
theorem runAbsorb_node : ∀ (fuel : Nat) (st : Builder) (level first n k : Nat), 2 * fuel + 1 ≤ k →
    runAbsorb π k (.node fuel level first n) st = (complete π fuel st level first n, .done)
  | 0, st, _, _, _, k + 1, _ => runAbsorb_done π k st
  | fuel + 1, st, level, first, n, k + 1, hk => by
    rw [runAbsorb]
    by_cases hw : n = st.width level
    · simp only [absorbStep, complete, ite_eq_left hw]
      exact runAbsorb_done π k _
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [absorbStep, complete, ite_eq_right hw]
      rw [runAbsorb]
      simp only [absorbStep]
      split
      · exact runAbsorb_node fuel _ _ _ _ k' (by omega)
      · exact runAbsorb_done π k' _

/-- **An absorb's steps, alone, are `Builder.absorb`.** -/
theorem runAbsorb_start (st : Builder) (first : Nat) (rows : List (List UInt8)) {k : Nat}
    (hk : 131 ≤ k) : runAbsorb π k (.start first rows) st = (st.absorb π first rows, .done) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [runAbsorb, runAbsorb]
  simp only [absorbStep, Builder.absorb]
  split
  · exact runAbsorb_node π 64 _ _ _ _ k' (by omega)
  · exact runAbsorb_node π 64 _ _ _ _ k' (by omega)

/-! ## Interleavings -/

/-- A step of task `i`: the store after it, and the tasks' places. -/
def traceStep (pcs : Nat → AbsorbPc) (st : Builder) (i : Nat) : Builder × (Nat → AbsorbPc) :=
  ((absorbStep π (pcs i) st).1, fun j ↦ if j = i then (absorbStep π (pcs i) st).2 else pcs j)

/-- The steps of the tasks `tr` lists, in that order, one at a time on one store. -/
def runTrace : List Nat → (Nat → AbsorbPc) → Builder → Builder × (Nat → AbsorbPc)
  | [], pcs, st => (st, pcs)
  | i :: tr, pcs, st => runTrace tr (traceStep π pcs st i).2 (traceStep π pcs st i).1

theorem runTrace_append (tr tr' : List Nat) (pcs : Nat → AbsorbPc) (st : Builder) :
    runTrace π (tr ++ tr') pcs st =
      runTrace π tr' (runTrace π tr pcs st).2 (runTrace π tr pcs st).1 := by
  induction tr generalizing pcs st with
  | nil => rfl
  | cons i tr ih => exact ih _ _

/-- `k` steps of task `i` alone: `runAbsorb`, the others untouched. -/
theorem runTrace_replicate (i : Nat) : ∀ (k : Nat) (pcs : Nat → AbsorbPc) (st : Builder),
    runTrace π (List.replicate k i) pcs st =
      ((runAbsorb π k (pcs i) st).1,
        fun j ↦ if j = i then (runAbsorb π k (pcs i) st).2 else pcs j)
  | 0, pcs, st => by
    simp only [List.replicate, runTrace, runAbsorb]
    congr 1
    funext j
    by_cases h : j = i
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
  | k + 1, pcs, st => by
    rw [List.replicate_succ, runTrace, runTrace_replicate i k, runAbsorb]
    simp only [traceStep, ite_true]
    congr 1
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [h]

/-- **The blocks' tasks one after the other are `absorbAll`**: 131 steps of each block of `l` in
turn, the blocks distinct. Every sequential order is an allowed interleaving. -/
theorem runTrace_sequential (b : Nat) (rows : Nat → List (List UInt8)) :
    ∀ (l : List Nat) (pcs : Nat → AbsorbPc) (st : Builder), l.Nodup →
      (∀ k ∈ l, pcs k = .start (k * 2 ^ b) (rows k)) →
      (runTrace π (l.flatMap fun k ↦ List.replicate 131 k) pcs st).1 = absorbAll π b rows l st
  | [], _, _, _, _ => rfl
  | k :: l, pcs, st, hnd, hpcs => by
    rw [List.flatMap_cons, runTrace_append, runTrace_replicate, absorbAll_cons]
    have hk := hpcs k List.mem_cons_self
    rw [hk, runAbsorb_start π st _ _ (Nat.le_refl _)]
    refine runTrace_sequential b rows l _ _ (List.nodup_cons.mp hnd).2 fun k' hk' ↦ ?_
    have hne : k' ≠ k := fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hk')
    simp only [ite_eq_right hne]
    exact hpcs k' (List.mem_cons_of_mem _ hk')

end

end ProverAsm.Runtime
