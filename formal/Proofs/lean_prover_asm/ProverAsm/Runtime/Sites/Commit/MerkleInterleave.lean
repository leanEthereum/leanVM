module

public import ProverAsm.Runtime.Sites.Commit.Merkle

/-!
# The Merkle builder's concurrent absorbs, as atomic steps

The deep pass's tasks absorb their blocks concurrently (`Commit/Merkle.lean`). An absorb is a
sequence of atomic steps (`AbsorbPc`, `absorbStep`), cut where `Builder.absorb` and `complete` touch
memory another task can see:

- `start`: the block's leaves hashed and, in a cut tree, its groups climbed to the cut: node writes
  of the block's own subtree (`hashLeaves`, `climb`).
- `node`: `complete`'s climb of `n` nodes of a level, writes of their own parents only; or a whole
  level's climb to the root.
- `arrive`: the unit's `fetch_add` (`Progress::arrive`, `merkle.rs:288`), whose result says whether
  this is the unit's last arrival, which then climbs the unit (`node` again), reading the nodes the
  other arrivals wrote.

The claim (`Progress::claim`) is not a step: the model's builder has no block flags, and the claims'
`swap`s only assert distinct blocks, which the start states give.

**The memory-model assumption (DRF-SC).** An execution of the concurrent absorbs is a run of these
steps one at a time on one store, in some interleaving that keeps each task's steps in order
(`runTrace`). It holds because the absorbs are data-race-free under the C++/Rust memory model: a
node's write precedes its task's arrival (program order), the arrival's `AcqRel` `fetch_add`
precedes the unit's last arrival in the counter's modification order, so it happens before the last
arrival's climb, which alone reads it; every other pair of node accesses is to different nodes. A
data-race-free program has only sequentially consistent executions, and steps that touch no node or
counter another step touches concurrently may be taken as atomic.

A one-task trace is `Builder.absorb` (`runAbsorb_start`), and the blocks' tasks run one after the
other are `absorbAll` (`runTrace_sequential`), so every sequential order is an allowed interleaving.
`AbsorbsLinearize` states the converse, the linearization: every allowed interleaving that runs every
task to its end leaves the builder as `absorbAll` over some permutation of the blocks. With it, the
tree is `buildTreeM`'s whatever the interleaving (`interleaved_finish`, from `absorbAll_finish`).
-/

namespace ProverAsm.Runtime

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters LeanVM.Semantics
  LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- Where an absorb is: before its first step, before `complete`'s climb of `n` nodes of `level`
from `first` (with `fuel`), before the arrival of `n` nodes of `level` from `first` at their unit,
or finished. -/
inductive AbsorbPc where
  | start (first : Nat) (rows : List (List UInt8))
  | node (fuel level first n : Nat)
  | arrive (fuel level first n : Nat)
  | done

variable (π : KeccakState → KeccakState)

/-- One atomic step of an absorb: the store after it and where the absorb is then. -/
def absorbStep : AbsorbPc → Builder → Builder × AbsorbPc
  | .start first rows, st =>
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
    (hk : 130 ≤ k) : runAbsorb π k (.start first rows) st = (st.absorb π first rows, .done) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [runAbsorb]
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

/-- The blocks' tasks: task `k` absorbs block `k`, its rows at leaf `k · 2^b`; the others have
nothing to do. -/
def startPcs (b : Nat) (rows : Nat → List (List UInt8)) (blocks : List Nat) : Nat → AbsorbPc :=
  fun k ↦ if k ∈ blocks then .start (k * 2 ^ b) (rows k) else .done

/-- **The blocks' tasks one after the other are `absorbAll`**: 130 steps of each block of `l` in
turn, the blocks distinct. Every sequential order is an allowed interleaving. -/
theorem runTrace_sequential (b : Nat) (rows : Nat → List (List UInt8)) :
    ∀ (l : List Nat) (pcs : Nat → AbsorbPc) (st : Builder), l.Nodup →
      (∀ k ∈ l, pcs k = .start (k * 2 ^ b) (rows k)) →
      (runTrace π (l.flatMap fun k ↦ List.replicate 130 k) pcs st).1 = absorbAll π b rows l st
  | [], _, _, _, _ => rfl
  | k :: l, pcs, st, hnd, hpcs => by
    rw [List.flatMap_cons, runTrace_append, runTrace_replicate, absorbAll_cons]
    have hk := hpcs k List.mem_cons_self
    rw [hk, runAbsorb_start π st _ _ (Nat.le_refl _)]
    refine runTrace_sequential b rows l _ _ (List.nodup_cons.mp hnd).2 fun k' hk' ↦ ?_
    have hne : k' ≠ k := fun e ↦ (List.nodup_cons.mp hnd).1 (e ▸ hk')
    simp only [ite_eq_right hne]
    exact hpcs k' (List.mem_cons_of_mem _ hk')

/-- **The linearization of the concurrent absorbs**: every allowed interleaving of the tasks of the
`N` blocks from `st0` that runs every task to its end leaves the store as `absorbAll` over some
permutation of the blocks. -/
def AbsorbsLinearize (b : Nat) (rows : Nat → List (List UInt8)) (N : Nat) (st0 : Builder) : Prop :=
  ∀ tr : List Nat, (∀ k, (runTrace π tr (startPcs b rows (List.range N)) st0).2 k = .done) →
    ∃ order : List Nat, order.Perm (List.range N) ∧
      (runTrace π tr (startPcs b rows (List.range N)) st0).1 = absorbAll π b rows order st0

/-- **The tree is `buildTreeM`'s whatever the interleaving**, given the linearization: every allowed
interleaving that runs every block's task to its end leaves a builder whose `finish` returns
`buildTreeM`'s root and nodes. The conditions on the tree and the blocks are `absorbAll_finish`'s. -/
theorem interleaved_finish {h b lanes : Nat} (rowWords dataWords leafWords : Nat)
    (rows : Nat → List (List UInt8)) (word : Word) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (hh : h ≤ 62) (hb : b ≤ h) (hcut : cutFrom ≤ 2 ^ h → cutLevels ≤ b)
    (hrows : ∀ k, (rows k).length = 2 ^ b)
    (hleaf : ∀ k < 2 ^ (h - b), ∀ i < 2 ^ b,
      (LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords)).hash π ((rows k).getD i []) =
        specNode π word 0 (k * 2 ^ b + i))
    (hlin : AbsorbsLinearize π b rows (2 ^ (h - b))
      (Builder.new (2 ^ h) rowWords dataWords leafWords lanes))
    (tr : List Nat)
    (hdone : ∀ k, (runTrace π tr (startPcs b rows (List.range (2 ^ (h - b))))
      (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)).2 k = .done) :
    ∃ t, (runTrace π tr (startPcs b rows (List.range (2 ^ (h - b))))
        (Builder.new (2 ^ h) rowWords dataWords leafWords lanes)).1.finish = some t ∧
      t.root = (Id.run (buildTreeM (m := Id) π h word)).root ∧
      ∀ j i, (Builder.new (2 ^ h) rowWords dataWords leafWords lanes).cut ≤ j → j ≤ h →
        i < 2 ^ (h - j) →
        t.node j i = ((Id.run (buildTreeM (m := Id) π h word)).levels.getD j #[]).getD i default := by
  obtain ⟨order, hperm, he⟩ := hlin tr hdone
  rw [he]
  exact absorbAll_finish (π := π) rowWords dataWords leafWords rows order word hl0 hl hh hb hcut
    hperm hrows fun k hk i hi ↦ hleaf k (List.mem_range.mp (hperm.subset hk)) i hi

end

end ProverAsm.Runtime
