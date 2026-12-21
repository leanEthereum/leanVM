module

public import ProverAsm.Runtime.Sites.Common

/-!
# The dispatch sites of the bus (C8)

The ten dispatches of `lean_vm_core`'s `gkr`, `leaf` and `table_sumcheck` in the pinned
`x86v3clmul` prover, at the model level (`ProverAsm/Runtime/Sites-A-sites-c8.md`). Every combine is
XOR on words (`F192`'s addition in `add4`, `Prod8`'s `^` in `table_sumcheck::xor`), so `CommOp`
holds by `commOp_xor`.

- `sum_tasks` (`gkr.rs:38`), three times (`round_message_scalar`, `fold_and_message_scalar`,
  `vertical::message`): `map_reduce` by `add4`, whose result is `sum_tasks`' serial branch
  (`sumTasks_deterministic`). `round_message_scalar`'s windows have `window_rows` rows, a width that
  depends on the thread count (`gkr.rs:29`, `windowRows`); the windows' sums are the sum over every
  pair whatever the width (`fold_windows`), so the message does not depend on the thread count
  (`roundMessageScalar_deterministic`).
- Chunks written in place: `next_level` (`nextLevel_deterministic`), `fold_scalar`, whose chunks of
  `4 · window_rows` entries again depend on the thread count while what they write does not
  (`foldScalar_deterministic`, `foldEntry_at`).
- Reductions that write their own rows: `fold_and_message_scalar` (`famsScalar_deterministic`, its
  ranges `famsRange`) and `vertical::fold`, whose tasks are a list of a tree and its first group
  (`vfoldTasks`), writing each tree's own groups (`verticalFold_deterministic`).
- `leaf::build_leaves`: `for_each` over a group of blocks and a run of rows, writing three levels of
  every block of the group (`buildLeaves_deterministic`, the levels' slices `leafSlice`), disjoint
  because the blocks tile their side's leaves (`BlocksApart`).
- `table_sumcheck`: `map_reduce_chunks_mut` over two buffers' chunks (`expand`,
  `tableExpand_deterministic`; `fold_and_message`, `tableFold_deterministic`) and `map_collect` of a
  column's evaluation (`tableEvals_deterministic`).

The tasks that own slots other than a range of one buffer (`vertical::fold`, `build_leaves`) take
`mapOwn`: task `t` updates the slots `j` it owns (`own t j`), and tasks own disjoint slots
(`OwnDisjoint`).
-/

namespace ProverAsm.Runtime

@[expose] public section

variable {ι β : Type} {op : β → β → β} {e : β}

/-! ## Tasks that own disjoint slots -/

/-- A task that updates each slot `j` it owns by `g j`, in place. -/
def mapOwn (own : Nat → ι → Bool) (g : ι → β → β) (t : Nat) (v : ι → β) : ι → β :=
  fun j ↦ if own t j then g j (v j) else v j

/-- Different tasks own different slots. -/
def OwnDisjoint (own : Nat → ι → Bool) : Prop :=
  ∀ t t', t ≠ t' → ∀ j, own t j = true → own t' j = true → False

theorem mapOwn_comm {own : Nat → ι → Bool} (g : ι → β → β) (hd : OwnDisjoint own) :
    ∀ t t', t ≠ t' → ∀ v, mapOwn own g t (mapOwn own g t' v) =
      mapOwn own g t' (mapOwn own g t v) := by
  intro t t' htt v
  funext j
  simp only [mapOwn]
  by_cases h : own t j = true <;> by_cases h' : own t' j = true
  · exact (hd t t' htt j h h').elim
  · simp [h, h']
  · simp [h, h']
  · simp [h, h']

theorem mapOwn_prefix {own : Nat → ι → Bool} (g : ι → β → β) (hd : OwnDisjoint own) :
    ∀ (n : Nat) (v : ι → β),
      (List.range n).foldl (fun d t ↦ mapOwn own g t d) v =
        fun j ↦ if ∃ t, t < n ∧ own t j = true then g j (v j) else v j
  | 0, v => by funext j; simp
  | n + 1, v => by
    rw [List.range_succ, List.foldl_append, mapOwn_prefix g hd n v, List.foldl_cons,
      List.foldl_nil]
    funext j
    simp only [mapOwn]
    by_cases h : own n j = true
    · have hn : ¬ ∃ t, t < n ∧ own t j = true := fun ⟨t, ht, h'⟩ ↦
        hd n t (by omega) j h h'
      rw [ite_eq_left h, ite_eq_right hn, ite_eq_left ⟨n, by omega, h⟩]
    · have he : (∃ t, t < n + 1 ∧ own t j = true) ↔ ∃ t, t < n ∧ own t j = true :=
        ⟨fun ⟨t, ht, h'⟩ ↦ ⟨t, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
          · exact ht
          · exact absurd h' h, h'⟩,
          fun ⟨t, ht, h'⟩ ↦ ⟨t, by omega, h'⟩⟩
      rw [ite_eq_right h]
      by_cases h' : ∃ t, t < n ∧ own t j = true
      · rw [ite_eq_left h', ite_eq_left (he.mpr h')]
      · rw [ite_eq_right h', ite_eq_right (fun h'' ↦ h' (he.mp h''))]

/-- **Tasks that own disjoint slots are deterministic**: every tiling of the `n` tasks among `T`
workers, in every order that keeps each worker's claims in order, updates each slot that a task
owns by `g`, and leaves the others. -/
theorem mapOwn_deterministic {own : Nat → ι → Bool} (g : ι → β → β) (hd : OwnDisjoint own)
    {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : ι → β) :
    runClaims (loopEff (mapOwn own g)) π v =
      fun j ↦ if ∃ t, t < n ∧ own t j = true then g j (v j) else v j := by
  rw [forEach_deterministic _ (mapOwn_comm g hd) ht hr, mapOwn_prefix g hd]

/-- Two indices of a list without duplicates that hold the same element are equal. -/
theorem getElem?_inj {α : Type} {l : List α} (hl : l.Nodup) {i i' : Nat} {a : α}
    (h : l[i]? = some a) (h' : l[i']? = some a) : i = i' := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hi', e'⟩ := List.getElem?_eq_some_iff.mp h'
  exact (hl.getElem_inj (hi := hi) (hj := hi')).mp (e.trans e'.symm)

/-! ## `sum_tasks` and the thread count -/

/-- **`sum_tasks` is deterministic** (`gkr.rs:38`): every tiling of its `tasks` combines the
workers' sums to the serial branch's `(0..tasks).map(f).fold(ZERO, add4)`. -/
theorem sumTasks_deterministic (h : CommOp op e) (f : Nat → β) {T tasks : Nat}
    {cs π : List Claim} (ht : Tiles T 0 tasks cs) (hr : Reorder cs π) :
    combine op e T (runClaims (reduceClaim op f) π fun _ ↦ e) =
      fold op e ((List.range tasks).map f) :=
  reduce_deterministic h f ht hr

/-- `window_rows` (`gkr.rs:28`): `⌈total / (16 · threads)⌉` rows, clamped to `[64, 1024]`. -/
def windowRows (threads total : Nat) : Nat :=
  min (max ((total + 16 * threads - 1) / (16 * threads)) 64) 1024

theorem windowRows_pos (threads total : Nat) : 0 < windowRows threads total := by
  unfold windowRows
  omega

/-- Window `t`'s value: the fold of the values of its pairs `[t · w, min ((t + 1) · w) n)`. -/
def windowSum (op : β → β → β) (e : β) (w n : Nat) (f : Nat → β) (t : Nat) : β :=
  fold op e ((List.range' (chunkLo w t) (chunkHi w n t - chunkLo w t)).map f)

theorem fold_windows_prefix (h : CommOp op e) (f : Nat → β) (w n : Nat) :
    ∀ k, fold op e ((List.range k).map (windowSum op e w n f)) =
      fold op e ((List.range (min (k * w) n)).map f)
  | 0 => by simp [fold]
  | k + 1 => by
    have hsingle : ∀ a x, fold op a [x] = op a x := fun _ _ ↦ rfl
    have e1 : (k + 1) * w = k * w + w := Nat.succ_mul k w
    rw [List.range_succ, List.map_append, fold_append, fold_windows_prefix h f w n k,
      List.map_cons, List.map_nil, hsingle]
    simp only [windowSum, chunkLo, chunkHi, e1]
    by_cases hk : k * w ≤ n
    · have hsplit := List.range'_append (s := 0) (m := k * w)
        (n := min (k * w + w) n - k * w) (step := 1)
      rw [Nat.zero_add, Nat.one_mul,
        show k * w + (min (k * w + w) n - k * w) = min (k * w + w) n by omega] at hsplit
      rw [Nat.min_eq_left hk, List.range_eq_range', List.range_eq_range', ← hsplit,
        List.map_append, fold_append, fold_eq h (fold op e _)]
    · rw [show min (k * w + w) n - k * w = 0 by omega, show min (k * w) n = n by omega,
        show min (k * w + w) n = n by omega]
      simp only [List.range'_zero, List.map_nil]
      rw [show fold op e [] = e from rfl, h.comm, h.e_op]

/-- **The windows' sums are the sum over every pair**, whatever the width `w > 0`: so a reduction
over windows of `window_rows` rows does not depend on the thread count. -/
theorem fold_windows (h : CommOp op e) (f : Nat → β) {w : Nat} (hw : 0 < w) (n : Nat) :
    fold op e ((List.range ((n + w - 1) / w)).map (windowSum op e w n f)) =
      fold op e ((List.range n).map f) := by
  rw [fold_windows_prefix h f w n]
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw
  rw [Nat.mul_comm, show min (w * ((n + w - 1) / w)) n = n by
    generalize w * ((n + w - 1) / w) = x at *
    omega]

/-- **`round_message_scalar` is deterministic and does not depend on the thread count**
(`gkr.rs:355`): its windows of `window_rows threads full_pairs` pairs, each the sum of its pairs'
terms `pair p` (the `eq`-weighted summand, zero on the identity's runs), combine to the sum over
every pair, whatever the tiling, the workers, the order and the thread count. -/
theorem roundMessageScalar_deterministic (h : CommOp op e) (pair : Nat → β)
    (threads fullPairs : Nat) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((fullPairs + windowRows threads fullPairs - 1) /
      windowRows threads fullPairs) cs) (hr : Reorder cs π) :
    combine op e T (runClaims (reduceClaim op
        (windowSum op e (windowRows threads fullPairs) fullPairs pair)) π fun _ ↦ e) =
      fold op e ((List.range fullPairs).map pair) := by
  rw [sumTasks_deterministic h _ ht hr, fold_windows h pair (windowRows_pos threads fullPairs)]

/-! ## `gkr`: chunks written in place -/

/-- Entry `i` of `next_level`'s output: the product of the four-tuple `current[4i..4i+4]`, as
`mul2([c0, c2], [c1, c3])` and the product of the two. -/
def nextLevelEntry {F : Type} (mul : F → F → F) (current : Nat → F) (i : Nat) : F :=
  mul (mul (current (4 * i)) (current (4 * i + 1))) (mul (current (4 * i + 2)) (current (4 * i + 3)))

/-- **`next_level` is deterministic** (`gkr.rs:82`): every tiling of its chunks of `ROWS = 512`
entries writes entry `i < full_rows` as `nextLevelEntry`. -/
theorem nextLevel_deterministic {F : Type} (mul : F → F → F) (current : Nat → F) {fullRows T : Nat}
    {cs π : List Claim} (ht : Tiles T 0 ((fullRows + 512 - 1) / 512) cs) (hr : Reorder cs π)
    (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo 512) (chunkHi 512 fullRows)
        (fun i _ ↦ nextLevelEntry mul current i))) π v =
      fun i ↦ if i < fullRows then nextLevelEntry mul current i else v i :=
  chunks_deterministic (by decide) _ ht hr v

/-- Entry `j` of a folded layer: child `j % 4` of row `j / 4` (`row r c`, the identity on the
identity's runs). -/
def foldEntry {F : Type} (row : Nat → Nat → F) (j : Nat) : F := row (j / 4) (j % 4)

/-- The entry that `fold_scalar`'s chunk `index` writes at its row `r` and child `c` is
`foldEntry` at its index in the output: the chunk's first row is `index · rows`. -/
theorem foldEntry_at {F : Type} (row : Nat → Nat → F) {rows index r c : Nat} (hc : c < 4) :
    foldEntry row (index * (4 * rows) + 4 * r + c) = row (index * rows + r) c := by
  have e : index * (4 * rows) + 4 * r + c = c + 4 * (index * rows + r) := by
    rw [Nat.mul_left_comm]; omega
  simp only [foldEntry, e, Nat.add_mul_div_left _ _ (by decide : 0 < 4),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, Nat.zero_add]

/-- **`fold_scalar` is deterministic** (`gkr.rs:418`): its chunks of `4 · window_rows threads
full_rows` entries depend on the thread count, but every tiling of them, for every thread count,
writes entry `j < 4 · full_rows` as `foldEntry`. -/
theorem foldScalar_deterministic {F : Type} (row : Nat → Nat → F) (threads fullRows : Nat)
    {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((4 * fullRows + 4 * windowRows threads fullRows - 1) /
      (4 * windowRows threads fullRows)) cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo (4 * windowRows threads fullRows))
        (chunkHi (4 * windowRows threads fullRows) (4 * fullRows)) (fun j _ ↦ foldEntry row j))) π v =
      fun j ↦ if j < 4 * fullRows then foldEntry row j else v j :=
  chunks_deterministic (by have := windowRows_pos threads fullRows; omega) _ ht hr v

/-! ## `gkr`: reductions that write their own rows -/

/-- `fold_and_message_scalar`'s task `index` (`gkr.rs:451`) writes the entries from `8 · first`,
`4 · (end_row - 2 · first)` of them, with `first = 16 · index`, `end = min (first + 16) pairs`,
`end_row = min (2 · end) rows` and `pairs = ⌈rows / 2⌉`: for each of its `⌈pairs / 16⌉` tasks,
chunk `index` of `128` entries among `4 · rows`. -/
theorem famsRange {rows index : Nat} (h : index < ((rows + 1) / 2 + 15) / 16) :
    8 * (16 * index) = chunkLo 128 index ∧
      8 * (16 * index) + 4 * (min (2 * min (16 * index + 16) ((rows + 1) / 2)) rows -
        2 * (16 * index)) = chunkHi 128 (4 * rows) index := by
  simp only [chunkLo, chunkHi]
  omega

/-- `fold_and_message_scalar`'s `⌈⌈rows / 2⌉ / 16⌉` tasks are the chunks of `128` entries among
`4 · rows`. -/
theorem famsTasks (rows : Nat) : ((rows + 1) / 2 + 15) / 16 = (4 * rows + 128 - 1) / 128 := by
  omega

/-- **`fold_and_message_scalar` is deterministic** (`gkr.rs:492`): its `⌈⌈rows / 2⌉ / 16⌉` tasks
write every entry below `4 · rows` as `foldEntry` and combine their messages by XOR to the fold of
every task's message, whatever the tiling, the workers and the order. -/
theorem famsScalar_deterministic {F : Type} (h : CommOp op e) (row : Nat → Nat → F)
    (value : Nat → β) {rows T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (((rows + 1) / 2 + 15) / 16) cs) (hr : Reorder cs π) (v : Nat → F) :
    let out := runClaims (pairEff (loopEff (mapRange (chunkLo 128) (chunkHi 128 (4 * rows))
      (fun j _ ↦ foldEntry row j))) (reduceClaim op value)) π (v, fun _ ↦ e)
    out.1 = (fun j ↦ if j < 4 * rows then foldEntry row j else v j) ∧
      combine op e T out.2 = fold op e ((List.range (((rows + 1) / 2 + 15) / 16)).map value) := by
  simp only [runClaims_pairEff]
  have ht' : Tiles T 0 ((4 * rows + 128 - 1) / 128) cs := famsTasks rows ▸ ht
  exact ⟨chunks_deterministic (by decide) _ ht' hr v, reduce_deterministic h value ht hr⟩

/-- `vertical::fold`'s tasks (`gkr.rs:744`): for each of the three trees `t` in order, a task per
`TASK = 32` of its `n_out t` output groups, `(t, first)`. -/
def vfoldTasks (nOut : Nat → Nat) : List (Nat × Nat) :=
  (List.range 3).flatMap fun t ↦ (List.range ((nOut t + 31) / 32)).map fun k ↦ (t, 32 * k)

/-- Task `i` of `vertical::fold` owns tree `t`'s groups `[first, min (first + 32) (n_out t))`. -/
def vfoldOwn (nOut : Nat → Nat) (i : Nat) (j : Nat × Nat) : Bool :=
  (vfoldTasks nOut)[i]?.any fun p ↦
    p.1 == j.1 && decide (p.2 ≤ j.2 ∧ j.2 < min (p.2 + 32) (nOut p.1))

theorem vfoldTasks_mem {nOut : Nat → Nat} {t f : Nat} :
    (t, f) ∈ vfoldTasks nOut ↔ t < 3 ∧ ∃ k, k < (nOut t + 31) / 32 ∧ f = 32 * k := by
  simp only [vfoldTasks, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t', ht', k, hk, rfl, rfl⟩
    exact ⟨ht', k, hk, rfl⟩
  · rintro ⟨ht, k, hk, rfl⟩
    exact ⟨t, ht, k, hk, rfl, rfl⟩

theorem vfoldTasks_nodup (nOut : Nat → Nat) : (vfoldTasks nOut).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun t _ ↦ ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun hk e ↦ by
      simp only [Prod.mk.injEq] at e
      omega)
  · refine List.pairwise_lt_range.imp fun ht x hx y hy e ↦ ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨k, -, rfl⟩ := hx
    obtain ⟨k', -, rfl⟩ := hy
    simp only [Prod.mk.injEq] at e
    omega

theorem vfoldOwn_iff {nOut : Nat → Nat} {i : Nat} {j : Nat × Nat} :
    vfoldOwn nOut i j = true ↔ ∃ f, (vfoldTasks nOut)[i]? = some (j.1, f) ∧
      f ≤ j.2 ∧ j.2 < min (f + 32) (nOut j.1) := by
  unfold vfoldOwn
  cases hi : (vfoldTasks nOut)[i]? with
  | none => simp
  | some p =>
    obtain ⟨t, f⟩ := p
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨f, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨f', ⟨rfl, rfl⟩, h⟩
      exact ⟨rfl, h⟩

theorem vfoldOwn_disjoint (nOut : Nat → Nat) : OwnDisjoint (vfoldOwn nOut) := by
  intro i i' hii j h h'
  obtain ⟨f, hi, h1, h2⟩ := vfoldOwn_iff.mp h
  obtain ⟨f', hi', h1', h2'⟩ := vfoldOwn_iff.mp h'
  obtain ⟨-, k, -, rfl⟩ := vfoldTasks_mem.mp (List.mem_of_getElem? hi)
  obtain ⟨-, k', -, rfl⟩ := vfoldTasks_mem.mp (List.mem_of_getElem? hi')
  have hk : k = k' := by omega
  subst hk
  exact hii (getElem?_inj (vfoldTasks_nodup nOut) hi hi')

/-- The tasks of `vertical::fold` own exactly the groups below `n_out t` of the three trees. -/
theorem vfold_covered (nOut : Nat → Nat) (j : Nat × Nat) :
    (∃ i, i < (vfoldTasks nOut).length ∧ vfoldOwn nOut i j = true) ↔ j.1 < 3 ∧ j.2 < nOut j.1 := by
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨f, hf, -, h2⟩ := vfoldOwn_iff.mp h
    exact ⟨(vfoldTasks_mem.mp (List.mem_of_getElem? hf)).1, by omega⟩
  · rintro ⟨ht, hg⟩
    have hm : (j.1, 32 * (j.2 / 32)) ∈ vfoldTasks nOut :=
      vfoldTasks_mem.mpr ⟨ht, j.2 / 32, by omega, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨i, (List.getElem?_eq_some_iff.mp hi).1, vfoldOwn_iff.mpr ⟨_, hi, by omega, by omega⟩⟩

/-- **`vertical::fold` is deterministic** (`gkr.rs:772`): its tasks update every group `(t, g)`
below `n_out t` of the three trees' outputs by `g` (Rust's: the folded pairs, or the group left
alone where the identity's runs cover it) and combine their messages by XOR to the fold of every
task's messages, whatever the tiling, the workers and the order. -/
theorem verticalFold_deterministic {G : Type} (h : CommOp op e) (nOut : Nat → Nat)
    (g : Nat × Nat → G → G) (value : Nat → β) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (vfoldTasks nOut).length cs) (hr : Reorder cs π) (v : Nat × Nat → G) :
    let out := runClaims (pairEff (loopEff (mapOwn (vfoldOwn nOut) g)) (reduceClaim op value)) π
      (v, fun _ ↦ e)
    out.1 = (fun j ↦ if j.1 < 3 ∧ j.2 < nOut j.1 then g j (v j) else v j) ∧
      combine op e T out.2 = fold op e ((List.range (vfoldTasks nOut).length).map value) := by
  simp only [runClaims_pairEff]
  refine ⟨?_, reduce_deterministic h value ht hr⟩
  rw [mapOwn_deterministic g (vfoldOwn_disjoint nOut) ht hr]
  funext j
  by_cases hj : j.1 < 3 ∧ j.2 < nOut j.1
  · rw [ite_eq_left hj, ite_eq_left ((vfold_covered nOut j).mpr hj)]
  · rw [ite_eq_right hj, ite_eq_right (fun h' ↦ hj ((vfold_covered nOut j).mp h'))]

/-! ## `leaf::build_leaves` -/

/-- `build_leaves`' tasks (`leaf.rs:417`): for each group `g < G` of blocks of one shape, in order,
a task per run of `rows g` of the blocks' `height g` rows, `(g, z)` with `z` the run's first row. -/
def leafTasks (G : Nat) (height rows : Nat → Nat) : List (Nat × Nat) :=
  (List.range G).flatMap fun g ↦
    (List.range ((height g + rows g - 1) / rows g)).map fun k ↦ (g, rows g * k)

/-- Task `i` of `build_leaves` owns, at level `ℓ < 3` (the leaves, `fours`, `sixteens`), the entries
`k` of side `s` whose first leaf `k · 4^ℓ` is in its run of rows of one of its group's blocks
`(side, offset)`. -/
def leafOwn (G : Nat) (height rows : Nat → Nat) (blocks : Nat → List (Nat × Nat)) (i : Nat)
    (j : Nat × Nat × Nat) : Bool :=
  (leafTasks G height rows)[i]?.any fun p ↦ decide (j.1 < 3) && (blocks p.1).any fun b ↦
    b.1 == j.2.1 && decide (b.2 + p.2 ≤ j.2.2 * 4 ^ j.1 ∧ j.2.2 * 4 ^ j.1 < b.2 + p.2 + rows p.1)

/-- The blocks tile their side's leaves (`verifier::stack_offsets`, asserted at `leaf.rs:364`): two
different blocks `(side, offset)` of one side, of groups `g` and `g'`, are apart. -/
def BlocksApart (blocks : Nat → List (Nat × Nat)) (height : Nat → Nat) : Prop :=
  ∀ g g' b b', b ∈ blocks g → b' ∈ blocks g' → (g, b) ≠ (g', b') → b.1 = b'.1 →
    b.2 + height g ≤ b'.2 ∨ b'.2 + height g' ≤ b.2

theorem leafTasks_mem {G : Nat} {height rows : Nat → Nat} {g z : Nat} :
    (g, z) ∈ leafTasks G height rows ↔
      g < G ∧ ∃ k, k < (height g + rows g - 1) / rows g ∧ z = rows g * k := by
  simp only [leafTasks, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨g', hg', k, hk, rfl, rfl⟩
    exact ⟨hg', k, hk, rfl⟩
  · rintro ⟨hg, k, hk, rfl⟩
    exact ⟨g, hg, k, hk, rfl, rfl⟩

theorem leafTasks_nodup (G : Nat) (height rows : Nat → Nat) : (leafTasks G height rows).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun g _ ↦ ?_, ?_⟩
  · by_cases hr : rows g = 0
    · simp [hr]
    · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun hk e ↦ by
        simp only [Prod.mk.injEq] at e
        have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) e.2
        omega)
  · refine List.pairwise_lt_range.imp fun hg x hx y hy e ↦ ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨k, -, rfl⟩ := hx
    obtain ⟨k', -, rfl⟩ := hy
    simp only [Prod.mk.injEq] at e
    omega

/-- A task's run of rows stays inside its blocks, when `rows g` divides `height g` (both powers of
two, `rows g ≤ height g`, `leaf.rs:424`). -/
theorem leafTasks_le {G : Nat} {height rows : Nat → Nat} (hdiv : ∀ g, rows g ∣ height g)
    {g z : Nat} (h : (g, z) ∈ leafTasks G height rows) : z + rows g ≤ height g := by
  obtain ⟨-, k, hk, rfl⟩ := leafTasks_mem.mp h
  obtain ⟨m, hm⟩ := hdiv g
  by_cases hr : rows g = 0
  · simp [hr] at hk
  · have hr0 : 0 < rows g := Nat.pos_of_ne_zero hr
    have hq : (height g + rows g - 1) / rows g = m := by
      apply Nat.div_eq_of_lt_le
      · rw [hm, Nat.mul_comm]; omega
      · rw [hm, Nat.succ_mul, Nat.mul_comm]; omega
    have := Nat.mul_le_mul_left (rows g) (Nat.succ_le_of_lt (hq ▸ hk))
    rw [Nat.mul_succ, ← hm] at this
    exact this

theorem leafOwn_iff {G : Nat} {height rows : Nat → Nat} {blocks : Nat → List (Nat × Nat)} {i : Nat}
    {j : Nat × Nat × Nat} :
    leafOwn G height rows blocks i j = true ↔ ∃ g z, (leafTasks G height rows)[i]? = some (g, z) ∧
      j.1 < 3 ∧ ∃ b ∈ blocks g, b.1 = j.2.1 ∧ b.2 + z ≤ j.2.2 * 4 ^ j.1 ∧
        j.2.2 * 4 ^ j.1 < b.2 + z + rows g := by
  unfold leafOwn
  cases hi : (leafTasks G height rows)[i]? with
  | none => simp
  | some p =>
    obtain ⟨g, z⟩ := p
    simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, h⟩
      exact ⟨g, z, ⟨rfl, rfl⟩, hl, h⟩
    · rintro ⟨g', z', ⟨rfl, rfl⟩, hl, h⟩
      exact ⟨hl, h⟩

/-- `build_leaves`' tasks own disjoint entries: two tasks of one group run apart rows of the same
blocks, and different blocks are apart. -/
theorem leafOwn_disjoint {G : Nat} {height rows : Nat → Nat} {blocks : Nat → List (Nat × Nat)}
    (hdiv : ∀ g, rows g ∣ height g) (hb : BlocksApart blocks height) :
    OwnDisjoint (leafOwn G height rows blocks) := by
  intro i i' hii j h h'
  obtain ⟨g, z, hi, -, b, hbm, hs, hlo, hhi⟩ := leafOwn_iff.mp h
  obtain ⟨g', z', hi', -, b', hbm', hs', hlo', hhi'⟩ := leafOwn_iff.mp h'
  have hz := leafTasks_le hdiv (List.mem_of_getElem? hi)
  have hz' := leafTasks_le hdiv (List.mem_of_getElem? hi')
  by_cases e : (g, b) = (g', b')
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨-, k, -, rfl⟩ := leafTasks_mem.mp (List.mem_of_getElem? hi)
    obtain ⟨-, k', -, rfl⟩ := leafTasks_mem.mp (List.mem_of_getElem? hi')
    have hk : k ≠ k' := fun hk ↦ hii (getElem?_inj (leafTasks_nodup G height rows) hi (hk ▸ hi'))
    rcases Nat.lt_or_gt_of_ne hk with hk | hk
    · have := Nat.mul_le_mul_left (rows g) (Nat.succ_le_of_lt hk)
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left (rows g) (Nat.succ_le_of_lt hk)
      rw [Nat.mul_succ] at this
      omega
  · rcases hb g g' b b' hbm hbm' e (hs.trans hs'.symm) with hsep | hsep <;> omega

/-- Level `ℓ`'s slice of a run (`leaf.rs:457`): with the run's first leaf `a = offset + z0` and its
length `len` multiples of `d = 4^ℓ` (`16` divides both), the entries whose first leaf is in the run
are the slice `[a / d, a / d + len / d)` that the task writes. -/
theorem leafSlice {d a len k : Nat} (hd : 0 < d) (ha : d ∣ a) (hl : d ∣ len) :
    (a ≤ k * d ∧ k * d < a + len) ↔ (a / d ≤ k ∧ k < a / d + len / d) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hl
  rw [Nat.mul_div_cancel_left x hd, Nat.mul_div_cancel_left y hd, ← Nat.mul_add, Nat.mul_comm k d,
    Nat.mul_le_mul_left_iff hd, Nat.mul_lt_mul_left hd]

/-- **`build_leaves` is deterministic** (`leaf.rs:430`): every tiling of its tasks, in every order
that keeps each worker's claims in order, updates each entry that a task owns by `leaf` (Rust's:
the block's leaf, or the product of its four- or sixteen-tuple) and leaves the others. -/
theorem buildLeaves_deterministic {F : Type} {G : Nat} {height rows : Nat → Nat}
    {blocks : Nat → List (Nat × Nat)} (hdiv : ∀ g, rows g ∣ height g)
    (hb : BlocksApart blocks height) (leaf : Nat × Nat × Nat → F → F) {T : Nat}
    {cs π : List Claim} (ht : Tiles T 0 (leafTasks G height rows).length cs) (hr : Reorder cs π)
    (v : Nat × Nat × Nat → F) :
    runClaims (loopEff (mapOwn (leafOwn G height rows blocks) leaf)) π v =
      fun j ↦ if ∃ i, i < (leafTasks G height rows).length ∧
        leafOwn G height rows blocks i j = true then leaf j (v j) else v j :=
  mapOwn_deterministic leaf (leafOwn_disjoint hdiv hb) ht hr v

/-! ## `table_sumcheck` -/

/-- A table's state's width (`Form::width`): `lin`, then `left_g` and `right_g` per group. -/
def formWidth (groups : Nat) : Nat := 1 + 2 * groups

/-- **A reduction over two buffers' chunks that it writes is deterministic**
(`map_reduce_chunks_mut` over two buffers of `len` entries in chunks of `w > 0`): task `t` updates
chunk `t` of each buffer in place, by `fl` and `fh`, and folds its value into its worker's
accumulator, its scratch `scr` not entering the value. Every tiling writes every entry below `len`
of both buffers and combines the accumulators to the fold of every task's value. -/
theorem chunkPairReduce_deterministic {X S : Type} (h : CommOp op e) {w len : Nat} (hw : 0 < w)
    (fl fh : Nat → X → X) (value : Nat → β) (scr : Nat → S → S) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + w - 1) / w) cs) (hr : Reorder cs π) (lo hi : Nat → X)
    (s0 : Nat → S) :
    let out := runClaims (pairEff (pairEff (loopEff (mapRange (chunkLo w) (chunkHi w len) fl))
      (loopEff (mapRange (chunkLo w) (chunkHi w len) fh))) (reduceStateClaim op value scr)) π
      ((lo, hi), fun k ↦ (s0 k, e))
    out.1.1 = (fun j ↦ if j < len then fl j (lo j) else lo j) ∧
      out.1.2 = (fun j ↦ if j < len then fh j (hi j) else hi j) ∧
      combine op e T (fun k ↦ (out.2 k).2) = fold op e ((List.range ((len + w - 1) / w)).map value) := by
  simp only [runClaims_pairEff]
  exact ⟨chunks_deterministic hw fl ht hr lo, chunks_deterministic hw fh ht hr hi,
    reduceState_deterministic h value scr ht hr s0⟩

/-- **`expand` is deterministic** (`table_sumcheck.rs:214`): its chunks of `TASK_BLOCKS = 16`
blocks of `width` entries write every entry of both halves' `blocks · width` (`entries` at the
loaded rows) and combine their message terms by XOR, whatever the tiling. The scratch is the
worker's buffer of loaded columns, which a task reads only at the columns of `form.used` that it
loaded for its own rows. -/
theorem tableExpand_deterministic {X S : Type} (h : CommOp op e) (groups blocks : Nat)
    (fl fh : Nat → X → X) (value : Nat → β) (scr : Nat → S → S) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((blocks * formWidth groups + 16 * formWidth groups - 1) /
      (16 * formWidth groups)) cs) (hr : Reorder cs π) (lo hi : Nat → X) (s0 : Nat → S) :
    let out := runClaims (pairEff (pairEff
      (loopEff (mapRange (chunkLo (16 * formWidth groups))
        (chunkHi (16 * formWidth groups) (blocks * formWidth groups)) fl))
      (loopEff (mapRange (chunkLo (16 * formWidth groups))
        (chunkHi (16 * formWidth groups) (blocks * formWidth groups)) fh)))
      (reduceStateClaim op value scr)) π ((lo, hi), fun k ↦ (s0 k, e))
    out.1.1 = (fun j ↦ if j < blocks * formWidth groups then fl j (lo j) else lo j) ∧
      out.1.2 = (fun j ↦ if j < blocks * formWidth groups then fh j (hi j) else hi j) ∧
      combine op e T (fun k ↦ (out.2 k).2) =
        fold op e ((List.range ((blocks * formWidth groups + 16 * formWidth groups - 1) /
          (16 * formWidth groups))).map value) :=
  chunkPairReduce_deterministic h (by unfold formWidth; omega) fl fh value scr ht hr lo hi s0

/-- **`fold_and_message` is deterministic** (`table_sumcheck.rs:295`): its chunks of
`FOLD_BLOCKS = 32` blocks of `width` entries fold the lower quarters in place against the upper
ones (`fl j x = x + (x + q2[j]) · r`, `fh` likewise with `q3`, which no task writes) and combine
their message terms by XOR, whatever the tiling. -/
theorem tableFold_deterministic {X : Type} (h : CommOp op e) (groups blocks : Nat)
    (fl fh : Nat → X → X) (value : Nat → β) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((blocks * formWidth groups + 32 * formWidth groups - 1) /
      (32 * formWidth groups)) cs) (hr : Reorder cs π) (lo hi : Nat → X) :
    let out := runClaims (pairEff (pairEff
      (loopEff (mapRange (chunkLo (32 * formWidth groups))
        (chunkHi (32 * formWidth groups) (blocks * formWidth groups)) fl))
      (loopEff (mapRange (chunkLo (32 * formWidth groups))
        (chunkHi (32 * formWidth groups) (blocks * formWidth groups)) fh)))
      (reduceStateClaim op value (fun _ (s : Unit) ↦ s))) π ((lo, hi), fun _ ↦ ((), e))
    out.1.1 = (fun j ↦ if j < blocks * formWidth groups then fl j (lo j) else lo j) ∧
      out.1.2 = (fun j ↦ if j < blocks * formWidth groups then fh j (hi j) else hi j) ∧
      combine op e T (fun k ↦ (out.2 k).2) =
        fold op e ((List.range ((blocks * formWidth groups + 32 * formWidth groups - 1) /
          (32 * formWidth groups))).map value) :=
  chunkPairReduce_deterministic h (by unfold formWidth; omega) fl fh value _ ht hr lo hi
    (fun _ ↦ ())

/-- **The tables' evaluations are deterministic** (`table_sumcheck.rs:450`): `map_collect` writes
column `c`'s evaluation at the table's point into slot `c`, for every column. -/
theorem tableEvals_deterministic {F : Type} (eval : Nat → F) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange id (· + 1) (fun c _ ↦ eval c))) π v =
      fun c ↦ if c < n then eval c else v c :=
  slots_deterministic _ ht hr v

end

end ProverAsm.Runtime
