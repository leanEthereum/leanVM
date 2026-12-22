module

public import ProverAsm.Model.Merkle.Leaf

/-!
# The Merkle tree builder, as the Rust builds

`MerkleBuilder` (`crates/prover/pcs/src/merkle.rs`): a tree of `num_leaves` leaves, its nodes
stored from level `cut` up (`Nodes`, flat: level `j` from `CutTree::start(num_leaves, j)`), filled
one aligned block of leaves at a time, from any thread, in any order. `absorb(first, rows)` hashes
the block's leaves (`LeafHasher`), climbs its groups to the cut in a scratch when the tree is cut
(`cut = 4` from `2^12` leaves), and calls `complete`, which climbs the block's nodes while every
level fills whole batches of `lanes` hashes, then counts them into their unit of `UNIT` nodes
(`Progress::arrive`); the unit's last arrival climbs the unit, and so on to the root. A whole
level climbs straight to the root. `finish` asserts every leaf absorbed and reads the nodes.

The model keeps the nodes by level and index, `none` while unwritten (`MaybeUninit`), and the
scratch's levels below the cut in the same store, which `finish` does not read. A climb writes
parent `q` from children `2q` and `2q + 1`, the pairs `hash_many_from_state_uninit` takes from a
slice that starts at an even node (the Rust aligns every block and unit), and a parent of an
unwritten child is unwritten (the Rust reads only written nodes, which is `assume_init`'s
obligation, not the model's).

`Good st`: every written node is the specification's (`specNode`). Every step keeps it
(`good_absorb`), in any order of blocks, so `finish_eq` proves the nodes `finish` returns, when it
returns, `buildTreeM`'s, and `finish_root` its root.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Prover

variable (π : KeccakState → KeccakState)

/-! ## The specification's nodes -/

/-- `hash_pair`: Keccak-256 of two digests' bytes. -/
def hashPair (l r : Digest256) : Digest256 :=
  Id.run (keccak256With (m := Id) π (digestBytes l ++ digestBytes r))

/-- The specification's node `i` of level `j` of the tree of `word`: the leaf digest at level `0`,
the hash of nodes `2i` and `2i + 1` above. -/
def specNode (word : Word) : Nat → Nat → Digest256
  | 0, i => Id.run (keccak256With (m := Id) π ((word i).flatMap K.toBytes))
  | j + 1, i => hashPair π (specNode word j (2 * i)) (specNode word j (2 * i + 1))

theorem levelsM_getD (word : Word) :
    ∀ (k j0 : Nat) (level : Array Digest256), level.size = 2 ^ k →
      (∀ i < 2 ^ k, level.getD i default = specNode π word j0 i) →
      ∀ m ≤ k, ∀ i < 2 ^ (k - m),
        ((Id.run (levelsM (m := Id) π k level)).getD m #[]).getD i default = specNode π word (j0 + m) i
  | 0, j0, level, _, hl, m, hm, i, hi => by
    have : m = 0 := by omega
    subst this
    exact hl i hi
  | k + 1, j0, level, hs, hl, m, hm, i, hi => by
    have hrun : Id.run (levelsM (m := Id) π (k + 1) level) =
        level :: Id.run (levelsM (m := Id) π k (Id.run (parentsM (m := Id) π level (2 ^ k)))) := rfl
    rw [hrun]
    cases m with
    | zero => exact hl i hi
    | succ m =>
      rw [List.getD_cons_succ, show j0 + (m + 1) = (j0 + 1) + m by omega]
      have hp : Id.run (parentsM (m := Id) π level (2 ^ k)) = (Array.range (2 ^ k)).map fun j ↦
          hashPair π (level.getD (2 * j) default) (level.getD (2 * j + 1) default) :=
        Array.idRun_mapM
      apply levelsM_getD word k (j0 + 1) _ (by rw [hp]; simp) _ m (by omega) i
        (by rwa [show k + 1 - (m + 1) = k - m by omega] at hi)
      intro q hq
      rw [hp, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
      have h1 : 2 * q < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have h2 : 2 * q + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      simp only [hq, ↓reduceIte, Option.map_some, Option.getD_some]
      rw [hl _ h1, hl _ h2]
      rfl

/-- **The specification's tree is `specNode`**, level by level. -/
theorem buildTreeM_node (height : Nat) (word : Word) (j i : Nat) (hj : j ≤ height)
    (hi : i < 2 ^ (height - j)) :
    ((Id.run (buildTreeM (m := Id) π height word)).levels.getD j #[]).getD i default =
      specNode π word j i := by
  have hleaves : Id.run (leafDigestsM (m := Id) π height word) =
      (Array.range (2 ^ height)).map fun i ↦ specNode π word 0 i := Array.idRun_mapM
  show ((Id.run (levelsM (m := Id) π height (Id.run (leafDigestsM (m := Id) π height word)))).toArray.getD
    j #[]).getD i default = _
  have htl : ∀ (l : List (Array Digest256)) (j : Nat), l.toArray.getD j #[] = l.getD j #[] := by
    intro l j; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [htl, hleaves]
  rw [levelsM_getD π word height 0 _ (by simp) (fun q hq ↦ by
    simp [Array.getD_eq_getD_getElem?, hq]) j hj i hi, Nat.zero_add]

/-- **The specification's root is `specNode` at the top.** -/
theorem buildTreeM_root (height : Nat) (word : Word) :
    (Id.run (buildTreeM (m := Id) π height word)).root = specNode π word height 0 :=
  buildTreeM_node π height word height 0 (Nat.le_refl _) (by simp)

/-! ## The builder -/

/-- `UNIT`: the nodes one climb takes at most. -/
abbrev unitNodes : Nat := 2 ^ 10

/-- `CUT`: the levels a large tree keeps nothing below. -/
abbrev cutLevels : Nat := 4

/-- `CUT_FROM`: trees of this many leaves or more are cut. -/
abbrev cutFrom : Nat := 2 ^ 12

/-- `SCRATCH_LEAVES`: the leaves a block climbs to the cut at a time. -/
abbrev scratchLeaves : Nat := 256

/-- `MerkleBuilder`: the leaves, the cut, the leaf hasher, the batch width of the batched hash
(`lanes()`), the nodes (`none` while unwritten) and the units' counts of arrived nodes. -/
structure Builder where
  numLeaves : Nat
  cut : Nat
  leaves : LeafHasher
  lanes : Nat
  nodes : Nat → Nat → Option Digest256
  units : Nat → Nat → Nat

/-- `CutTree::start(num_leaves, level)`: level `level`'s first node in the flat tree. -/
def flatStart (numLeaves level : Nat) : Nat := 2 * numLeaves - ((2 * numLeaves) >>> level)

/-- `MerkleBuilder::new(num_leaves, row_words, data_words, leaf_words)`, `lanes` the batch width. -/
def Builder.new (numLeaves rowWords dataWords leafWords lanes : Nat) : Builder :=
  ⟨numLeaves, if numLeaves ≥ cutFrom then cutLevels else 0,
    LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords), lanes, fun _ _ ↦ none, fun _ _ ↦ 0⟩

namespace Builder

/-- `Nodes::width(level)`. -/
def width (st : Builder) (level : Nat) : Nat := st.numLeaves >>> level

/-- The store with node `q` of level `j` set to `v`. -/
def setNode (st : Builder) (j q : Nat) (v : Option Digest256) : Builder :=
  { st with nodes := fun j' q' ↦ if j' = j ∧ q' = q then v else st.nodes j' q' }

/-- One level of a climb: the `n / 2` parents of the `n` nodes of level `j` from `first`, each the
hash of its two children. -/
def climbLevel (st : Builder) (j first n : Nat) : Builder :=
  (List.range (n / 2)).foldl (fun st t ↦
    let q := first / 2 + t
    st.setNode (j + 1) q (do
      let l ← st.nodes j (2 * q)
      let r ← st.nodes j (2 * q + 1)
      pure (hashPair π l r))) st

/-- `Nodes::climb(level, first, n, height)`. -/
def climb (st : Builder) : Nat → Nat → Nat → Nat → Builder
  | _, _, _, 0 => st
  | level, first, n, height + 1 => climb (st.climbLevel π level first n) (level + 1) (first / 2) (n / 2) height

/-- `complete(level, first, n)`: a whole level climbs to the root; else the nodes climb while
every level fills whole batches, then arrive at their unit, whose last arrival climbs it in turn.
`fuel` bounds the recursion, which goes up a level each time. -/
def complete : Nat → Builder → Nat → Nat → Nat → Builder
  | 0, st, _, _, _ => st
  | fuel + 1, st, level, first, n =>
    if n = st.width level then st.climb π level 0 n (Nat.log2 n)
    else
      let height := Nat.log2 (max (n / st.lanes) 1)
      let st := st.climb π level first n height
      let level := level + height
      let first := first >>> height
      let n := n >>> height
      let unit := min unitNodes (st.width level)
      let count := st.units level (first / unit) + n
      let st := { st with units := fun l u ↦ if l = level ∧ u = first / unit then count else st.units l u }
      if count = unit then complete fuel st level (first - first % unit) unit else st

/-- **`complete(level, first, n)` is safe**: every group it climbs is written (the Rust's `assume_init` of the
children, `complete`'s safety contract; the machine code hashes each parent from its children's bytes whether or
not the model has them), and the counts it adds into stay below `2^64` (`Progress::arrive`'s `fetch_add` does not
wrap), for the group and, on the unit's last arrival, for the unit's own `complete`. -/
def CompleteOk : Nat → Builder → Nat → Nat → Nat → Prop
  | 0, _, _, _, _ => True
  | fuel + 1, st, level, first, n =>
    (∀ i, first ≤ i → i < first + n → (st.nodes level i).isSome) ∧
    if n = st.width level then True
    else
      let height := Nat.log2 (max (n / st.lanes) 1)
      let st := st.climb π level first n height
      let level := level + height
      let first := first >>> height
      let n := n >>> height
      let unit := min unitNodes (st.width level)
      let count := st.units level (first / unit) + n
      let st := { st with units := fun l u ↦ if l = level ∧ u = first / unit then count else st.units l u }
      count < 2 ^ 64 ∧ (count = unit → CompleteOk fuel st level (first - first % unit) unit)

/-- The leaves `first ..` of the rows, hashed. -/
def hashLeaves (st : Builder) (first : Nat) (rows : List (List UInt8)) : Builder :=
  (List.range rows.length).foldl
    (fun st i ↦ st.setNode 0 (first + i) (some (st.leaves.hash π (rows.getD i [])))) st

/-- `absorb(first, rows)`: the block's leaves hashed; an uncut tree completes them, a cut one climbs
each chunk of `min(n, SCRATCH_LEAVES)` leaves to the cut first and completes the tops. -/
def absorb (st : Builder) (first : Nat) (rows : List (List UInt8)) : Builder :=
  let n := rows.length
  let st := st.hashLeaves π first rows
  if st.cut = 0 then complete π 64 st 0 first n
  else
    let chunk := min n scratchLeaves
    let st := (List.range (n / chunk)).foldl
      (fun st k ↦ st.climb π 0 (first + k * chunk) chunk st.cut) st
    complete π 64 st st.cut (first >>> st.cut) (n >>> st.cut)

end Builder

/-- `CutTree`: the nodes from level `cut` up, by level and index (flat from `flatStart`). -/
structure CutTree where
  numLeaves : Nat
  cut : Nat
  node : Nat → Nat → Digest256

/-- `CutTree::root`: the last node, the top level's. -/
def CutTree.root (t : CutTree) : Digest256 := t.node (Nat.log2 t.numLeaves) 0

/-- `finish`: the nodes from the cut up, if every one is written (`assume_init`), else `none`. -/
def Builder.finish (st : Builder) : Option CutTree :=
  if (List.range (Nat.log2 st.numLeaves + 1 - st.cut)).all fun d ↦ (List.range (st.width (st.cut + d))).all fun i ↦
      (st.nodes (st.cut + d) i).isSome then
    some ⟨st.numLeaves, st.cut, fun j i ↦ (st.nodes j i).getD default⟩
  else none

/-! ## Every written node is the specification's -/

/-- Every written node is the specification's node of `word`. -/
def Good (word : Word) (st : Builder) : Prop :=
  ∀ j q v, st.nodes j q = some v → v = specNode π word j q

namespace Builder

variable {π} {word : Word}

theorem good_setNode {st : Builder} (h : Good π word st) (j q : Nat) (v : Option Digest256)
    (hv : ∀ x, v = some x → x = specNode π word j q) : Good π word (st.setNode j q v) := by
  intro j' q' x hx
  simp only [setNode] at hx
  split at hx
  · rename_i he; obtain ⟨rfl, rfl⟩ := he; exact hv x hx
  · exact h j' q' x hx

theorem good_climbLevel {st : Builder} (h : Good π word st) (j first n : Nat) :
    Good π word (st.climbLevel π j first n) := by
  unfold climbLevel
  generalize List.range (n / 2) = ts
  induction ts generalizing st with
  | nil => exact h
  | cons t ts ih =>
    rw [List.foldl_cons]
    apply ih
    apply good_setNode h
    intro x hx
    cases hl : st.nodes j (2 * (first / 2 + t)) with
    | none => simp [hl] at hx
    | some l =>
      cases hr : st.nodes j (2 * (first / 2 + t) + 1) with
      | none => simp [hl, hr] at hx
      | some r =>
        simp only [hl, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at hx
        rw [← hx, h _ _ _ hl, h _ _ _ hr]
        rfl

theorem good_climb : ∀ {st : Builder} (_ : Good π word st) (level first n height : Nat),
    Good π word (st.climb π level first n height)
  | _, h, _, _, _, 0 => h
  | _, h, level, first, n, height + 1 => good_climb (good_climbLevel h level first n) _ _ _ height

theorem good_complete : ∀ (fuel : Nat) {st : Builder} (_ : Good π word st) (level first n : Nat),
    Good π word (complete π fuel st level first n)
  | 0, _, h, _, _, _ => h
  | fuel + 1, st, h, level, first, n => by
    unfold complete
    split
    · exact good_climb h _ _ _ _
    · simp only
      split
      · refine good_complete fuel ?_ _ _ _
        intro j q v hv
        exact good_climb h _ _ _ _ j q v hv
      · exact good_climb h _ _ _ _

theorem good_hashLeaves {st : Builder} (h : Good π word st) (first : Nat) (rows : List (List UInt8))
    (hrows : ∀ i < rows.length, st.leaves.hash π (rows.getD i []) = specNode π word 0 (first + i)) :
    Good π word (st.hashLeaves π first rows) := by
  unfold hashLeaves
  have hleaves : ∀ (is : List Nat) (st' : Builder), st'.leaves = st.leaves →
      (∀ i ∈ is, i < rows.length) → Good π word st' →
      Good π word (is.foldl (fun st i ↦ st.setNode 0 (first + i)
        (some (st.leaves.hash π (rows.getD i [])))) st') := by
    intro is
    induction is with
    | nil => intro st' _ _ h'; exact h'
    | cons i is ih =>
      intro st' hl hi h'
      rw [List.foldl_cons]
      apply ih _ (by simp [setNode, hl]) (fun k hk ↦ hi k (by simp [hk]))
      apply good_setNode h'
      intro x hx
      simp only [Option.some.injEq] at hx
      rw [← hx, hl]
      exact hrows i (hi i (by simp))
  exact hleaves _ st rfl (fun i hi ↦ by simpa using hi) h

/-- **`absorb` keeps every written node the specification's**, for a block whose rows hash to the
specification's leaves, in any order of blocks. -/
theorem good_absorb {st : Builder} (h : Good π word st) (first : Nat) (rows : List (List UInt8))
    (hrows : ∀ i < rows.length, st.leaves.hash π (rows.getD i []) = specNode π word 0 (first + i)) :
    Good π word (st.absorb π first rows) := by
  have h1 := good_hashLeaves h first rows hrows
  unfold absorb
  simp only
  split
  · exact good_complete _ h1 _ _ _
  · have hfold : ∀ (c : Nat) (ks : List Nat) (st' : Builder), Good π word st' →
        Good π word (ks.foldl (fun st k ↦ st.climb π 0 (first + k * c) c st.cut) st') := by
      intro c ks
      induction ks with
      | nil => intro st' h'; exact h'
      | cons k ks ih => intro st' h'; rw [List.foldl_cons]; exact ih _ (good_climb h' _ _ _ _)
    exact good_complete _ (hfold _ _ _ h1) _ _ _

theorem good_new (numLeaves rowWords dataWords leafWords lanes : Nat) :
    Good π word (Builder.new numLeaves rowWords dataWords leafWords lanes) := by
  intro j q v hv
  simp [Builder.new] at hv

/-- **The nodes `finish` returns are the specification's**, from the cut up. -/
theorem finish_eq {st : Builder} (hg : Good π word st) {t : CutTree} (hf : st.finish = some t)
    (j i : Nat) (hj : st.cut ≤ j) (hj' : j ≤ Nat.log2 st.numLeaves) (hi : i < st.width j) :
    t.node j i = specNode π word j i := by
  unfold finish at hf
  split at hf
  · rename_i hall
    simp only [Option.some.injEq] at hf
    subst hf
    simp only [List.all_eq_true, List.mem_range] at hall
    have hs := hall (j - st.cut) (by omega) i (by rwa [Nat.add_sub_cancel' hj])
    rw [Nat.add_sub_cancel' hj] at hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp only [hv, Option.getD_some]
    exact hg j i v hv
  · simp at hf

/-- **The root `finish` returns is `buildTreeM`'s**, for a tree of `2^height` leaves cut at most at
its root. -/
theorem finish_root {st : Builder} (hg : Good π word st) {t : CutTree} (hf : st.finish = some t)
    (height : Nat) (hn : st.numLeaves = 2 ^ height) (hc : st.cut ≤ height) :
    t.root = (Id.run (buildTreeM (m := Id) π height word)).root := by
  have hnt : t.numLeaves = st.numLeaves := by
    unfold finish at hf; split at hf
    · simp only [Option.some.injEq] at hf; rw [← hf]
    · simp at hf
  have hlog : Nat.log2 (2 ^ height) = height := Nat.log2_two_pow
  rw [CutTree.root, hnt, hn, hlog, buildTreeM_root]
  exact finish_eq hg hf height 0 hc (by rw [hn, hlog]; exact Nat.le_refl _) (by
    simp only [width, hn, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos height)]
    exact Nat.one_pos)

/-- **The nodes `finish` returns are `buildTreeM`'s**, level by level from the cut. -/
theorem finish_levels {st : Builder} (hg : Good π word st) {t : CutTree} (hf : st.finish = some t)
    (height : Nat) (hn : st.numLeaves = 2 ^ height) (j i : Nat) (hj : st.cut ≤ j) (hj' : j ≤ height)
    (hi : i < 2 ^ (height - j)) :
    t.node j i = ((Id.run (buildTreeM (m := Id) π height word)).levels.getD j #[]).getD i default := by
  rw [buildTreeM_node π height word j i hj' hi]
  exact finish_eq hg hf j i hj (by rw [hn, Nat.log2_two_pow]; exact hj') (by
    rw [width, hn, Nat.shiftRight_eq_div_pow, Nat.pow_div hj' (by decide)]; exact hi)

/-- The leaf hasher of `new` hashes a row to the specification's leaf at `q` when the word there is
the row zero-padded to the leaf, only its last `data_words` nonzero. -/
theorem hash_leaf (rowWords dataWords leafWords : Nat) (hd : dataWords ≤ rowWords)
    (hr : rowWords ≤ leafWords) (row : List UInt8) (hlen : row.length = 8 * rowWords)
    (hzero : row.take (8 * rowWords - 8 * dataWords) = List.replicate (8 * rowWords - 8 * dataWords) 0)
    (q : Nat) (hw : (word q).flatMap K.toBytes = List.replicate (8 * leafWords - 8 * rowWords) 0 ++ row) :
    (LeafHasher.new (8 * rowWords) (8 * dataWords) (8 * leafWords)).hash π row = specNode π word 0 q := by
  rw [leafHash_eq π _ _ _ (by omega) (by omega) row hlen hzero, specNode, hw]

end Builder

end ProverAsm.Model.Merkle

end
