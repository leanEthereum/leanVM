module

public import ProverAsm.Model.Merkle.Complete.Groups

/-!
# A Merkle opening's tokens, as the Rust writes them

`fiat_shamir_prover::merkle::open` (`crates/prover/fiat_shamir_prover/src/merkle.rs`): the
positions sorted and deduplicated (`sort_unstable`, `dedup`), one token per distinct position, the
row's words little-endian (`row(q)`); then, a level at a time from the leaves up, for each known
node `i` whose sibling `i ^ 1` is not known (`binary_search(..).is_err()`), the sibling's digest
(`node(level, i ^ 1)`); the known nodes then become their parents (`dedup_by_key(i >> 1)`, then
`i >>= 1`). The bytes are the tokens, the last first.

`openBytes` is that function over any `node` and `row`; `binary_search` on the sorted, distinct
known nodes is modeled by membership. `openBytes_eq` proves it the specification's pruned opening
(`Tree.openingBytes`, `Spec/Prover/Run.lean`) when `node` gives the tree's node at every sibling
the paths read and `row` the last `r` words of each opened leaf.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.KeccakHash

/-- `Vec::dedup_by_key(key)`: of each run of adjacent elements with one key, the first. -/
def dedupByKey (key : Nat → Nat) : List Nat → List Nat
  | a :: b :: l => if key a = key b then dedupByKey key (a :: l) else a :: dedupByKey key (b :: l)
  | l => l
termination_by l => l.length

/-- One level of `open`'s loop: the tokens with the siblings of the known nodes `nodes` that are not
known themselves, and the known nodes of the level above. -/
def openLevel (node : Nat → Nat → Digest256) (acc : List (List UInt8) × List Nat) (level : Nat) :
    List (List UInt8) × List Nat :=
  let nodes := acc.2
  (acc.1 ++ (nodes.filter fun i ↦ i ^^^ 1 ∉ nodes).map fun i ↦ digestBytes (node level (i ^^^ 1)),
    (dedupByKey (· >>> 1) nodes).map (· >>> 1))

/-- `open(num_leaves, positions, node, row)`'s tokens, in the order the verifier reads them. -/
def openTokens (numLeaves : Nat) (positions : List Nat) (node : Nat → Nat → Digest256)
    (row : Nat → List K) : List (List UInt8) :=
  let nodes := dedupAdjacent (positions.mergeSort fun a b ↦ decide (a ≤ b))
  let tokens := nodes.map fun q ↦ (row q).flatMap K.toBytes
  ((List.range (Nat.log2 numLeaves)).foldl (openLevel node) (tokens, nodes)).1

/-- `open(num_leaves, positions, node, row)`: the tokens, the last first. -/
def openBytes (numLeaves : Nat) (positions : List Nat) (node : Nat → Nat → Digest256)
    (row : Nat → List K) : List UInt8 :=
  (openTokens numLeaves positions node row).reverse.flatten

/-! ## Sorted lists of distinct numbers -/

/-- Two strictly ascending lists with the same members are equal. -/
theorem eq_of_sorted_of_mem {l₁ l₂ : List Nat} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ absurd (Nat.lt_trans hab hba) (Nat.lt_irrefl _))
    h₁ h₂ ((List.perm_ext_iff_of_nodup (h₁.imp Nat.ne_of_lt) (h₂.imp Nat.ne_of_lt)).mpr hm)

/-- `eraseDups` keeps a list's order and removes its repeats. -/
theorem pairwise_eraseDups {R : Nat → Nat → Prop} :
    ∀ (n : Nat) (l : List Nat), l.length ≤ n → l.Pairwise R →
      l.eraseDups.Pairwise fun a b ↦ R a b ∧ a ≠ b
  | _, [], _, _ => by simp [List.eraseDups]
  | n + 1, a :: as, hn, h => by
    rw [List.eraseDups_cons, List.pairwise_cons]
    refine ⟨fun x hx ↦ ?_, pairwise_eraseDups n _
      (Nat.le_trans (List.length_filter_le _ _) (by simpa using hn)) ((List.pairwise_cons.mp h).2.filter _)⟩
    obtain ⟨hxas, hxa⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hx)
    refine ⟨(List.pairwise_cons.mp h).1 x hxas, fun he ↦ ?_⟩
    subst he
    simp at hxa

theorem sorted_eraseDups {l : List Nat} (h : l.Pairwise (· ≤ ·)) : l.eraseDups.Pairwise (· < ·) :=
  (pairwise_eraseDups _ l (Nat.le_refl _) h).imp fun h ↦ Nat.lt_of_le_of_ne h.1 h.2

theorem sorted_mergeSort (l : List Nat) : (l.mergeSort fun a b ↦ decide (a ≤ b)).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : Nat ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l).imp fun h ↦ of_decide_eq_true h

theorem map_dedupByKey (key : Nat → Nat) :
    ∀ l : List Nat, (dedupByKey key l).map key = dedupAdjacent (l.map key)
  | [] => by simp [dedupByKey, dedupAdjacent]
  | [a] => by simp [dedupByKey, dedupAdjacent]
  | a :: b :: l => by
    rw [dedupByKey]
    split
    · rename_i he
      rw [map_dedupByKey key (a :: l)]
      simp [dedupAdjacent, he]
    · rename_i hne
      rw [List.map_cons, map_dedupByKey key (b :: l)]
      simp [dedupAdjacent, hne]
termination_by l => l.length

/-- `i ^ 1` is the sibling. -/
theorem xor_one_eq_sibling (i : Nat) : i ^^^ 1 = sibling i := by
  unfold sibling
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  obtain ⟨k, hk⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  rcases hk with rfl | rfl
  · rw [ite_eq_left (by omega)]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl,
        Nat.zero_testBit, Bool.xor_false, show (2 * k + 1) / 2 = 2 * k / 2 by omega]
  · rw [ite_eq_right (by omega), show 2 * k + 1 - 1 = 2 * k by omega]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl,
        Nat.zero_testBit, Bool.xor_false, show (2 * k + 1) / 2 = 2 * k / 2 by omega]

/-! ## The opening is the specification's -/

/-- The specification's loop over the levels. -/
def specLevel (t : Tree) (acc : List Bytes × List Nat) (l : Nat) : List Bytes × List Nat :=
  (acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦
      digestBytes ((t.levels.getD l #[]).getD (sibling i) default),
    (acc.2.map (· / 2)).eraseDups)

/-- The known nodes of level `l`: the positions' ancestors there, ascending. -/
def Known (positions : List Nat) (l : Nat) (nodes : List Nat) : Prop :=
  nodes.Pairwise (· < ·) ∧ ∀ x, x ∈ nodes ↔ ∃ p ∈ positions, p >>> l = x

theorem known_up {positions nodes : List Nat} {l : Nat} (h : Known positions l nodes) :
    ∀ x, x ∈ nodes.map (· / 2) ↔ ∃ p ∈ positions, p >>> (l + 1) = x := by
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (h.2 i).mp hi
    exact ⟨p, hp, by rw [Nat.shiftRight_succ]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p >>> l, (h.2 _).mpr ⟨p, hp, rfl⟩, by rw [Nat.shiftRight_succ]⟩

theorem sorted_map_div {nodes : List Nat} (h : nodes.Pairwise (· < ·)) :
    (nodes.map (· / 2)).Pairwise (· ≤ ·) :=
  List.pairwise_map.mpr (h.imp fun h ↦ Nat.div_le_div_right (Nat.le_of_lt h))

/-- One level: from the same known nodes, the Rust and the specification push the same siblings
and reach the same known nodes. -/
theorem openLevel_eq (t : Tree) (node : Nat → Nat → Digest256) (positions : List Nat) (l : Nat)
    (hnode : ∀ p ∈ positions, node l ((p >>> l) ^^^ 1) = (t.levels.getD l #[]).getD (sibling (p >>> l)) default)
    (toks : List (List UInt8)) (nodes : List Nat) (hk : Known positions l nodes) :
    openLevel node (toks, nodes) l = specLevel t (toks, nodes) l ∧
      Known positions (l + 1) (openLevel node (toks, nodes) l).2 := by
  have hup : (dedupByKey (· >>> 1) nodes).map (· >>> 1) = (nodes.map (· / 2)).eraseDups := by
    rw [map_dedupByKey]
    have hm : nodes.map (· >>> 1) = nodes.map (· / 2) := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [hm]
    refine eq_of_sorted_of_mem (dedupAdjacent_sorted (sorted_map_div hk.1))
      (sorted_eraseDups (sorted_map_div hk.1)) fun x ↦ ?_
    rw [mem_dedupAdjacent, List.mem_eraseDups]
  have htok : ((nodes.filter fun i ↦ i ^^^ 1 ∉ nodes).map fun i ↦ digestBytes (node l (i ^^^ 1))) =
      (nodes.filter fun i ↦ sibling i ∉ nodes).map fun i ↦
        digestBytes ((t.levels.getD l #[]).getD (sibling i) default) := by
    simp only [xor_one_eq_sibling]
    refine List.map_congr_left fun i hi ↦ ?_
    obtain ⟨p, hp, rfl⟩ := (hk.2 i).mp (List.mem_filter.mp hi).1
    rw [← hnode p hp, xor_one_eq_sibling]
  refine ⟨by rw [openLevel, specLevel, htok, hup], ?_⟩
  refine ⟨?_, fun x ↦ ?_⟩
  · show ((dedupByKey (· >>> 1) nodes).map (· >>> 1)).Pairwise _
    rw [hup]; exact sorted_eraseDups (sorted_map_div hk.1)
  · show x ∈ (dedupByKey (· >>> 1) nodes).map (· >>> 1) ↔ _
    rw [hup, List.mem_eraseDups]; exact known_up hk x

theorem foldl_openLevel_eq (t : Tree) (node : Nat → Nat → Digest256) (positions : List Nat)
    (hnode : ∀ l < t.height, ∀ p ∈ positions,
      node l ((p >>> l) ^^^ 1) = (t.levels.getD l #[]).getD (sibling (p >>> l)) default) :
    ∀ (k l : Nat), l + k ≤ t.height → ∀ (toks : List (List UInt8)) (nodes : List Nat), Known positions l nodes →
      (List.range' l k).foldl (openLevel node) (toks, nodes) = (List.range' l k).foldl (specLevel t) (toks, nodes)
  | 0, _, _, _, _, _ => rfl
  | k + 1, l, hk, toks, nodes, hn => by
    obtain ⟨h1, h2⟩ := openLevel_eq t node positions l (hnode l (by omega)) toks nodes hn
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, h1]
    rw [h1] at h2
    exact foldl_openLevel_eq t node positions hnode k (l + 1) (by omega) _ _ h2

/-- **`open` is the specification's pruned opening**: for a tree of `num_leaves = 2^height` leaves,
when `node` gives the tree's node at the sibling of each position's ancestor below the root and
`row` the last `r` words of each opened leaf. -/
theorem openBytes_eq (t : Tree) (r : Nat) (positions : List Nat) (node : Nat → Nat → Digest256)
    (row : Nat → List K) (numLeaves : Nat) (hN : numLeaves = 2 ^ t.height)
    (hnode : ∀ l < t.height, ∀ p ∈ positions,
      node l ((p >>> l) ^^^ 1) = (t.levels.getD l #[]).getD (sibling (p >>> l)) default)
    (hrow : ∀ p ∈ positions,
      row p = (t.word (p % 2 ^ t.height)).drop ((t.word (p % 2 ^ t.height)).length - r)) :
    openBytes numLeaves positions node row = t.openingBytes r positions := by
  have hd : dedupAdjacent (positions.mergeSort fun a b ↦ decide (a ≤ b)) =
      positions.eraseDups.mergeSort (· ≤ ·) := by
    refine eq_of_sorted_of_mem (dedupAdjacent_sorted (sorted_mergeSort _)) ?_ fun x ↦ ?_
    · refine ((sorted_mergeSort positions.eraseDups).and
        ((List.mergeSort_perm _ _).nodup_iff.mpr ?_)).imp fun h ↦ Nat.lt_of_le_of_ne h.1 h.2
      exact (pairwise_eraseDups (R := fun _ _ ↦ True) _ positions (Nat.le_refl _)
        (List.pairwise_of_forall fun _ _ ↦ trivial)).imp And.right
    · rw [mem_dedupAdjacent, List.mem_mergeSort, List.mem_mergeSort, List.mem_eraseDups]
  have hk : Known positions 0 (positions.eraseDups.mergeSort (· ≤ ·)) := by
    rw [← hd]
    refine ⟨dedupAdjacent_sorted (sorted_mergeSort _), fun x ↦ ?_⟩
    rw [mem_dedupAdjacent, List.mem_mergeSort]
    simp
  have hrows : ((positions.eraseDups.mergeSort (· ≤ ·)).map fun q ↦ (row q).flatMap K.toBytes) =
      (positions.eraseDups.mergeSort (· ≤ ·)).map fun q ↦
        ((t.word (q % 2 ^ t.height)).drop ((t.word (q % 2 ^ t.height)).length - r)).flatMap K.toBytes := by
    refine List.map_congr_left fun q hq ↦ ?_
    rw [hrow q (List.mem_eraseDups.mp (List.mem_mergeSort.mp hq))]
  -- The specification starts its siblings from no tokens; the loop only appends.
  have happ : ∀ (k l : Nat) (a : List Bytes) (n : List Nat),
      ((List.range' l k).foldl (specLevel t) (a, n)).1 = a ++ ((List.range' l k).foldl (specLevel t) ([], n)).1 := by
    intro k
    induction k with
    | zero => intro l a n; simp
    | succ k ih =>
      intro l a n
      rw [List.range'_succ, List.foldl_cons, List.foldl_cons, ih, ih (l + 1) (specLevel t ([], n) l).1]
      simp [specLevel]
  have hfold := foldl_openLevel_eq t node positions hnode t.height 0 (by omega)
    ((positions.eraseDups.mergeSort (· ≤ ·)).map fun q ↦ (row q).flatMap K.toBytes) _ hk
  rw [openBytes, openTokens, Tree.openingBytes, Tree.openingTokens]
  simp only [hd, hN, Nat.log2_two_pow, List.range_eq_range']
  rw [hfold, happ, hrows]
  rfl

end ProverAsm.Model.Merkle

end
