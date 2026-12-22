module

public import ProverAsm.Model.Merkle.Open.Path
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The opening of a cut tree, as the Rust opens it

`CutTree::open` (`crates/prover/pcs/src/merkle.rs`): a cut tree keeps nothing below level `cut`,
so the caller hands it the rows of every leaf group a position falls in (`group_rows`, the rows of
`group_positions`). It rebuilds those groups as one local tree of `n = groups·2^cut` leaves up to
the cut (`openLocal`, nothing for an uncut tree or no position), and opens the positions
(`fiat_shamir_prover::merkle::open`, `openBytes`) with the node closure `node(level, i)`: the kept
node from the cut up; below it, the local tree's node at the same offset in the group's block, the
group found by `binary_search` in the sorted groups (`expect`: a sibling is in an opened group).

`CutTree.opening` is that function; `openNode_found` proves the binary search finds the group of
every node the opening reads below the cut (the `expect` never fires), `openNode_eq` every such
node the specification's, and `opening_eq` the opening the
specification's pruned opening (`Tree.openingBytes`) of `buildTreeM`'s tree. The local tree's
`Vec` (`Nodes::new(n, 0)`, truncated at `CutTree::start(n, cut)`) is held by level and index, as
the builder's nodes are.

Not modeled: the `row` closure, the caller's (`whir.rs`'s `fetched_row`, and the image that drops the
zero lanes of a level-0 row); `opening_eq` takes the words it must give as a hypothesis.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.KeccakHash

variable (π : KeccakState → KeccakState)

namespace CutTree

/-- The closure `node(level, i)` of `CutTree::open`: the kept node from the cut up; below it, node
`group·width + i mod width` of the local tree's level, `width = 2^(cut - level)` and `group` the
index of `i / width` in the sorted groups (`binary_search`); `default` where the Rust's `expect`
panics. -/
def openNode (t : CutTree) (groups : List Nat) (localNodes : Nat → Nat → Option Digest256)
    (level i : Nat) : Digest256 :=
  if t.cut ≤ level then t.node level i
  else
    let width := 2 ^ (t.cut - level)
    match groups.idxOf? (i / width) with
    | some group => (localNodes level (group * width + i % width)).getD default
    | none => default

/-- `CutTree::open(positions, row_words, leaf_words, group_rows, row)`, `group_rows` the rows of
`group_positions(positions)` in bytes, one list per row. -/
def opening (t : CutTree) (positions : List Nat) (rowWords leafWords : Nat)
    (groupRows : List (List UInt8)) (row : Nat → List K) : List UInt8 :=
  let groups := t.groups positions
  let n := groups.length * 2 ^ t.cut
  let localNodes : Nat → Nat → Option Digest256 :=
    if t.cut = 0 ∨ n = 0 then fun _ _ ↦ none
    else (openLocal π t.cut rowWords leafWords groupRows).nodes
  openBytes t.numLeaves positions (t.openNode groups localNodes) row

end CutTree

/-! ## The specification's nodes, relabeled -/

/-- A node depends only on the leaves below it: two words that agree on the leaves under node `a`
and node `b` give them one digest. -/
theorem specNode_congr {w w' : Word} :
    ∀ (j a b : Nat), (∀ s < 2 ^ j, w (a * 2 ^ j + s) = w' (b * 2 ^ j + s)) →
      specNode π w j a = specNode π w' j b
  | 0, a, b, h => by
    have := h 0 (by decide)
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero] at this
    rw [specNode, specNode, this]
  | j + 1, a, b, h => by
    rw [specNode, specNode, specNode_congr j (2 * a) (2 * b) fun s hs ↦ ?_,
      specNode_congr j (2 * a + 1) (2 * b + 1) fun s hs ↦ ?_]
    · have := h (2 ^ j + s) (by rw [Nat.pow_succ]; omega)
      rwa [show a * 2 ^ (j + 1) + (2 ^ j + s) = (2 * a + 1) * 2 ^ j + s by rw [Nat.pow_succ]; ring,
        show b * 2 ^ (j + 1) + (2 ^ j + s) = (2 * b + 1) * 2 ^ j + s by rw [Nat.pow_succ]; ring] at this
    · have := h s (by rw [Nat.pow_succ]; omega)
      rwa [show a * 2 ^ (j + 1) + s = 2 * a * 2 ^ j + s by rw [Nat.pow_succ]; ring,
        show b * 2 ^ (j + 1) + s = 2 * b * 2 ^ j + s by rw [Nat.pow_succ]; ring] at this

/-! ## The leaves of the opened groups -/

theorem getElem?_flatMap_blocks (c : Nat) : ∀ (gs : List Nat) (k r : Nat), k < gs.length → r < 2 ^ c →
    (gs.flatMap fun g ↦ List.range' (g * 2 ^ c) (2 ^ c))[k * 2 ^ c + r]? = some (gs.getD k 0 * 2 ^ c + r)
  | [], _, _, hk, _ => absurd hk (by simp)
  | g :: gs, 0, r, _, hr => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simpa using hr), List.getElem?_range' (by simpa using hr)]
    simp
  | g :: gs, k + 1, r, hk, hr => by
    rw [List.flatMap_cons, List.getElem?_append_right (by simp; rw [Nat.succ_mul]; omega)]
    have := getElem?_flatMap_blocks c gs k r (by simpa using hk) hr
    rw [List.length_range', show (k + 1) * 2 ^ c + r - 2 ^ c = k * 2 ^ c + r by rw [Nat.succ_mul]; omega, this]
    simp

/-- Leaf `g·2^cut + r` of the opened groups is leaf `r` of the `g`-th group. -/
theorem groupPositions_getD (t : CutTree) (positions : List Nat) {g r : Nat}
    (hg : g < (t.groups positions).length) (hr : r < 2 ^ t.cut) :
    (t.groupPositions positions).getD (g * 2 ^ t.cut + r) 0 = (t.groups positions).getD g 0 * 2 ^ t.cut + r := by
  have hb : ∀ g', List.range' (g' <<< t.cut) ((g' + 1) <<< t.cut - g' <<< t.cut) =
      List.range' (g' * 2 ^ t.cut) (2 ^ t.cut) := by
    intro g'
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.succ_mul, Nat.add_sub_cancel_left]
  rw [CutTree.groupPositions, List.getD_eq_getElem?_getD]
  simp only [hb]
  rw [getElem?_flatMap_blocks _ _ _ _ hg hr, Option.getD_some]

/-! ## The local tree's nodes -/

/-- The local tree of the leaves `q k` of `word`: every written node is the specification's node
of the word relabeled to the local leaves. -/
theorem good_openLocal (word : Word) (cut rowWords leafWords : Nat) (groupRows : List (List UInt8))
    (q : Nat → Nat)
    (hleaf : ∀ k < groupRows.length, (LeafHasher.new (8 * rowWords) (8 * rowWords) (8 * leafWords)).hash π
      (groupRows.getD k []) = specNode π word 0 (q k)) :
    Good π (fun k ↦ word (q k)) (openLocal π cut rowWords leafWords groupRows) := by
  refine Builder.good_climb (Builder.good_hashLeaves (fun _ _ _ h ↦ by simp at h) 0 groupRows
    fun i hi ↦ ?_) _ _ _ _
  rw [Nat.zero_add, hleaf i hi]
  rfl

/-! ## Every node the opening reads is the specification's -/

theorem sibling_div_two (i : Nat) : sibling i / 2 = i / 2 := by
  unfold sibling; split <;> omega

theorem sibling_lt {i m : Nat} (hm : 0 < m) (hi : i < 2 ^ m) : sibling i < 2 ^ m := by
  have : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold sibling; split <;> omega

/-- Below the cut, a sibling's group is its position's. -/
theorem sibling_div_width {p l c : Nat} (hl : l < c) :
    sibling (p >>> l) / 2 ^ (c - l) = p >>> c := by
  have hw : 2 ^ (c - l) = 2 * 2 ^ (c - l - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [hw, ← Nat.div_div_eq_div_mul, sibling_div_two, Nat.div_div_eq_div_mul, ← hw, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hl)]

/-- **The group of every sibling the opening reads below the cut is opened**: `binary_search` finds
it, so `CutTree::open`'s `expect` never fires. -/
theorem openNode_found (t : CutTree) (positions : List Nat) {l : Nat} (hl : l < t.cut) {p : Nat}
    (hp : p ∈ positions) :
    ((t.groups positions).idxOf? (sibling (p >>> l) / 2 ^ (t.cut - l))).isSome := by
  rw [sibling_div_width hl]
  exact List.isSome_idxOf?.mpr ((t.mem_groups positions _).mpr ⟨p, hp, rfl⟩)

/-- **Every node the opening reads is the specification's**: the sibling of each position's
ancestor below the root, found in the kept levels or, below the cut, in an opened group of the
local tree. -/
theorem openNode_eq (t : CutTree) (word : Word) (h : Nat)
    (ht : ∀ j i, t.cut ≤ j → j ≤ h → i < 2 ^ (h - j) → t.node j i = specNode π word j i)
    (positions : List Nat) (hpos : ∀ p ∈ positions, p < 2 ^ h) (rowWords leafWords : Nat)
    (groupRows : List (List UInt8))
    (hn : groupRows.length = (t.groups positions).length * 2 ^ t.cut)
    (hleaf : ∀ k < groupRows.length, (LeafHasher.new (8 * rowWords) (8 * rowWords) (8 * leafWords)).hash π
      (groupRows.getD k []) = specNode π word 0 ((t.groupPositions positions).getD k 0))
    (l : Nat) (hl : l < h) (p : Nat) (hp : p ∈ positions) :
    t.openNode (t.groups positions)
        (if t.cut = 0 ∨ (t.groups positions).length * 2 ^ t.cut = 0 then fun _ _ ↦ none
          else (openLocal π t.cut rowWords leafWords groupRows).nodes) l (sibling (p >>> l)) =
      specNode π word l (sibling (p >>> l)) := by
  have hpl : p >>> l < 2 ^ (h - l) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt hl)]
    exact hpos p hp
  have hs := sibling_lt (by omega) hpl
  unfold CutTree.openNode
  by_cases hcl : t.cut ≤ l
  · rw [ite_eq_left hcl]
    exact ht l _ hcl (Nat.le_of_lt hl) hs
  rw [ite_eq_right hcl]
  have hcl : l < t.cut := by omega
  -- The sibling's group is opened, at index `g`.
  have hmem : p >>> t.cut ∈ t.groups positions := (t.mem_groups positions _).mpr ⟨p, hp, rfl⟩
  have hfound := openNode_found t positions hcl hp
  rw [sibling_div_width hcl] at hfound
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hfound
  obtain ⟨hglen, hgv, -⟩ := List.idxOf?_eq_some_iff.mp hg
  simp only [sibling_div_width hcl, hg]
  have hne : ¬(t.cut = 0 ∨ (t.groups positions).length * 2 ^ t.cut = 0) := by
    have : 0 < (t.groups positions).length := List.length_pos_of_mem hmem
    have := Nat.two_pow_pos t.cut
    rw [not_or]; exact ⟨by omega, Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [ite_eq_right hne]
  generalize hw : 2 ^ (t.cut - l) = width
  have hwl : width * 2 ^ l = 2 ^ t.cut := by rw [← hw, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hcl)]
  have hwpos : 0 < width := hw ▸ Nat.two_pow_pos _
  set s := sibling (p >>> l)
  have hsm : s % width < width := Nat.mod_lt _ hwpos
  have hsd : s / width = p >>> t.cut := hw ▸ sibling_div_width hcl
  -- The local node is written and the specification's node of the local leaves.
  have hidx : g * width + s % width < groupRows.length / 2 ^ l := by
    rw [hn, ← hwl, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos l)]
    have : g + 1 ≤ (t.groups positions).length := hglen
    nlinarith
  have hwr := openLocal_written π t.cut rowWords leafWords _ groupRows hn l (Nat.le_of_lt hcl) _ hidx
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hwr
  rw [hv, Option.getD_some]
  rw [good_openLocal π word t.cut rowWords leafWords groupRows _ hleaf l _ v hv]
  refine specNode_congr π l _ _ fun u hu ↦ ?_
  -- Leaf `u` under the local node is leaf `u` under the sibling.
  have hr : s % width * 2 ^ l + u < 2 ^ t.cut := by
    rw [← hwl]
    have : s % width + 1 ≤ width := hsm
    nlinarith
  show word ((t.groupPositions positions).getD ((g * width + s % width) * 2 ^ l + u) 0) = _
  rw [show (g * width + s % width) * 2 ^ l + u = g * 2 ^ t.cut + (s % width * 2 ^ l + u) by rw [← hwl]; ring,
    groupPositions_getD t positions hglen hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hglen,
    Option.getD_some, hgv, ← hsd, ← hwl]
  congr 1
  have := Nat.div_add_mod s width
  calc s / width * (width * 2 ^ l) + (s % width * 2 ^ l + u)
      = (width * (s / width) + s % width) * 2 ^ l + u := by ring
    _ = s * 2 ^ l + u := by rw [this]

/-- **`CutTree::open` is the specification's pruned opening.** A cut tree of `2^h` leaves whose
kept nodes are the specification's nodes of `word` (`Builder.finish_eq`), the rows of the opened
groups each `row_words` words that, after `leaf_words - row_words` zero words, are the leaf of
`word` at their position, and `row` the last `r` words of each opened leaf: the opening is
`openingBytes` of `buildTreeM`'s tree. -/
theorem opening_eq (t : CutTree) (word : Word) (h : Nat) (hN : t.numLeaves = 2 ^ h)
    (ht : ∀ j i, t.cut ≤ j → j ≤ h → i < 2 ^ (h - j) → t.node j i = specNode π word j i)
    (positions : List Nat) (hpos : ∀ p ∈ positions, p < 2 ^ h) (rowWords leafWords r : Nat)
    (hrl : rowWords ≤ leafWords) (groupRows : List (List UInt8))
    (hn : groupRows.length = (t.groups positions).length * 2 ^ t.cut)
    (hlen : ∀ k < groupRows.length, (groupRows.getD k []).length = 8 * rowWords)
    (hleaf : ∀ k < groupRows.length, (word ((t.groupPositions positions).getD k 0)).flatMap K.toBytes =
      List.replicate (8 * leafWords - 8 * rowWords) 0 ++ groupRows.getD k [])
    (row : Nat → List K) (hrow : ∀ p ∈ positions, row p = (word p).drop ((word p).length - r)) :
    t.opening π positions rowWords leafWords groupRows row =
      (Id.run (buildTreeM (m := Id) π h word)).openingBytes r positions := by
  have hhash : ∀ k < groupRows.length, (LeafHasher.new (8 * rowWords) (8 * rowWords) (8 * leafWords)).hash π
      (groupRows.getD k []) = specNode π word 0 ((t.groupPositions positions).getD k 0) := fun k hk ↦
    Builder.hash_leaf (π := π) rowWords rowWords leafWords (Nat.le_refl _) hrl _ (hlen k hk) (by simp) _ (hleaf k hk)
  have hT : (Id.run (buildTreeM (m := Id) π h word)).height = h := rfl
  have hW : (Id.run (buildTreeM (m := Id) π h word)).word = word := rfl
  unfold CutTree.opening
  dsimp only
  refine openBytes_eq _ r positions _ row t.numLeaves (by rw [hT, hN]) (fun l hl p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [hT] at hl
    rw [xor_one_eq_sibling, openNode_eq π t word h ht positions hpos rowWords leafWords groupRows hn hhash
      l hl p hp, buildTreeM_node π h word l _ (Nat.le_of_lt hl)]
    have hpl : p >>> l < 2 ^ (h - l) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        Nat.sub_add_cancel (Nat.le_of_lt hl)]
      exact hpos p hp
    exact sibling_lt (by omega) hpl
  · rw [hT, hW, Nat.mod_eq_of_lt (hpos p hp)]
    exact hrow p hp

end ProverAsm.Model.Merkle

end
