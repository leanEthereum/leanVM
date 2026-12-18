/-
  LeanVM.Pcs.OpenPruned

  The honest pruned opening of leanPCS's tree of SHAKE256-320 is read back: `openWith` accepts
  `Tree.openingBytes` of the tree `buildTreeM` builds and returns the rows at the positions.
-/

module

public import LeanVM.Protocol.OpenPruned
public import LeanVM.Protocol.Compile.Prog
public import Spec.Schemes.LeanPcsProver
import LeanVM.Facts.Lanes
import LeanVM.Protocol.KeccakHash
import LeanVM.ToMathlib.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The pruned opening of leanPCS's tree

leanPCS's Merkle tree is leanVM's with SHAKE256-320 digests. The proofs of
`LeanVM.Protocol.OpenPruned` are redone for it over a labelling `node level index` of the tree's
nodes, consistent along the paths of the positions opened, which the levels of `buildTreeM` are
(`levelsM_node`):

* `pairUp_pruned`: one level's siblings are read back, pairing the level's nodes;
* `climbLevels_pruned`: the levels' siblings are read back, the climb reaching the labelling's
  nodes at the top;
* `openWith_pruned`: `openWith` accepts the pruned opening of a labelling and returns its leaves;
* **`openWith_openingBytes`**: `openWith` accepts the honest opening of the tree `buildTreeM`
  builds.
-/

@[expose] public section

namespace LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Prover (sibling)
open LeanVM.Protocol.KeccakHash (littleEndianLane wordBytes wordBytes_length
  littleEndianLane_eq_drop littleEndianLane_wordBytes_append)
open LeanVM.Protocol.Compile (RowShaped Word Bytes distinctPositions parentsOf leafRows readLeaves
  readLeaves_pruned find?_of_pairwise sibling_even sibling_odd mem_parentsOf parentsOf_pairwise
  distinctPositions_pairwise mem_distinctPositions takeBytesBack_append)

/-! ## Bytes read back -/

private theorem lane_flatMap_wordBytes : ∀ (ws : List UInt64) (rest : Bytes) (k : ℕ)
    (hk : k < ws.length), littleEndianLane (ws.flatMap wordBytes ++ rest) k = ws[k]
  | w :: ws, rest, 0, _ => by
    rw [List.flatMap_cons, List.append_assoc, littleEndianLane_wordBytes_append]
    rfl
  | w :: ws, rest, k + 1, hk => by
    rw [littleEndianLane_eq_drop, List.flatMap_cons, List.append_assoc,
      show 8 * (k + 1) = (wordBytes w).length + 8 * k by
        rw [wordBytes_length]; ring,
      ← List.drop_drop, List.drop_left, ← littleEndianLane_eq_drop,
      lane_flatMap_wordBytes ws rest k (by simpa using hk)]
    rfl

private theorem length_flatMap_wordBytes (ws : List UInt64) :
    (ws.flatMap wordBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, wordBytes_length, List.length_cons]
    ring

/-- A digest has `40` bytes. -/
theorem digestBytes_length (d : Digest320) : (digestBytes d).length = 40 := by
  rw [digestBytes, length_flatMap_wordBytes]
  simp

/-- A digest is read back off its bytes. -/
theorem digestOfBytes_digestBytes (d : Digest320) : digestOfBytes (digestBytes d) = d := by
  refine Vector.ext fun i hi ↦ ?_
  rw [digestOfBytes, Vector.getElem_ofFn]
  have := lane_flatMap_wordBytes d.toList [] i (by simpa using hi)
  rwa [List.append_nil, Vector.getElem_toList] at this

/-- A digest is read from the back of the bytes. -/
theorem takeDigestBack_digestBytes (d : Digest320) (rest : Bytes) :
    takeDigestBack (rest ++ digestBytes d) = some (d, rest) := by
  rw [takeDigestBack, takeBytesBack_append rest (digestBytes_length d), Option.map_some]
  dsimp only
  rw [digestOfBytes_digestBytes]

/-! ## The pruned opening -/

/-- One level's siblings: of each node whose sibling is not among the nodes. -/
def levelSiblings (lookup : ℕ → Digest320) (is : List ℕ) : List Bytes :=
  (is.filter fun i ↦ sibling i ∉ is).map fun i ↦ digestBytes (lookup (sibling i))

/-- The siblings of `h` levels from level `l` up, the nodes at `is`: a level at a time, the sibling
of each node that no other node gives. -/
def prunedSiblings (node : ℕ → ℕ → Digest320) : ℕ → ℕ → List ℕ → List Bytes
  | _, 0, _ => []
  | l, h + 1, is => levelSiblings (node l) is ++ prunedSiblings node (l + 1) h (parentsOf is)

/-- The pruned opening's bytes: the last `row` words of the leaf at each distinct position, then
the siblings, the last read first. -/
def prunedBytes (node : ℕ → ℕ → Digest320) (leafAt : ℕ → List K) (height row : ℕ)
    (positions : List ℕ) : Bytes :=
  (leafRows leafAt row (distinctPositions positions) ++
    prunedSiblings node 0 height (distinctPositions positions)).reverse.flatten

private theorem foldl_siblings (node : ℕ → ℕ → Digest320) : ∀ (h l : ℕ) (acc : List Bytes)
    (is : List ℕ),
    ((List.range' l h).foldl (fun (acc : List Bytes × List ℕ) l ↦
        (acc.1 ++ (acc.2.filter fun i ↦ sibling i ∉ acc.2).map fun i ↦
            digestBytes (node l (sibling i)),
          (acc.2.map (· / 2)).eraseDups)) (acc, is)).1 = acc ++ prunedSiblings node l h is
  | 0, l, acc, is => by simp [prunedSiblings]
  | h + 1, l, acc, is => by
    rw [List.range'_succ, List.foldl_cons, foldl_siblings node h (l + 1), prunedSiblings,
      List.append_assoc]
    rfl

/-- **A tree's pruned opening's bytes** are `prunedBytes` of its levels and its word. -/
theorem Prover.Tree.openingBytes_eq (t : Prover.Tree) (row : ℕ) (positions : List ℕ) :
    t.openingBytes row positions =
      prunedBytes (fun l i ↦ (t.levels.getD l #[]).getD i default)
        (fun q ↦ t.word (q % 2 ^ t.height)) t.height row positions := by
  unfold Prover.Tree.openingBytes prunedBytes
  dsimp only
  rw [List.range_eq_range', foldl_siblings (fun l i ↦ (t.levels.getD l #[]).getD i default),
    List.nil_append]
  rfl

/-! ## One level -/

private theorem sibling_ne (i : ℕ) : sibling i ≠ i := by unfold sibling; split <;> omega

private theorem beside_lookup (lookup : ℕ → Digest320) (i : ℕ) :
    beside i (lookup i) (lookup (sibling i)) =
      (i / 2, lookup (2 * (i / 2)), lookup (2 * (i / 2) + 1)) := by
  unfold beside
  split
  · next h => rw [sibling_even h, show 2 * (i / 2) = i by omega]
  · next h => rw [sibling_odd h, show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]

private theorem parentsOf_cons_of_lt {i : ℕ} {tl : List ℕ} (h : ∀ k ∈ tl, i / 2 < k / 2) :
    parentsOf (i :: tl) = i / 2 :: parentsOf tl := by
  unfold parentsOf
  rw [List.map_cons, List.eraseDups_cons, List.filter_eq_self.mpr]
  intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
  have := h k hk
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
  omega

/-- **A labelled level's siblings are read back**: its nodes, in ascending positions, are paired
into its parents' children. -/
theorem pairUp_pruned (lookup : ℕ → Digest320) : ∀ (is : List ℕ) (rest : Bytes),
    is.Pairwise (· < ·) →
    pairUp (is.map fun i ↦ (i, lookup i)) (rest ++ (levelSiblings lookup is).reverse.flatten) =
      some ((parentsOf is).map fun p ↦ (p, lookup (2 * p), lookup (2 * p + 1)), rest)
  | [], rest, _ => by
    rw [List.map_nil, pairUp]
    simp [levelSiblings, parentsOf]
  | [i], rest, _ => by
    have hs : levelSiblings lookup [i] = [digestBytes (lookup (sibling i))] := by
      simp [levelSiblings, sibling_ne]
    rw [List.map_singleton, pairUp, hs, List.reverse_singleton, List.flatten_singleton,
      takeDigestBack_digestBytes]
    show some ([beside i (lookup i) (lookup (sibling i))], rest) = _
    rw [beside_lookup]
    rfl
  | i :: j :: tl, rest, hasc => by
    have hasc' := hasc
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    rw [List.map_cons, List.map_cons, pairUp]
    split
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      have hs : levelSiblings lookup (i :: (i + 1) :: tl) = levelSiblings lookup tl := by
        unfold levelSiblings
        congr 1
        rw [List.filter_cons_of_neg (by simp [sibling_even hi]),
          List.filter_cons_of_neg (by simp [sibling_odd (show ¬ (i + 1) % 2 = 0 by omega)])]
        refine List.filter_congr fun k hk ↦ ?_
        have hk1 := hjtl k hk
        have h1 : sibling k ≠ i := by unfold sibling; split <;> omega
        have h2 : sibling k ≠ i + 1 := by unfold sibling; split <;> omega
        simp [h1, h2]
      have hp : parentsOf (i :: (i + 1) :: tl) = i / 2 :: parentsOf tl := by
        unfold parentsOf
        rw [List.map_cons, List.map_cons, List.eraseDups_cons,
          List.filter_cons_of_neg (by simp; omega), List.filter_eq_self.mpr]
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
        have := hjtl k hk
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
        omega
      rw [hs, pairUp_pruned lookup tl rest htl, Option.map_some, hp, List.map_cons,
        show 2 * (i / 2) = i by omega]
    · next hc =>
      have hsi : sibling i ∉ i :: j :: tl := by
        intro hm
        rcases List.mem_cons.mp hm with h | hm
        · exact sibling_ne i h
        · have hk : j ≤ sibling i := by
            rcases List.mem_cons.mp hm with h | hm
            · exact h.ge
            · exact (hjtl _ hm).le
          have hne : sibling i ≠ j := by
            intro h
            unfold sibling at h
            split at h
            · next hi => exact hc ⟨hi, h.symm⟩
            · omega
          unfold sibling at hk hne
          split at hk <;> omega
      have hs : levelSiblings lookup (i :: j :: tl) =
          digestBytes (lookup (sibling i)) :: levelSiblings lookup (j :: tl) := by
        unfold levelSiblings
        rw [List.filter_cons_of_pos (by simpa using hsi), List.map_cons]
        congr 2
        refine List.filter_congr fun k hk ↦ ?_
        have hki : i < k := by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hij
          · exact hitl k hk
        have hne : sibling k ≠ i := by
          intro h
          apply hsi
          have : sibling i = k := by
            unfold sibling at h ⊢
            split at h <;> split <;> omega
          rw [this]
          exact List.mem_cons_of_mem _ hk
        simp [hne]
      have hp : parentsOf (i :: j :: tl) = i / 2 :: parentsOf (j :: tl) := by
        refine parentsOf_cons_of_lt fun k hk ↦ ?_
        have hjk : j ≤ k := by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact le_rfl
          · exact (hjtl k hk).le
        by_cases hi : i % 2 = 0
        · have : j ≠ i + 1 := fun h ↦ hc ⟨hi, h⟩
          omega
        · omega
      rw [hs, List.reverse_cons, List.flatten_append, List.flatten_singleton,
        ← List.append_assoc, takeDigestBack_digestBytes]
      simp only [bind, Option.bind_some, pure]
      rw [← List.map_cons (f := fun i ↦ (i, lookup i)),
        pairUp_pruned lookup (j :: tl) rest (List.pairwise_cons.mp hasc).2, Option.bind_some, hp,
        List.map_cons, beside_lookup]
termination_by is => is.length

/-! ## The levels -/

section Climb

variable {π : KeccakState → Id KeccakState}

private theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, l.mapM f = l.map f
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_id f l]; rfl

/-- One level of the climb in `Id`: the level's pairs, their hashes, then the levels above. -/
theorem climbLevels_succ_id (π : KeccakState → Id KeccakState) (height : ℕ)
    (nodes : List (ℕ × Digest320)) (bytes : Bytes) :
    climbLevels π (height + 1) nodes bytes =
      match pairUp nodes bytes with
      | none => none
      | some (pairs, bytes) =>
        climbLevels π height (pairs.map fun p ↦ (p.1, hashPairWith π p.2.1 p.2.2)) bytes := by
  rw [climbLevels]
  rcases pairUp nodes bytes with _ | ⟨pairs, b⟩
  · rfl
  · dsimp only
    rw [mapM_id]
    rfl

/-- The positions of `h` levels up from the positions `is`. -/
def climbTop : ℕ → List ℕ → List ℕ
  | 0, is => is
  | h + 1, is => climbTop h (parentsOf is)

/-- A node of the climbed indices is the ancestor of an index. -/
theorem mem_climbTop : ∀ (h : ℕ) (is : List ℕ) (p : ℕ), p ∈ climbTop h is →
    ∃ q ∈ is, q / 2 ^ h = p
  | 0, is, p, hp => ⟨p, hp, by simp⟩
  | h + 1, is, p, hp => by
    obtain ⟨q', hq', rfl⟩ := mem_climbTop h (parentsOf is) p hp
    obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
    exact ⟨q, hq, by rw [pow_succ', Nat.div_div_eq_div_mul]⟩

/-- **A labelled tree's siblings are read back**: from the nodes at `is`, in ascending positions,
each parent on the way the hash of its children, the climb reads the levels' siblings and reaches
the labelling's nodes `h` levels up. -/
theorem climbLevels_pruned (π : KeccakState → Id KeccakState) (node : ℕ → ℕ → Digest320) :
    ∀ (h l : ℕ) (is : List ℕ) (rest : Bytes), is.Pairwise (· < ·) →
    (∀ k < h, ∀ q ∈ is, node (l + k + 1) (q / 2 ^ (k + 1)) =
      hashPairWith π (node (l + k) (2 * (q / 2 ^ (k + 1))))
        (node (l + k) (2 * (q / 2 ^ (k + 1)) + 1))) →
    climbLevels π h (is.map fun i ↦ (i, node l i))
        (rest ++ (prunedSiblings node l h is).reverse.flatten) =
      some ((climbTop h is).map fun i ↦ (i, node (l + h) i), rest)
  | 0, l, is, rest, _, _ => by simp [prunedSiblings, climbTop, climbLevels]; rfl
  | h + 1, l, is, rest, hasc, hnode => by
    have hup : ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))).map
        (fun p ↦ (p.1, hashPairWith π p.2.1 p.2.2)) =
        (parentsOf is).map fun p ↦ (p, node (l + 1) p) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      have := hnode 0 (Nat.succ_pos h) q hq
      simp only [Nat.add_zero] at this
      exact congrArg (Prod.mk (q / 2)) this.symm
    have ih := climbLevels_pruned π node h (l + 1) (parentsOf is) rest
      (parentsOf_pairwise hasc) (fun k hk q' hq' ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
        have := hnode (k + 1) (Nat.succ_lt_succ hk) q hq
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        rw [show l + 1 + k = l + (k + 1) by ring]
        exact this)
    rw [climbLevels_succ_id, prunedSiblings, List.reverse_append, List.flatten_append,
      ← List.append_assoc, pairUp_pruned (node l) is _ hasc]
    dsimp only
    rw [hup, ih, climbTop, show l + 1 + h = l + (h + 1) by ring]

end Climb

/-! ## The opening -/

/-- **`openWith` in `Id`**: the leaves, their digests, the climb, the root's check and the leaves in
query order. -/
theorem openWith_id_eq (π : KeccakState → Id KeccakState) (root : Digest320)
    (height width row : ℕ) (ps : List ℕ) (bytes : Bytes) :
    openWith π root height width row ps bytes =
      match readLeaves width row (distinctPositions ps) [] bytes with
      | none => none
      | some (leaves, bytes) =>
        match climbLevels π height
          (leaves.map fun p ↦ (p.1, hashLeafWith π p.2)) bytes with
        | none => none
        | some (top, bytes) =>
          if top.all (·.2 = root) then
            some (ps.map (fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD []), bytes)
          else none := by
  unfold openWith
  dsimp only
  split
  · next h =>
    have h' : readLeaves width row (distinctPositions ps) [] bytes = none := h
    rw [h']
    rfl
  · next leaves b h =>
    have h' : readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b) := h
    rw [h']
    dsimp only
    rw [mapM_id]
    rfl

/-- **The pruned opening of a labelled tree is accepted**: for a labelling consistent along the
paths of the positions (the leaves' nodes the hashes of the leaves, each parent the hash of its
children, the `height`-th nodes the root) and leaves of `width - row` zeros then `row` words,
`openWith` reads `prunedBytes` and returns the leaves at the positions, with the bytes before
them. -/
theorem openWith_pruned (π : KeccakState → Id KeccakState) (node : ℕ → ℕ → Digest320)
    (leafAt : ℕ → List K) (root : Digest320) (height width row : ℕ) (ps : List ℕ) (rest : Bytes)
    (hleaf : ∀ q ∈ ps, ∃ words : List K, words.length = row ∧
      leafAt q = List.replicate (width - row) 0 ++ words)
    (h0 : ∀ q ∈ ps, node 0 q = hashLeafWith π (leafAt q))
    (hnode : ∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
      hashPairWith π (node k (2 * (q / 2 ^ (k + 1)))) (node k (2 * (q / 2 ^ (k + 1)) + 1)))
    (hroot : ∀ q ∈ ps, node height (q / 2 ^ height) = root) :
    openWith π root height width row ps (rest ++ prunedBytes node leafAt height row ps) =
      some (ps.map leafAt, rest) := by
  have hasc := distinctPositions_pairwise ps
  have hmem {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := mem_distinctPositions
  have hleaves := readLeaves_pruned (width := width) (row := row) leafAt (distinctPositions ps) []
    (rest ++ (prunedSiblings node 0 height (distinctPositions ps)).reverse.flatten)
    fun q hq ↦ hleaf q (hmem.mp hq)
  have hnodes : (([] : List (ℕ × List K)) ++ (distinctPositions ps).map fun q ↦ (q, leafAt q)).map
      (fun p ↦ (p.1, hashLeafWith π p.2)) =
      (distinctPositions ps).map fun q ↦ (q, node 0 q) := by
    rw [List.nil_append, List.map_map]
    exact List.map_congr_left fun q hq ↦ congrArg (Prod.mk q) (h0 q (hmem.mp hq)).symm
  have hclimb := climbLevels_pruned π node height 0 (distinctPositions ps) rest hasc
    fun k hk q hq ↦ by simpa using hnode k hk q (hmem.mp hq)
  have htop : ((climbTop height (distinctPositions ps)).map
      fun i ↦ (i, node (0 + height) i)).all (·.2 = root) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_climbTop height _ p hp
    simpa using hroot q (hmem.mp hq)
  rw [openWith_id_eq, prunedBytes, List.reverse_append, List.flatten_append,
    ← List.append_assoc, hleaves]
  dsimp only
  rw [hnodes, hclimb]
  dsimp only
  simp only [htop, ↓reduceIte]
  refine congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl)
  have hq' := hmem.mpr hq
  have hfind : (([] : List (ℕ × List K)) ++ (distinctPositions ps).map fun q ↦ (q, leafAt q)).find?
      (·.1 = q) = some (q, leafAt q) := by
    rw [List.nil_append]
    exact find?_of_pairwise (x := (q, leafAt q)) (by simpa [Function.comp_def] using hasc)
      (List.mem_map.mpr ⟨q, hq', rfl⟩)
  rw [hfind]
  rfl

/-! ## The tree the prover builds -/

section Build

variable (π : KeccakState → Id KeccakState)

/-- Hashing one more level gives the level followed by the levels of its pair hashes. -/
theorem levelsM_succ_id (k : ℕ) (level : Array Digest320) :
    Prover.levelsM π (k + 1) level = level :: Prover.levelsM π k
      ((Array.range (2 ^ k)).map fun j ↦
        hashPairWith π (level.getD (2 * j) default) (level.getD (2 * j + 1) default)) := by
  rw [Prover.levelsM]
  rfl

/-- The first level of the levels is the leaves. -/
theorem levelsM_zero (k : ℕ) (level : Array Digest320) :
    (Prover.levelsM π k level).getD 0 #[] = level := by
  cases k <;> rfl

/-- **The levels of a tree**: entry `j` of a level is the hash of entries `2j` and `2j + 1` of the
level below. -/
theorem levelsM_node : ∀ (k : ℕ) (level : Array Digest320) (l j : ℕ), l < k → j < 2 ^ (k - l - 1) →
    ((Prover.levelsM π k level).getD (l + 1) #[]).getD j default =
      hashPairWith π (((Prover.levelsM π k level).getD l #[]).getD (2 * j) default)
        (((Prover.levelsM π k level).getD l #[]).getD (2 * j + 1) default)
  | 0, level, l, j, hl, _ => absurd hl (Nat.not_lt_zero _)
  | k + 1, level, 0, j, _, hj => by
    rw [levelsM_succ_id, List.getD_cons_succ, levelsM_zero, List.getD_cons_zero]
    simp only [Nat.sub_zero, Nat.add_sub_cancel] at hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hj)]
    simp
  | k + 1, level, l + 1, j, hl, hj => by
    rw [levelsM_succ_id, List.getD_cons_succ, List.getD_cons_succ]
    exact levelsM_node k _ l j (by omega) (by rwa [show k + 1 - (l + 1) - 1 = k - l - 1 by omega] at hj)

/-- **The tree the prover builds**, as arrays. -/
theorem buildTreeM_id (height : ℕ) (word : Word) :
    Prover.buildTreeM π height word =
      ⟨height, word, (Prover.levelsM π height
        ((Array.range (2 ^ height)).map fun x ↦ hashLeafWith π (word x))).toArray⟩ := by
  unfold Prover.buildTreeM
  have e : (Array.range (2 ^ height)).mapM (fun x ↦ hashLeafWith π (word x)) =
      (Array.range (2 ^ height)).map fun x ↦ hashLeafWith π (word x) := Array.idRun_mapM
  rw [e]
  rfl

/-- The tree has the height it was built with. -/
theorem buildTreeM_height (height : ℕ) (word : Word) :
    (Prover.buildTreeM π height word).height = height := by
  rw [buildTreeM_id]

/-- The tree has the word it was built over. -/
theorem buildTreeM_word (height : ℕ) (word : Word) :
    (Prover.buildTreeM π height word).word = word := by
  rw [buildTreeM_id]

/-- **The honest pruned opening of the tree of SHAKE256-320 is accepted**: under the root of the
tree built over `π` of a word that fits the commitment, at positions that are leaves, `openWith`
reads `Tree.openingBytes` from the back and returns the rows at the positions, in query order,
with the bytes before them. -/
theorem openWith_openingBytes {height width row : ℕ} {word : Word}
    (hw : RowShaped width row word) (ps : List ℕ) (hps : ∀ q ∈ ps, q < 2 ^ height)
    (rest : Bytes) :
    openWith π (Prover.buildTreeM π height word).root height width row ps
        (rest ++ (Prover.buildTreeM π height word).openingBytes row ps) =
      some (ps.map fun q ↦ word (q % 2 ^ height), rest) := by
  rw [buildTreeM_id, Prover.Tree.openingBytes_eq]
  obtain ⟨L, hL⟩ : ∃ L : List (Array Digest320), Prover.levelsM π height
      ((Array.range (2 ^ height)).map fun x ↦ hashLeafWith π (word x)) = L := ⟨_, rfl⟩
  rw [hL]
  have hget (l : ℕ) : L.toArray.getD l #[] = L.getD l #[] := List.getD_toArray L l #[]
  simp only [hget]
  have hL0 : L.getD 0 #[] = (Array.range (2 ^ height)).map fun x ↦ hashLeafWith π (word x) := by
    rw [← hL, levelsM_zero]
  refine openWith_pruned π (fun l i ↦ (L.getD l #[]).getD i default)
    (fun q ↦ word (q % 2 ^ height)) _ height width row ps rest
    (fun q _ ↦ hw.leaf _) (fun q hq ↦ ?_) (fun k hk q hq ↦ ?_) (fun q hq ↦ ?_)
  · have hq2 := hps q hq
    simp only [hL0, Nat.mod_eq_of_lt hq2]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (by simpa using hq2)]
    simp
  · have hq2 := hps q hq
    have hj : q / 2 ^ (k + 1) < 2 ^ (height - k - 1) := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add, show k + 1 + (height - k - 1) = height by omega]
      exact hq2
    have := levelsM_node π height ((Array.range (2 ^ height)).map fun x ↦ hashLeafWith π (word x)) k _
      hk hj
    rwa [hL] at this
  · rw [Nat.div_eq_of_lt (hps q hq)]
    rw [Prover.Tree.root, hget]

end Build

end LeanPcs

end
