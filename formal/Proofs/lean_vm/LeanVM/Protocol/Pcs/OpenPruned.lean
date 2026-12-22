/-
  LeanVM.Protocol.Pcs.OpenPruned

  The pruned opening of a labelled tree of SHAKE256-320 digests is read back: `LeanPcs.openWithHash`
  accepts its bytes and returns the tree's leaves and paths.
-/

module

public import LeanVM.Protocol.Pcs.OpenWithHash
public import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.Pcs.Shake
import LeanVM.Protocol.KeccakHash
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The pruned opening of a labelled tree of leanPCS

The sibling of `LeanVM.Protocol.OpenPruned` for leanPCS's tree of five-word digests. A labelling
`node level index` of a tree's nodes, consistent along the paths of the positions opened, has a
pruned opening, `prunedTokens`: the rows at the distinct positions, then a level at a time the
siblings no path gives (`prunedSiblings`). Its bytes, `prunedBytes`, are the tokens last first, the
verifier reading them from the back. What does not depend on the digest (`parentsOf`, `leafRows`,
`readLeaves_pruned`) is that module's.

* the bytes read back: a digest from the back (`takeDigestBack_digestBytes`), a root's two scalars
  from the front (`takeRoot_toBytes_append`, `rootBytes`, `takeRoot_rootBytes`, `takeRoot_eq_some`);
* `pairUp_pruned`: one level's siblings are read back, pairing the level's nodes;
* `climbLevelsWithHash_pruned`: the levels' siblings are read back, the climb reaching the
  labelling's top nodes;
* **`openWithHash_pruned`**: `openWithHash` accepts `prunedBytes` and returns, at each position, the
  leaf and the siblings of the labelling (`pathAt`), with the bytes before them.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open LeanVM.Prover (sibling)

/-! ## Bytes read back -/

/-- A digest has `40` bytes. -/
theorem digestBytes_length (d : Digest320) : (digestBytes d).length = 40 := by
  rw [digestBytes, length_flatMap_wordBytes, Vector.length_toList]

/-- A digest is read back off its bytes. -/
theorem digestOfBytes_digestBytes (d : Digest320) : digestOfBytes (digestBytes d) = d := by
  refine Vector.ext fun i hi ↦ ?_
  rw [digestOfBytes, Vector.getElem_ofFn, digestBytes, littleEndianLane_flatMap_wordBytes,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some,
    Vector.getElem_toList]

theorem takeDigestBack_digestBytes (d : Digest320) (rest : Bytes) :
    takeDigestBack (rest ++ digestBytes d) = some (d, rest) := by
  rw [takeDigestBack, takeBytesBack_append rest (digestBytes_length d), Option.map_some]
  dsimp only
  rw [digestOfBytes_digestBytes]

/-- The scalars of a root encode it. -/
theorem rootOfScalars_rootScalars (root : Digest320) :
    rootOfScalars (rootScalars root) = root := by
  obtain ⟨⟨l⟩, hl⟩ := root
  match l, hl with
  | [_, _, _, _, _], _ => rfl

/-- The 48 bytes a root takes in a proof: its two scalars. -/
def rootBytes (root : Digest320) : Bytes :=
  (rootScalars root).1.toBytes ++ (rootScalars root).2.toBytes

private theorem length_toBytes (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, wordBytes]

theorem length_rootBytes (root : Digest320) : (rootBytes root).length = 48 := by
  rw [rootBytes, List.length_append, length_toBytes, length_toBytes]

/-- **A root read from a proof**: it is the root its two scalars encode, they are its scalars, the
last word of the second is zero, and what is left is a suffix, 48 bytes shorter. -/
theorem takeRoot_eq_some {bytes rest : Bytes} {root : Digest320} {low high : E}
    (h : takeRoot bytes = some (root, low, high, rest)) :
    root = rootOfScalars (low, high) ∧ rootScalars root = (low, high) ∧ high.c2 = 0 ∧
      ∃ pre : Bytes, pre.length = 48 ∧ bytes = pre ++ rest := by
  simp only [takeRoot, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨low', b0⟩, h0, ⟨high', b1⟩, h1, u, hg, h⟩ := h
  have hc : high'.c2 = 0 := by
    by_contra hne
    simp [guard, hne] at hg
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨p0, hl0, rfl⟩ := takeScalar_eq_some h0
  obtain ⟨p1, hl1, rfl⟩ := takeScalar_eq_some h1
  refine ⟨rfl, ?_, hc, p0 ++ p1, by simp [hl0, hl1], by simp⟩
  rw [rootScalars]
  refine Prod.ext rfl ?_
  show E.ofLimbs high'.c0 high'.c1 0 = high'
  rw [← hc]

/-- Two scalars, the last word of the second zero, are read as the root they encode. -/
theorem takeRoot_toBytes_append (low high : E) (h : high.c2 = 0) (rest : Bytes) :
    takeRoot (low.toBytes ++ (high.toBytes ++ rest)) =
      some (rootOfScalars (low, high), low, high, rest) := by
  have hg : guard (high.c2 = 0) = some () := by simp [guard, h]
  simp only [takeRoot, takeScalar_toBytes_append, bind, Option.bind_some, hg, pure]
  rfl

/-- A root's bytes are read back, with its scalars. -/
theorem takeRoot_rootBytes (root : Digest320) (rest : Bytes) :
    takeRoot (rootBytes root ++ rest) =
      some (root, (rootScalars root).1, (rootScalars root).2, rest) := by
  have hg : guard ((rootScalars root).2.c2 = 0) = some () := by simp [guard, rootScalars]
  simp only [takeRoot, rootBytes, List.append_assoc, takeScalar_toBytes_append, bind,
    Option.bind_some, hg, pure]
  exact congrArg (fun r ↦ some (r, _)) (rootOfScalars_rootScalars root)

/-! ## The pruned opening -/

/-- One level's siblings: of each node whose sibling is not among the nodes. -/
def levelSiblings (lookup : ℕ → Digest320) (is : List ℕ) : List Bytes :=
  (is.filter fun i ↦ sibling i ∉ is).map fun i ↦ digestBytes (lookup (sibling i))

/-- The siblings of `h` levels from level `l` up, the nodes at `is`: a level at a time, the sibling
of each node that no other node gives. -/
def prunedSiblings (node : ℕ → ℕ → Digest320) : ℕ → ℕ → List ℕ → List Bytes
  | _, 0, _ => []
  | l, h + 1, is => levelSiblings (node l) is ++ prunedSiblings node (l + 1) h (parentsOf is)

/-- **The pruned opening of a labelled tree** at `positions`, in the order it is read: the last
`row` words of the leaf at each distinct position, ascending, then the siblings. -/
def prunedTokens (node : ℕ → ℕ → Digest320) (leafAt : ℕ → List K) (height row : ℕ)
    (positions : List ℕ) : List Bytes :=
  leafRows leafAt row (distinctPositions positions) ++
    prunedSiblings node 0 height (distinctPositions positions)

/-- The pruned opening's bytes: its tokens, the last read first. -/
def prunedBytes (node : ℕ → ℕ → Digest320) (leafAt : ℕ → List K) (height row : ℕ)
    (positions : List ℕ) : Bytes :=
  (prunedTokens node leafAt height row positions).reverse.flatten

/-- The path of position `q` in a labelled tree: its nodes' siblings, from the leaf up. -/
def pathAt (node : ℕ → ℕ → Digest320) (height q : ℕ) : List Digest320 :=
  (List.range height).map fun l ↦ node l (sibling (q / 2 ^ l))

/-! ## One level -/

private theorem sibling_ne (i : ℕ) : sibling i ≠ i := by unfold sibling; split <;> omega

/-- A node beside its sibling in a labelled level is its parent's two children. -/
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

private theorem map_fst_map {β : Type} (f : ℕ → β) : ∀ l : List ℕ,
    (l.map fun i ↦ (i, f i)).map (·.1) = l
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.map_cons, map_fst_map f l]

/-! ## The levels -/

/-- The pairs of `h` levels from level `l` up, the nodes at `is`, and the positions reached. -/
def prunedLevels (node : ℕ → ℕ → Digest320) :
    ℕ → ℕ → List ℕ → List (List (ℕ × Digest320 × Digest320)) × List ℕ
  | _, 0, is => ([], is)
  | l, h + 1, is =>
    (((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))) ::
        (prunedLevels node (l + 1) h (parentsOf is)).1,
      (prunedLevels node (l + 1) h (parentsOf is)).2)

theorem mem_prunedLevels_snd (node : ℕ → ℕ → Digest320) : ∀ (h l : ℕ) (is : List ℕ) (p : ℕ),
    p ∈ (prunedLevels node l h is).2 → ∃ q ∈ is, q / 2 ^ h = p
  | 0, l, is, p, hp => ⟨p, hp, by simp⟩
  | h + 1, l, is, p, hp => by
    obtain ⟨q', hq', rfl⟩ := mem_prunedLevels_snd node h (l + 1) (parentsOf is) p hp
    obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
    exact ⟨q, hq, by rw [pow_succ', Nat.div_div_eq_div_mul]⟩

variable (H : Bytes → Id Digest320)

/-- **A labelled tree's siblings are read back**: from the nodes at `is`, in ascending positions,
each parent on the way the hash of its children, the climb reads the levels' pairs and reaches the
labelling's nodes `h` levels up. -/
theorem climbLevelsWithHash_pruned (node : ℕ → ℕ → Digest320) : ∀ (h l : ℕ) (is : List ℕ)
    (rest : Bytes), is.Pairwise (· < ·) →
    (∀ k < h, ∀ q ∈ is, node (l + k + 1) (q / 2 ^ (k + 1)) =
      H (digestBytes (node (l + k) (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node (l + k) (2 * (q / 2 ^ (k + 1)) + 1)))) →
    climbLevelsWithHash (m := Id) H h (is.map fun i ↦ (i, node l i))
        (rest ++ (prunedSiblings node l h is).reverse.flatten) =
      some ((prunedLevels node l h is).1,
        (prunedLevels node l h is).2.map fun i ↦ (i, node (l + h) i), rest)
  | 0, l, is, rest, _, _ => by simp [prunedSiblings, prunedLevels, climbLevelsWithHash]; rfl
  | h + 1, l, is, rest, hasc, hnode => by
    have hup : ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))).map
        (fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))) =
        (parentsOf is).map fun p ↦ (p, node (l + 1) p) := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hp
      have := hnode 0 (Nat.succ_pos h) q hq
      simp only [Nat.add_zero] at this
      exact congrArg (Prod.mk (q / 2)) this.symm
    have ih := climbLevelsWithHash_pruned node h (l + 1) (parentsOf is) rest
      (parentsOf_pairwise hasc) (fun k hk q' hq' ↦ by
        obtain ⟨q, hq, rfl⟩ := mem_parentsOf.mp hq'
        have := hnode (k + 1) (Nat.succ_lt_succ hk) q hq
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        rw [show l + 1 + k = l + (k + 1) by ring]
        exact this)
    rw [climbLevelsWithHash_succ_id, prunedSiblings, List.reverse_append, List.flatten_append,
      ← List.append_assoc, pairUp_pruned (node l) is _ hasc]
    dsimp only
    rw [hup, ih, prunedLevels, show l + 1 + h = l + (h + 1) by ring]

/-- The path of a node among the labelled levels' pairs is its siblings in the labelling. -/
theorem siblingsOf_prunedLevels (node : ℕ → ℕ → Digest320) : ∀ (h l : ℕ) (is : List ℕ) (i : ℕ),
    is.Pairwise (· < ·) → i ∈ is →
    siblingsOf (prunedLevels node l h is).1 i =
      (List.range h).map fun k ↦ node (l + k) (sibling (i / 2 ^ k))
  | 0, l, is, i, _, _ => rfl
  | h + 1, l, is, i, hasc, hi => by
    have hpa := parentsOf_pairwise hasc
    have hmem : i / 2 ∈ parentsOf is := mem_parentsOf.mpr ⟨i, hi, rfl⟩
    have hfind : ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))).find?
        (·.1 = i / 2) = some (i / 2, node l (2 * (i / 2)), node l (2 * (i / 2) + 1)) :=
      find?_of_pairwise (x := (i / 2, node l (2 * (i / 2)), node l (2 * (i / 2) + 1)))
        (by rwa [map_fst_map]) (List.mem_map.mpr ⟨i / 2, hmem, rfl⟩)
    have hsib : siblingIn ((parentsOf is).map fun p ↦ (p, node l (2 * p), node l (2 * p + 1))) i =
        node l (sibling i) := by
      unfold siblingIn
      rw [hfind]
      dsimp only
      split
      · next h0 => rw [sibling_even h0, show 2 * (i / 2) + 1 = i + 1 by omega]
      · next h0 => rw [sibling_odd h0, show 2 * (i / 2) = i - 1 by omega]
    rw [prunedLevels, siblingsOf_cons, hsib,
      siblingsOf_prunedLevels node h (l + 1) (parentsOf is) (i / 2) hpa hmem,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, pow_zero, Nat.div_one, List.cons.injEq, true_and]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]
    rw [show l + 1 + k = l + (k + 1) by ring]

/-! ## The opening -/

/-- **The pruned opening of a labelled tree is accepted**: for a labelling consistent along the
paths of the positions (the leaves' nodes the hashes of the leaves, each parent the hash of its
children, the `height`-th nodes the root) and leaves of `width - row` zeros then `row` words,
`openWithHash` reads `prunedBytes` and returns, at each position, the leaf and the labelling's
path, with the bytes before them. -/
theorem openWithHash_pruned (node : ℕ → ℕ → Digest320) (leafAt : ℕ → List K) (root : Digest320)
    (height width row : ℕ) (ps : List ℕ) (rest : Bytes)
    (hleaf : ∀ q ∈ ps, ∃ words : List K, words.length = row ∧
      leafAt q = List.replicate (width - row) 0 ++ words)
    (h0 : ∀ q ∈ ps, node 0 q = H ((leafAt q).flatMap K.toBytes))
    (hnode : ∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
      H (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1))))
    (hroot : ∀ q ∈ ps, node height (q / 2 ^ height) = root) :
    openWithHash (m := Id) H root height width row ps
        (rest ++ prunedBytes node leafAt height row ps) =
      some (ps.map fun q ↦ ⟨q, leafAt q, pathAt node height q⟩, rest) := by
  have hasc := distinctPositions_pairwise ps
  have hmem {q : ℕ} : q ∈ distinctPositions ps ↔ q ∈ ps := mem_distinctPositions
  have hleaves := readLeaves_pruned (width := width) (row := row) leafAt (distinctPositions ps) []
    (rest ++ (prunedSiblings node 0 height (distinctPositions ps)).reverse.flatten)
    fun q hq ↦ hleaf q (hmem.mp hq)
  have hnodes : ((distinctPositions ps).map fun q ↦ (q, leafAt q)).map
      (fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) =
      (distinctPositions ps).map fun q ↦ (q, node 0 q) := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq ↦ congrArg (Prod.mk q) (h0 q (hmem.mp hq)).symm
  have hclimb := climbLevelsWithHash_pruned H node height 0 (distinctPositions ps) rest hasc
    fun k hk q hq ↦ by simpa using hnode k hk q (hmem.mp hq)
  have htop : ((prunedLevels node 0 height (distinctPositions ps)).2.map
      fun i ↦ (i, node (0 + height) i)).all (·.2 = root) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_prunedLevels_snd node height 0 _ p hp
    simpa using hroot q (hmem.mp hq)
  rw [openWithHash_id_eq, prunedBytes, prunedTokens, List.reverse_append, List.flatten_append,
    ← List.append_assoc, hleaves]
  dsimp only
  rw [List.nil_append, hnodes, hclimb]
  dsimp only
  simp only [htop, ↓reduceIte]
  refine congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl)
  have hq' := hmem.mpr hq
  have hfind : ((distinctPositions ps).map fun q ↦ (q, leafAt q)).find? (·.1 = q) =
      some (q, leafAt q) :=
    find?_of_pairwise (x := (q, leafAt q)) (by rwa [map_fst_map])
      (List.mem_map.mpr ⟨q, hq', rfl⟩)
  rw [hfind, siblingsOf_prunedLevels node height 0 _ q hasc hq']
  simp [pathAt]

end LeanPcs

end
