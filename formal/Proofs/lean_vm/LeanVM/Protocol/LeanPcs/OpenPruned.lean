/-
  LeanVM.Protocol.LeanPcs.OpenPruned

  The pruned opening of a labelled tree of SHAKE256-320 digests is read back: `LeanPcs.openWithHash`
  accepts its bytes and returns the tree's leaves and paths.
-/

module

public import LeanVM.Protocol.LeanPcs.OpenWithHash
public import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.LeanPcs.Shake
import LeanVM.Protocol.KeccakHash

/-!
# The pruned opening of a labelled tree of leanPCS

The sibling of `LeanVM.Protocol.OpenPruned` for leanPCS's tree of five-word digests. A labelling
`node level index` of a tree's nodes, consistent along the paths of the positions opened, has a
pruned opening (`prunedBytes`), which that module defines and reads back a level at a time for a
digest of any width.

* the bytes read back: a digest's bytes (`digestBytes_length`, `digestOfBytes_digestBytes`), a
  root's two scalars from the front (`takeRoot_toBytes_append`, `takeRoot_eq_some`);
* **`openWithHash_pruned`**: `openWithHash` accepts `prunedBytes` and returns, at each position, the
  leaf and the siblings of the labelling (`pathAt`), with the bytes before them.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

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

/-- The scalars of a root encode it. -/
theorem rootOfScalars_rootScalars (root : Digest320) :
    rootOfScalars (rootScalars root) = root := by
  obtain ⟨⟨l⟩, hl⟩ := root
  match l, hl with
  | [_, _, _, _, _], _ => rfl

/-- A scalar is `24` bytes. -/
theorem length_toBytes (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, wordBytes]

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

/-! ## The opening -/

variable (H : Bytes → Id Digest320)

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
    fun k hk q hq ↦ by simpa [digestBytes_eq_merkle] using hnode k hk q (hmem.mp hq)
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
