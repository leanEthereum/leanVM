/-
  LeanVM.Protocol.LeanPcs.OpenWithHash

  What a leanPCS opening read off the proof's bytes (`LeanPcs.openWithHash`) gives: each query's
  rebuilt opening passes the check of one opening (`LeanPcs.openOneWithHash`) against the root.
-/

module

public import LeanVM.Protocol.LeanPcs.RunWithHash
import Common.MonadMorphism

/-!
# A leanPCS opening read off the bytes

The sibling of `LeanVM.Protocol.OpenWithHash` for leanPCS's tree of five-word digests: the same
statements about `LeanPcs.openWithHash` and `LeanPcs.openOneWithHash`. What is said of a level, of
the climb and of the leaves does not depend on the opening's type and is that module's.

* **the opening** in `Option`, a missing answer stopping it (`openWithHash_some`), and in `Id`
  (`openWithHash_id`): one opening per position, in order, a function of the position, its leaf
  the zeros then the row, and each passing `openOneWithHash` at its position;
* `Id`: `openOneWithHash_id_iff` and `openWithHash_id_eq`, the check of one opening and the opening
  with no monad left;
* any monad: a monad morphism commutes with it (`openWithHash_natural`, with
  `openOneWithHash_natural`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-! ## The opening, a missing answer stopping it -/

section Partial

variable (H : Bytes → Option Digest320)

/-- **A successful `openWithHash`, its pieces named**: the leaves read, their digests, the climb
to the top nodes, each of them the root, and one opening per position. -/
theorem openWithHash_eq_some {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {bytes : Bytes} {ops : List Opening} {rest : Bytes}
    (h : openWithHash H root height width row ps bytes = some (some (ops, rest))) :
    ∃ leaves b0 nodes levels top,
      readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b0) ∧
      (leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))) = some nodes ∧
      climbLevelsWithHash H height nodes b0 = some (some (levels, top, rest)) ∧
      top.all (·.2 = root) = true ∧
      ops = ps.map fun q ↦
        ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩ := by
  rw [openWithHash_eq] at h
  rcases hl : readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · simp [hl, pure] at h
  · simp only [hl, bind, Option.bind_eq_some_iff] at h
    obtain ⟨nodes, hnodes, r, hr, h⟩ := h
    rcases r with _ | ⟨levels, top, rest'⟩
    · simp [pure] at h
    · dsimp only at h
      split_ifs at h with htop
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨leaves, b0, nodes, levels, top, rfl, hnodes, hr, htop, rfl⟩
      · simp [pure] at h

/-- **An opening read off the bytes, every hash answered.** One opening per position, in order, a
function of the position; each leaf `width - row` zeros then `row` words; each opening passes
`openOneWithHash` at its position against the root, at the leaves' width; and what is left is a
prefix of the bytes. -/
theorem openWithHash_some {root : Digest320} {height width row : ℕ} {ps : List ℕ} {bytes : Bytes}
    {ops : List Opening} {rest : Bytes}
    (h : openWithHash H root height width row ps bytes = some (some (ops, rest))) :
    (∃ (leafAt : ℕ → List K) (pathAt : ℕ → List Digest320),
        ops = ps.map fun q ↦ ⟨q, leafAt q, pathAt q⟩) ∧
      (∃ post : Bytes, bytes = rest ++ post) ∧
      ∀ o ∈ ops, (∃ words : List K, words.length = row ∧
          o.leaf = List.replicate (width - row) 0 ++ words) ∧
        openOneWithHash H root height (width - row + row) o.leafIndex o = some true := by
  obtain ⟨leaves, b0, nodes, levels, top, hl, hnodes, hr, htop, rfl⟩ := openWithHash_eq_some H h
  obtain ⟨new, hnew, hpos, hshape, p0, -, rfl⟩ := readLeaves_eq_some _ hl
  rw [List.nil_append] at hnew
  subst hnew
  obtain ⟨hidx, hleaf⟩ := leafNodes_eq_some H hnodes
  have hasc : (leaves.map (·.1)).Pairwise (· < ·) := hpos ▸ distinctPositions_pairwise ps
  obtain ⟨hlen, ⟨p1, rfl⟩, hclimb⟩ := climbLevelsWithHash_some H height (hidx ▸ hasc) hr
  refine ⟨⟨_, _, rfl⟩, ⟨p1 ++ p0, by simp⟩, fun o ho ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
  obtain ⟨⟨q', leaf⟩, hmem, rfl⟩ : ∃ p ∈ leaves, p.1 = q :=
    List.mem_map.mp (hpos ▸ mem_distinctPositions.mpr hq)
  obtain ⟨words, hwords, (hleafEq : leaf = _)⟩ := hshape _ hmem
  obtain ⟨d, hd, hdn⟩ := hleaf _ _ hmem
  obtain ⟨t, ht, hc⟩ := hclimb _ d hdn
  have htr : t = root := by simpa using List.all_eq_true.mp htop _ ht
  simp only [show leaves.find? (·.1 = q') = some (q', leaf) from find?_of_pairwise hasc hmem,
    Option.map_some, Option.getD_some]
  refine ⟨⟨words, hwords, hleafEq⟩, ?_⟩
  have hw : leaf.length = width - row + row := by simp [hleafEq, hwords]
  simp only [openOneWithHash, hw, length_siblingsOf, hlen, and_self, ↓reduceIte, bind, hd,
    Option.bind_some, hc, htr, pure, decide_true]

end Partial

/-! ## Any monad -/

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest320)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the check of one opening. -/
theorem openOneWithHash_natural (root : Digest320) (height width q : ℕ) (o : Opening) :
    φ (openOneWithHash H root height width q o) =
      openOneWithHash (fun x ↦ φ (H x)) root height width q o := by
  unfold openOneWithHash
  split
  · simp only [hbind, hpure, climbWithHash_natural φ hpure hbind]
  · exact hpure _

/-- **A monad morphism commutes with an opening.** -/
theorem openWithHash_natural (root : Digest320) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes) : φ (openWithHash H root height width row ps bytes) =
      openWithHash (fun x ↦ φ (H x)) root height width row ps bytes := by
  simp only [openWithHash_eq]
  split
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      climbLevelsWithHash_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

end Natural

/-- **An opening read off the bytes in `Id`**: `openWithHash_some`, with every hash answered. -/
theorem openWithHash_id (H : Bytes → Id Digest320) {root : Digest320} {height width row : ℕ}
    {ps : List ℕ} {bytes : Bytes} {ops : List Opening} {rest : Bytes}
    (h : openWithHash (m := Id) H root height width row ps bytes = some (ops, rest)) :
    (∃ (leafAt : ℕ → List K) (pathAt : ℕ → List Digest320),
        ops = ps.map fun q ↦ ⟨q, leafAt q, pathAt q⟩) ∧
      (∃ post : Bytes, bytes = rest ++ post) ∧
      ∀ o ∈ ops, (∃ words : List K, words.length = row ∧
          o.leaf = List.replicate (width - row) 0 ++ words) ∧
        openOneWithHash (m := Id) H root height (width - row + row) o.leafIndex o = true := by
  have hn := openWithHash_natural (m := Id) (n := Option) (fun x ↦ some x) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) H root height width row ps bytes
  rw [h] at hn
  obtain ⟨hf, hs, ho⟩ := openWithHash_some _ hn.symm
  refine ⟨hf, hs, fun o hm ↦ ⟨(ho o hm).1, ?_⟩⟩
  have h1 := openOneWithHash_natural (m := Id) (n := Option) (fun x ↦ some x) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) H root height (width - row + row) o.leafIndex o
  exact Option.some.inj (h1.trans (ho o hm).2)

/-! ## In `Id` -/

section InId

variable (H : Bytes → Id Digest320)

/-- **The check of one opening in `Id`**: its leaf's width, its path's length, and its path's climb
from its leaf's digest to the root. -/
theorem openOneWithHash_id_iff {root : Digest320} {height width q : ℕ} {o : Opening} :
    openOneWithHash (m := Id) H root height width q o = true ↔
      o.leaf.length = width ∧ o.path.length = height ∧
        climbWithHash (m := Id) H (H (o.leaf.flatMap K.toBytes)) q o.path = root := by
  unfold openOneWithHash
  split
  · next hs =>
    simp only [hs, true_and]
    show decide ((climbWithHash (m := Id) H (H (o.leaf.flatMap K.toBytes)) q o.path).toList =
      root.toList) = true ↔ _
    rw [decide_eq_true_eq, Vector.toList_inj]
  · next hs =>
    show false = true ↔ _
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd ⟨h.1, h.2.1⟩ hs⟩

/-- **`openWithHash` in `Id`**: the leaves, their digests, the climb, the root's check and each
position's opening. -/
theorem openWithHash_id_eq (root : Digest320) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes) :
    openWithHash (m := Id) H root height width row ps bytes =
      match readLeaves width row (distinctPositions ps) [] bytes with
      | none => none
      | some (leaves, bytes) =>
        match climbLevelsWithHash (m := Id) H height
          (leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) bytes with
        | none => none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            some (ps.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩), bytes)
          else none := by
  rw [openWithHash_eq]
  rcases readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b⟩
  · rfl
  · dsimp only
    rw [mapM_id]
    rfl

end InId

end LeanPcs

end
