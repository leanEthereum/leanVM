/-
  LeanVM.Protocol.OpenWithHashC

  What an opening with completed leaves (`openWithHashC`) gives: each query's opening passes the
  check of one opening (`Merkle.openOne`) against the root, at its completed leaf's width.
-/

module

public import LeanVM.Protocol.OpenWithHash
import Common.MonadMorphism

/-!
# An opening with completed leaves

`openWithHashC` is the opening of a commitment in the tree of digests of any width (`Merkle`), with
a completion applied to each leaf before it is hashed. The stock `openWithHash` is the opening
with the identity completion, in the tree of four-word digests (`openWithHash_eq_openWithHashC`).
Its facts are `openWithHash`'s, the leaves completed:

* `openWithHashC_some`: in `Option`, a missing answer stopping it, one opening per position, in
  order, a function of the position, its leaf the completion of the zeros then the row, each
  passing `Merkle.openOne` at its position and at its leaf's width; and what is left is a prefix
  of the bytes;
* `openWithHashC_natural`: a monad morphism commutes with it;
* `openWithHashC_induction`: a property of computations that `pure` and `bind` keep, with a count
  that adds up, holds of it at `positions.length * (1 + height)` once it holds of each hash at
  `1`.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- Open a commitment at `positions` from the back of the proof's bytes, in the tree of digests of
`w` words, as the statement's `openWith` does, with `complete q` applied to the leaf at the
position `q`, the zeros then its row, before it is hashed: the openings hold the completed
leaves. -/
def openWithHashC {m : Type → Type} [Monad m] {w : ℕ} (H : Bytes → m (Digest w)) (root : Digest w)
    (height width row : ℕ) (complete : ℕ → List K → List K) (positions : List ℕ)
    (bytes : Bytes) : m (Option (List (Merkle.Opening w) × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (ℕ × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, complete q (List.replicate (width - row) 0 ++ words))], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))
    match ← Merkle.climbLevels H height nodes bytes with
    | none => pure none
    | some (levels, top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦
          ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
            levels.zipIdx.map fun (pairs, level) ↦ Merkle.siblingIn pairs (q / 2 ^ level)⟩), bytes))
      else pure none

/-- The completed leaves an opening reads at the positions `qs`, after the leaves `acc`: each the
completion of `width - row` zeros then `row` words; and the bytes left. -/
def readLeavesC (width row : ℕ) (complete : ℕ → List K → List K) (qs : List ℕ)
    (acc : List (ℕ × List K)) (bytes : Bytes) : Option (List (ℕ × List K) × Bytes) :=
  qs.foldlM (m := Option) (init := (acc, bytes)) fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, complete q (List.replicate (width - row) 0 ++ words))], bytes)

/-- The completed leaves read are one per position, in order, each the completion of the zeros
then a row of `row` words. -/
theorem readLeavesC_eq_some {width row : ℕ} {complete : ℕ → List K → List K} :
    ∀ (qs : List ℕ) {acc leaves : List (ℕ × List K)} {bytes rest : Bytes},
      readLeavesC width row complete qs acc bytes = some (leaves, rest) →
      ∃ new : List (ℕ × List K), leaves = acc ++ new ∧ new.map (·.1) = qs ∧
        (∀ p ∈ new, ∃ words : List K, words.length = row ∧
          p.2 = complete p.1 (List.replicate (width - row) 0 ++ words)) ∧
        ∃ pre : Bytes, bytes = rest ++ pre
  | [], acc, leaves, bytes, rest, h => by
    simp only [readLeavesC, List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, rfl, by simp, [], (List.append_nil _).symm⟩
  | q :: qs, acc, leaves, bytes, rest, h => by
    simp only [readLeavesC, List.foldlM_cons, bind, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨⟨words, b0⟩, hw, rfl⟩, h⟩ := h
    obtain ⟨hlen, p0, -, rfl, -⟩ := takeRowBack_eq_some hw
    obtain ⟨new, rfl, hmap, hshape, p1, rfl⟩ := readLeavesC_eq_some qs h
    refine ⟨(q, complete q (List.replicate (width - row) 0 ++ words)) :: new, by simp,
      by simp [hmap], ?_, p1 ++ p0, by simp⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨words, hlen, rfl⟩
    · exact hshape p hp

/-- **`openWithHashC`, its pieces named**: the completed leaves, their digests, the climb, the
root's check and each position's opening. -/
theorem openWithHashC_eq {m : Type → Type} [Monad m] {w : ℕ} (H : Bytes → m (Digest w)) (root : Digest w)
    (height width row : ℕ) (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    openWithHashC H root height width row complete ps bytes =
      (match readLeavesC width row complete (distinctPositions ps) [] bytes with
      | none => pure none
      | some (leaves, bytes) => do
        let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))
        match ← Merkle.climbLevels H height nodes bytes with
        | none => pure none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            pure (some (ps.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], Merkle.siblingsOf levels q⟩), bytes))
          else pure none) :=
  rfl

section Partial

variable {w : ℕ} (H : Bytes → Option (Digest w))

/-- **An opening with completed leaves read off the bytes, every hash answered.** One opening per
position, in order, a function of the position; each at one of the positions, its leaf the
completion of `width - row` zeros then `row` words; each passing `Merkle.openOne` at its position
against the root, at its leaf's width; and what is left is a prefix of the bytes. -/
theorem openWithHashC_some {root : Digest w} {height width row : ℕ}
    {complete : ℕ → List K → List K} {ps : List ℕ} {bytes : Bytes} {ops : List (Merkle.Opening w)}
    {rest : Bytes}
    (h : openWithHashC H root height width row complete ps bytes = some (some (ops, rest))) :
    (∃ (leafAt : ℕ → List K) (pathAt : ℕ → List (Digest w)),
        ops = ps.map fun q ↦ ⟨q, leafAt q, pathAt q⟩) ∧
      (∃ post : Bytes, bytes = rest ++ post) ∧
      ∀ o ∈ ops, o.leafIndex ∈ ps ∧ (∃ words : List K, words.length = row ∧
          o.leaf = complete o.leafIndex (List.replicate (width - row) 0 ++ words)) ∧
        Merkle.openOne H root height o.leaf.length o.leafIndex o = some true := by
  rw [openWithHashC_eq] at h
  rcases hl : readLeavesC width row complete (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · simp [hl, pure] at h
  simp only [hl, bind, Option.bind_eq_some_iff] at h
  obtain ⟨nodes, hnodes, r, hr, h⟩ := h
  rcases r with _ | ⟨levels, top, rest'⟩
  · simp [pure] at h
  dsimp only at h
  split_ifs at h with htop
  swap
  · simp [pure] at h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨new, hnew, hpos, hshape, p0, rfl⟩ := readLeavesC_eq_some _ hl
  rw [List.nil_append] at hnew
  subst hnew
  obtain ⟨hidx, hleaf⟩ := leafNodes_eq_some H hnodes
  have hasc : (leaves.map (·.1)).Pairwise (· < ·) := hpos ▸ distinctPositions_pairwise ps
  obtain ⟨hlen, ⟨p1, rfl⟩, hclimb⟩ := Merkle.climbLevels_some H height (hidx ▸ hasc) hr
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
  refine ⟨hq, ⟨words, hwords, hleafEq⟩, ?_⟩
  simp only [Merkle.openOne, Merkle.length_siblingsOf, hlen, and_self, ↓reduceIte, bind, hd,
    Option.bind_some, hc, htr, pure, decide_true]

end Partial

section Natural

variable {w : ℕ} {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m (Digest w))

include hpure hbind

/-- **A monad morphism commutes with an opening with completed leaves.** -/
theorem openWithHashC_natural (root : Digest w) (height width row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes) :
    φ (openWithHashC H root height width row complete ps bytes) =
      openWithHashC (fun x ↦ φ (H x)) root height width row complete ps bytes := by
  simp only [openWithHashC_eq]
  split
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      Merkle.climbLevels_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

end Natural

section Counting

variable {w : ℕ} {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m (Digest w))
  (P : ∀ {α : Type}, m α → ℕ → Prop) (hpure : ∀ {α : Type} (a : α), P (pure a) 0)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β) (a b : ℕ),
    P x a → (∀ v, P (f v) b) → P (x >>= f) (a + b))
  (hmono : ∀ {α : Type} (x : m α) (a b : ℕ), a ≤ b → P x a → P x b)

include hpure hbind hmono

/-- **A property of computations that `pure` and `bind` keep holds of an opening with completed
leaves**, its count the hashes': at most one per position for the leaves, each the completion of
the zeros then a row, and one per position and level for the nodes, each of two digests. -/
theorem openWithHashC_induction (root : Digest w) (height width row : ℕ)
    (complete : ℕ → List K → List K) (ps : List ℕ) (bytes : Bytes)
    (hleaf : ∀ q ∈ ps, ∀ words : List K, words.length = row →
      P (H ((complete q (List.replicate (width - row) 0 ++ words)).flatMap K.toBytes)) 1)
    (hnode : ∀ l r : Digest w, P (H (Merkle.digestBytes l ++ Merkle.digestBytes r)) 1) :
    P (openWithHashC H root height width row complete ps bytes) (ps.length * (1 + height)) := by
  rw [openWithHashC_eq]
  rcases hl : readLeavesC width row complete (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · exact hmono _ _ _ (Nat.zero_le _) (hpure _)
  · obtain ⟨new, hnew, hpos, hshape, -⟩ := readLeavesC_eq_some _ hl
    rw [List.nil_append] at hnew
    subst hnew
    have hlen : leaves.length ≤ ps.length := by
      rw [← List.length_map (f := (·.1)), hpos]
      exact length_distinctPositions_le ps
    simp only
    rw [show (leaves.mapM fun (x : ℕ × List K) ↦ match x with
          | (q, leaf) => do pure (q, ← H (leaf.flatMap K.toBytes))) =
        (fun ds ↦ (leaves.map (·.1)).zip ds) <$>
          leaves.mapM fun p ↦ H (p.2.flatMap K.toBytes) from
      mapM_tagged (·.1) _ leaves, bind_map_left]
    refine hmono _ _ _ (by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ps.length height]; omega)
      (hbind _ _ leaves.length (height * ps.length + 0)
        (mapM_induction P hpure hbind hmono _ leaves fun p hp ↦ by
          obtain ⟨words, hw, he⟩ := hshape p hp
          rw [he]
          exact hleaf _ (mem_distinctPositions.mp (hpos ▸ List.mem_map_of_mem hp)) words hw)
        fun ds ↦
        hbind _ _ _ _ (Merkle.climbLevels_induction H P hpure hbind hmono hnode ps.length height
          _ b0 (by simp only [List.length_zip, List.length_map]; omega)) fun r ↦ ?_)
    split
    · exact hpure _
    · split <;> exact hpure _

end Counting

/-! ## The stock opening -/

/-- **The stock opening is the opening with the identity completion**, in the tree of four-word
digests. -/
theorem openWithHash_eq_openWithHashC {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Bytes → m Digest256) (root : Digest256) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes) :
    openWithHash H root height width row ps bytes =
      (Option.map fun r ↦ (r.1.map Merkle.Opening.stock, r.2)) <$>
        openWithHashC H root height width row (fun _ leaf ↦ leaf) ps bytes := by
  rw [openWithHash_eq, openWithHashC_eq]
  change (match readLeaves width row (distinctPositions ps) [] bytes with
    | none => pure none
    | some (leaves, bytes) => _) = _ <$> (match readLeaves width row (distinctPositions ps) [] bytes with
    | none => pure none
    | some (leaves, bytes) => _)
  rcases readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · simp
  · simp only [climbLevelsWithHash_eq, map_bind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    rcases r with _ | ⟨levels, top, rest⟩
    · simp
    · dsimp only
      split
      · simp only [siblingsOf_eq, map_pure, Option.map_some, List.map_map]
        rfl
      · simp

end LeanVM.Protocol.Compile

end
