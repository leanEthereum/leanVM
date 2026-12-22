/-
  LeanVM.Protocol.Pcs.OpenWithHash

  What a leanPCS opening read off the proof's bytes (`LeanPcs.openWithHash`) gives: each query's
  rebuilt opening passes the check of one opening (`LeanPcs.openOneWithHash`) against the root.
-/

module

public import LeanVM.Protocol.Pcs.RunWithHash
import Common.MonadMorphism
import Mathlib.Tactic.Ring

/-!
# A leanPCS opening read off the bytes

The sibling of `LeanVM.Protocol.OpenWithHash` for leanPCS's tree of five-word digests: the same
statements, about `LeanPcs.pairUp`, `LeanPcs.climbLevelsWithHash` and `LeanPcs.openWithHash`. What
does not depend on the digest (the bytes' reads, `readLeaves`, `distinctPositions`) is that
module's.

* the bytes: `takeDigestBack_eq_some`, `pairUp_prefix` and the opening's (`openWithHash_some`,
  `openWithHash_id`) leave a prefix;
* one level: `pairUp_paired`, the pairs of nodes in ascending positions (`Paired`);
* **the opening** in `Option`, a missing answer stopping it (`openWithHash_some`), and in `Id`
  (`openWithHash_id`): one opening per position, in order, a function of the position, its leaf
  the zeros then the row, and each passing `openOneWithHash` at its position;
* `Id`: `openOneWithHash_id_iff`, `openWithHash_id_eq` and `climbLevelsWithHash_succ_id`, the check
  of one opening, the opening and one level of its climb with no monad left;
* any monad: a monad morphism commutes with it (`openWithHash_natural`, with
  `climbWithHash_natural` and `openOneWithHash_natural`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-! ## One level -/

theorem takeDigestBack_eq_some {bytes rest : Bytes} {d : Digest320}
    (h : takeDigestBack bytes = some (d, rest)) :
    ∃ pre : Bytes, pre.length = 40 ∧ bytes = rest ++ pre := by
  unfold takeDigestBack at h
  rcases hb : takeBytesBack 40 bytes with _ | ⟨pre, rest'⟩
  · simp [hb] at h
  · simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨pre, takeBytesBack_eq_some hb⟩

/-- What is left after a level's siblings is a prefix, and the level has at most a pair per node. -/
theorem pairUp_prefix : ∀ (nodes : List (ℕ × Digest320)) (bytes : Bytes)
    {pairs : List (ℕ × Digest320 × Digest320)} {rest : Bytes},
    pairUp nodes bytes = some (pairs, rest) →
      pairs.length ≤ nodes.length ∧ ∃ post : Bytes, bytes = rest ++ post
  | [], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_rfl, [], (List.append_nil _).symm⟩
  | [(i, node)], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, hs, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨pre, -, rfl⟩ := takeDigestBack_eq_some hs
    exact ⟨le_rfl, pre, rfl⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, h => by
    rw [pairUp] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hl, pre, rfl⟩ := pairUp_prefix tl bytes hps
      exact ⟨by simp only [List.length_cons]; omega, pre, rfl⟩
    · simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p0, -, rfl⟩ := takeDigestBack_eq_some hs
      obtain ⟨hl, p1, rfl⟩ := pairUp_prefix ((j, next) :: tl) b0 hps
      exact ⟨by simp only [List.length_cons] at hl ⊢; omega, p1 ++ p0, by simp⟩
termination_by nodes => nodes.length

/-- A level's pairs over its nodes: in ascending positions, each over a node, and each node the
left or the right of the pair at its parent's position, by its own position's low bit. -/
structure Paired (nodes : List (ℕ × Digest320)) (pairs : List (ℕ × Digest320 × Digest320)) :
    Prop where
  ascending : (pairs.map (·.1)).Pairwise (· < ·)
  over : ∀ p ∈ pairs, ∃ n ∈ nodes, n.1 / 2 = p.1
  holds : ∀ i d, (i, d) ∈ nodes →
    ∃ l r, (i / 2, l, r) ∈ pairs ∧ (if i % 2 = 0 then l else r) = d

/-- The parent index of `i` is `i / 2`. -/
theorem beside_fst (i : ℕ) (node s : Digest320) : (beside i node s).1 = i / 2 := by
  unfold beside; split <;> rfl

private theorem beside_holds (i : ℕ) (node s : Digest320) :
    ∃ l r, beside i node s = (i / 2, l, r) ∧ (if i % 2 = 0 then l else r) = node := by
  unfold beside
  split
  · exact ⟨node, s, rfl, rfl⟩
  · exact ⟨s, node, rfl, rfl⟩

/-- **A level of nodes in ascending positions is paired up.** -/
theorem pairUp_paired : ∀ (nodes : List (ℕ × Digest320)) (bytes : Bytes)
    {pairs : List (ℕ × Digest320 × Digest320)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) → pairUp nodes bytes = some (pairs, rest) →
      Paired nodes pairs
  | [], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp, by simp⟩
  | [(i, node)], bytes, pairs, rest, _, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, -, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨l, r, hb, hlr⟩ := beside_holds i node s
    refine ⟨by simp, ?_, ?_⟩
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨(i, node), by simp, (beside_fst i node s).symm⟩
    · intro i' d hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
      exact ⟨l, r, by simp [hb], hlr⟩
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, hasc, h => by
    rw [pairUp] at h
    have hasc' := hasc
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hasc'
    obtain ⟨⟨hij, hitl⟩, hjtl, htl⟩ := hasc'
    split at h
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := pairUp_paired tl bytes htl hps
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun a ha ↦ ?_, ih.ascending⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨n, hn, hn2⟩ := ih.over p hp
        have := hjtl n hn
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨(i, node), by simp, rfl⟩
        · obtain ⟨n, hn, hn2⟩ := ih.over p hp
          exact ⟨n, by simp [hn], hn2⟩
      · intro i' d hm
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hm
        · exact ⟨d, next, by simp, by simp only [hi, ↓reduceIte]⟩
        · exact ⟨node, d, by simp [show (i + 1) / 2 = i / 2 by omega],
            by simp only [show ¬(i + 1) % 2 = 0 by omega, ↓reduceIte]⟩
        · obtain ⟨l, r, hlr, hd⟩ := ih.holds i' d hm
          exact ⟨l, r, by simp [hlr], hd⟩
    · next hc =>
      simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, -, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := pairUp_paired ((j, next) :: tl) b0 (List.pairwise_cons.mp hasc).2 hps
      obtain ⟨l, r, hb, hlr⟩ := beside_holds i node s
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons, beside_fst]
        refine ⟨fun a ha ↦ ?_, ih.ascending⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨n, hn, hn2⟩ := ih.over p hp
        have hin : i < n.1 := by
          rcases List.mem_cons.mp hn with rfl | hn
          · exact hij
          · exact hitl n hn
        have hjn : j ≤ n.1 := by
          rcases List.mem_cons.mp hn with rfl | hn
          · exact le_rfl
          · exact (hjtl n hn).le
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨(i, node), by simp, (beside_fst i node s).symm⟩
        · obtain ⟨n, hn, hn2⟩ := ih.over p hp
          exact ⟨n, List.mem_cons_of_mem _ hn, hn2⟩
      · intro i' d hm
        rcases List.mem_cons.mp hm with hm | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
          exact ⟨l, r, by simp [hb], hlr⟩
        · obtain ⟨l', r', hlr', hd⟩ := ih.holds i' d hm
          exact ⟨l', r', List.mem_cons_of_mem _ hlr', hd⟩
termination_by nodes => nodes.length

/-- A node's sibling among its level's pairs. -/
theorem Paired.siblingIn_eq {nodes : List (ℕ × Digest320)}
    {pairs : List (ℕ × Digest320 × Digest320)} (hp : Paired nodes pairs) {i : ℕ} {l r : Digest320}
    (hm : (i / 2, l, r) ∈ pairs) : siblingIn pairs i = if i % 2 = 0 then r else l := by
  unfold siblingIn
  rw [show pairs.find? (·.1 = i / 2) = some (i / 2, l, r) from find?_of_pairwise hp.ascending hm]


/-! ## The paths -/

@[simp] theorem siblingsOf_nil (q : ℕ) : siblingsOf [] q = [] := rfl

theorem siblingsOf_cons (pairs : List (ℕ × Digest320 × Digest320))
    (levels : List (List (ℕ × Digest320 × Digest320))) (q : ℕ) :
    siblingsOf (pairs :: levels) q = siblingIn pairs q :: siblingsOf levels (q / 2) := by
  simp only [siblingsOf, List.zipIdx_cons', List.map_cons, pow_zero, Nat.div_one, List.map_map,
    List.cons.injEq, true_and]
  refine List.map_congr_left fun ⟨p, level⟩ _ ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, id_eq, pow_succ', Nat.div_div_eq_div_mul]

@[simp] theorem length_siblingsOf (levels : List (List (ℕ × Digest320 × Digest320))) (q : ℕ) :
    (siblingsOf levels q).length = levels.length := by
  simp [siblingsOf]


/-! ## The opening, a missing answer stopping it -/

section Partial

variable (H : Bytes → Option Digest320)

/-- A list hashed element by element, each answered. -/
private theorem mapM_eq_some {α β : Type} (f : α → Option β) : ∀ (l : List α) {l' : List β},
    l.mapM f = some l' → List.Forall₂ (fun a b ↦ f a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_eq_some f l hbs)

/-- The nodes a level's pairs hash to: one per pair, at its position. -/
private theorem parents_eq_some {pairs : List (ℕ × Digest320 × Digest320)}
    {up : List (ℕ × Digest320)}
    (h : (pairs.mapM fun (i, l, r) ↦ do pure (i, ← H (digestBytes l ++ digestBytes r))) =
      some up) :
    up.map (·.1) = pairs.map (·.1) ∧
      ∀ i l r, (i, l, r) ∈ pairs → ∃ d, H (digestBytes l ++ digestBytes r) = some d ∧
          (i, d) ∈ up := by
  have hf := mapM_eq_some _ pairs h
  clear h
  induction hf with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    obtain ⟨i, l0, r0⟩ := a
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hab
    obtain ⟨d, hd, rfl⟩ := hab
    refine ⟨by simp [ih.1], fun i' l1 r1 hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl, rfl⟩ : i' = i ∧ l1 = l0 ∧ r1 = r0 := by simpa using hm
      exact ⟨d, hd, by simp⟩
    · obtain ⟨d', hd', hm'⟩ := ih.2 i' l1 r1 hm
      exact ⟨d', hd', List.mem_cons_of_mem _ hm'⟩

/-- The leaves' digests: one per leaf, at its position. -/
theorem leafNodes_eq_some {leaves : List (ℕ × List K)} {nodes : List (ℕ × Digest320)}
    (h : (leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))) = some nodes) :
    nodes.map (·.1) = leaves.map (·.1) ∧
      ∀ q leaf, (q, leaf) ∈ leaves → ∃ d, H (leaf.flatMap K.toBytes) = some d ∧ (q, d) ∈ nodes := by
  have hf := mapM_eq_some _ leaves h
  clear h
  induction hf with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    obtain ⟨q, leaf⟩ := a
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hab
    obtain ⟨d, hd, rfl⟩ := hab
    refine ⟨by simp [ih.1], fun q' leaf' hm ↦ ?_⟩
    rcases List.mem_cons.mp hm with hm | hm
    · obtain ⟨rfl, rfl⟩ : q' = q ∧ leaf' = leaf := by simpa using hm
      exact ⟨d, hd, by simp⟩
    · obtain ⟨d', hd', hm'⟩ := ih.2 q' leaf' hm
      exact ⟨d', hd', List.mem_cons_of_mem _ hm'⟩

/-- **Every node of a level in ascending positions climbs to a top node**, its path its siblings
among the levels' pairs; the levels are `height`, and what is left is a prefix. -/
theorem climbLevelsWithHash_some : ∀ (height : ℕ) {nodes : List (ℕ × Digest320)} {bytes : Bytes}
    {levels : List (List (ℕ × Digest320 × Digest320))} {top : List (ℕ × Digest320)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) →
    climbLevelsWithHash H height nodes bytes = some (some (levels, top, rest)) →
      levels.length = height ∧ (∃ post : Bytes, bytes = rest ++ post) ∧
        ∀ i d, (i, d) ∈ nodes → ∃ t, (i / 2 ^ height, t) ∈ top ∧
          climbWithHash H d i (siblingsOf levels i) = some t
  | 0, nodes, bytes, levels, top, rest, _, h => by
    simp only [climbLevelsWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, ⟨[], (List.append_nil _).symm⟩,
      fun i d hm ↦ ⟨d, by simpa using hm, rfl⟩⟩
  | height + 1, nodes, bytes, levels, top, rest, hasc, h => by
    rw [climbLevelsWithHash] at h
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · simp [hpu, pure] at h
    · simp only [hpu, bind, Option.bind_eq_some_iff] at h
      obtain ⟨up, hup, r, hr, h⟩ := h
      rcases r with _ | ⟨levels', top', rest'⟩
      · simp [pure] at h
      · simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hp := pairUp_paired nodes bytes hasc hpu
        obtain ⟨hidx, hpar⟩ := parents_eq_some H hup
        obtain ⟨hlen, ⟨p1, rfl⟩, hclimb⟩ :=
          climbLevelsWithHash_some height (hidx ▸ hp.ascending) hr
        obtain ⟨-, p0, rfl⟩ := pairUp_prefix nodes bytes hpu
        refine ⟨by simp [hlen], ⟨p1 ++ p0, by simp⟩, fun i d hm ↦ ?_⟩
        obtain ⟨l, r, hlr, hd⟩ := hp.holds i d hm
        obtain ⟨parent, hparent, hmp⟩ := hpar _ l r hlr
        obtain ⟨t, ht, hc⟩ := hclimb _ parent hmp
        refine ⟨t, by rwa [pow_succ', ← Nat.div_div_eq_div_mul], ?_⟩
        rw [siblingsOf_cons, hp.siblingIn_eq hlr, climbWithHash]
        split_ifs at hd ⊢ with hi <;> subst hd <;> simp only [hparent, bind, Option.bind_some, hc]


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
/-- A monad morphism commutes with a climb. -/
theorem climbWithHash_natural : ∀ (path : List Digest320) (node : Digest320) (q : ℕ),
    φ (climbWithHash H node q path) = climbWithHash (fun x ↦ φ (H x)) node q path
  | [], node, q => by simp only [climbWithHash, hpure]
  | s :: ss, node, q => by
    simp only [climbWithHash]
    split <;> simp only [hbind, climbWithHash_natural ss]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with the check of one opening. -/
theorem openOneWithHash_natural (root : Digest320) (height width q : ℕ) (o : Opening) :
    φ (openOneWithHash H root height width q o) =
      openOneWithHash (fun x ↦ φ (H x)) root height width q o := by
  unfold openOneWithHash
  split
  · simp only [hbind, hpure, climbWithHash_natural φ hpure hbind]
  · exact hpure _

theorem climbLevelsWithHash_natural : ∀ (height : ℕ) (nodes : List (ℕ × Digest320))
    (bytes : Bytes), φ (climbLevelsWithHash H height nodes bytes) =
      climbLevelsWithHash (fun x ↦ φ (H x)) height nodes bytes
  | 0, nodes, bytes => by simp only [climbLevelsWithHash, hpure]
  | height + 1, nodes, bytes => by
    simp only [climbLevelsWithHash]
    split
    · exact hpure _
    · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
        climbLevelsWithHash_natural height]
      refine bind_congr fun up ↦ bind_congr fun r ↦ ?_
      split <;> exact hpure _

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

private theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, l.mapM f = l.map f
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_id f l]; rfl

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

/-- One level of the climb in `Id`: the level's pairs, their hashes, then the levels above. -/
theorem climbLevelsWithHash_succ_id (height : ℕ) (nodes : List (ℕ × Digest320)) (bytes : Bytes) :
    climbLevelsWithHash (m := Id) H (height + 1) nodes bytes =
      match pairUp nodes bytes with
      | none => none
      | some (pairs, bytes) =>
        match climbLevelsWithHash (m := Id) H height
          (pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))) bytes with
        | none => none
        | some (levels, top, bytes) => some (pairs :: levels, top, bytes) := by
  rw [climbLevelsWithHash]
  rcases pairUp nodes bytes with _ | ⟨pairs, b⟩
  · rfl
  · dsimp only
    rw [mapM_id]
    rfl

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
