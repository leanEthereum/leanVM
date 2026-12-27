/-
  LeanVM.Protocol.LeanPcs.Agree

  The leanPCS openings the verifier rebuilds from a proof's bytes agree wherever they meet.
-/

module

public import LeanVM.Protocol.LeanPcs.OpenDecode

/-!
# The rebuilt openings of leanPCS agree

The verifier opens a commitment by climbing one partial tree from the leaves it reads
(`openWithHash`): a level's nodes are paired, each pair hashed once. So every query's path is read
off the same nodes, `labelAt levels top l j` at level `l` and position `j` (`climbLevels_label`, in
`LeanVM.Protocol.OpenWithHash`).

* `climbWithHash_concat`, `ownAt_eq_climb`: an opening's node at level `k` is its climb along its
  first `k` siblings;
* **`openWithHash_phaseAgrees`**: the openings of one commitment, read off the bytes, agree
  (`PhaseAgrees`): they are the paths of one pruned opening;
* `PairAgrees.tie`: two openings that agree are tied where they part, each one's sibling there the
  other's node.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

variable (H : Bytes → Id Digest320)

/-- An opening read off the bytes: its leaf among the leaves read and its siblings in the partial
tree the climb builds. -/
theorem openWithHash_parts {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {ops : List Opening}
    (h : openWithHash (m := Id) H root height width row ps bytes = some (ops, rest)) :
    ∃ leaves b0 levels top b1,
      readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b0) ∧
      climbLevelsWithHash (m := Id) H height
        (leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) b0 = some (levels, top, b1) ∧
      ops = ps.map fun q ↦
          ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩ := by
  rw [openWithHash_id_eq] at h
  rcases hl : readLeaves width row (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · rw [hl] at h
    cases h
  rw [hl] at h
  dsimp only at h
  rcases hc : climbLevelsWithHash (m := Id) H height
      (leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) b0 with _ | ⟨levels, top, b1⟩
  · rw [hc] at h
    cases h
  rw [hc] at h
  dsimp only at h
  split_ifs at h
  exact ⟨leaves, b0, levels, top, b1, rfl, hc, (Prod.mk.inj (Option.some.inj h)).1.symm⟩

/-! ## An opening's own nodes -/

/-- One step of a climb in `Id`. -/
theorem climbWithHash_cons_id (d : Digest320) (q : ℕ) (t : Digest320) (ss : List Digest320) :
    climbWithHash (m := Id) H d q (t :: ss) =
      climbWithHash (m := Id) H
        (if q % 2 = 0 then H (digestBytes d ++ digestBytes t)
          else H (digestBytes t ++ digestBytes d)) (q / 2) ss := by
  rw [climbWithHash]
  split <;> rfl

/-- A climb along one more sibling: the node reached, then hashed beside it. -/
theorem climbWithHash_concat : ∀ (ss : List Digest320) (d : Digest320) (q : ℕ) (s : Digest320),
    climbWithHash (m := Id) H d q (ss ++ [s]) =
      if q / 2 ^ ss.length % 2 = 0 then
        H (digestBytes (climbWithHash (m := Id) H d q ss) ++ digestBytes s)
      else H (digestBytes s ++ digestBytes (climbWithHash (m := Id) H d q ss))
  | [], d, q, s => by
    rw [List.nil_append, climbWithHash_cons_id, List.length_nil, pow_zero, Nat.div_one]
    split <;> rfl
  | t :: ss, d, q, s => by
    have h := climbWithHash_concat ss
      (if q % 2 = 0 then H (digestBytes d ++ digestBytes t)
        else H (digestBytes t ++ digestBytes d)) (q / 2) s
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h
    rw [List.cons_append, climbWithHash_cons_id, climbWithHash_cons_id, List.length_cons]
    exact h

/-- **An opening's node at level `k` is its climb along its first `k` siblings.** -/
theorem ownAt_eq_climb (o : Opening) : ∀ k ≤ o.path.length,
    ownAt H o k =
      climbWithHash (m := Id) H (H (o.leaf.flatMap K.toBytes)) o.leafIndex (o.path.take k)
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < o.path.length := hk
    rw [List.take_succ_eq_append_getElem hlt, climbWithHash_concat, List.length_take,
      min_eq_left hlt.le, ← ownAt_eq_climb o k hlt.le, ownAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]

/-- The levels a climb returns are as many as it climbs. -/
theorem length_of_climbLevelsWithHash : ∀ (height : ℕ) {nodes : List (ℕ × Digest320)}
    {bytes : Bytes} {levels : List (List (ℕ × Digest320 × Digest320))}
    {top : List (ℕ × Digest320)} {rest : Bytes},
    climbLevelsWithHash (m := Id) H height nodes bytes = some (levels, top, rest) →
      levels.length = height
  | 0, nodes, bytes, levels, top, rest, h => by
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | height + 1, nodes, bytes, levels, top, rest, h => by
    rw [climbLevelsWithHash_succ_id] at h
    rcases hpu : Merkle.pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · rw [hpu] at h
      cases h
    rw [hpu] at h
    dsimp only at h
    rcases hr : climbLevelsWithHash (m := Id) H height
        (pairs.map fun p ↦ (p.1, H (Merkle.digestBytes p.2.1 ++ Merkle.digestBytes p.2.2))) b0 with
      _ | ⟨levels', top', rest'⟩
    · rw [hr] at h
      cases h
    rw [hr] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rw [List.length_cons, length_of_climbLevelsWithHash height hr]

/-! ## An opening's queries agree -/

/-- An opening whose node and sibling at level `k` are a labelling's, `node` at that level, has its
parent's two children there. -/
theorem sides_node {node : ℕ → Digest320} {o : Opening} {k : ℕ}
    (hown : ownAt H o k = node (o.leafIndex / 2 ^ k))
    (hsib : o.path.getD k default = node (besideAt (o.leafIndex / 2 ^ k))) :
    leftAt H o k = node (2 * (o.leafIndex / 2 ^ (k + 1))) ∧
      rightAt H o k = node (2 * (o.leafIndex / 2 ^ (k + 1)) + 1) := by
  have hx : o.leafIndex / 2 ^ (k + 1) = o.leafIndex / 2 ^ k / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hx]
  unfold leftAt rightAt
  generalize o.leafIndex / 2 ^ k = x at hown hsib ⊢
  by_cases he : x % 2 = 0
  · rw [ite_eq_left he, ite_eq_left he, hown, hsib, besideAt, ite_eq_left he,
      show 2 * (x / 2) = x by omega]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right he, ite_eq_right he, hown, hsib, besideAt, ite_eq_right he,
      show 2 * (x / 2) = x - 1 by omega, show x - 1 + 1 = x by omega]
    exact ⟨rfl, rfl⟩

/-- **The openings of one commitment, read off the bytes, agree**: at one position they have one
leaf, and under a node two of them climb through they have the same two children, the partial
tree's. -/
theorem openWithHash_phaseAgrees {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {ops : List Opening}
    (h : openWithHash (m := Id) H root height width row ps bytes = some (ops, rest)) :
    PhaseAgrees H ops := by
  obtain ⟨leaves, b0, levels, top, b1, hl, hc, rfl⟩ := openWithHash_parts H h
  obtain ⟨new, hnew, hpos, -, -⟩ := readLeaves_eq_some _ hl
  rw [List.nil_append] at hnew
  subst hnew
  have hasc : (leaves.map (·.1)).Pairwise (· < ·) := hpos ▸ distinctPositions_pairwise ps
  have hnodes : ((leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))).map
      (·.1)).Pairwise (· < ·) := by
    rw [List.map_map]
    exact hasc
  have hlen := length_of_climbLevelsWithHash H height hc
  have key : ∀ q ∈ ps, ∀ k < height,
      leftAt H ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩ k =
          labelAt levels top k (2 * (q / 2 ^ (k + 1))) ∧
        rightAt H ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩ k =
          labelAt levels top k (2 * (q / 2 ^ (k + 1)) + 1) := by
    intro q hq k hk
    obtain ⟨⟨q', leaf⟩, hmem, rfl⟩ : ∃ p ∈ leaves, p.1 = q :=
      List.mem_map.mp (hpos ▸ mem_distinctPositions.mpr hq)
    have hfind : leaves.find? (·.1 = q') = some (q', leaf) := find?_of_pairwise hasc hmem
    have hnode : (q', H (leaf.flatMap K.toBytes)) ∈
        leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes)) :=
      List.mem_map.mpr ⟨_, hmem, rfl⟩
    obtain ⟨h1, h2⟩ := climbLevels_label H height hnodes hc _ _ hnode
    refine sides_node H (node := labelAt levels top k) ?_ (h2 k hk)
    rw [ownAt_eq_climb H _ k (by
      show k ≤ (siblingsOf levels q').length
      rw [length_siblingsOf, hlen]
      exact hk.le)]
    simp only [hfind, Option.map_some, Option.getD_some]
    exact h1 k hk.le
  intro o ho o' ho'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp ho'
  refine ⟨fun e ↦ ?_, fun k hk e ↦ ?_⟩
  · have e' : q = q' := e
    rw [e']
  · have hk' : k < height := by simpa [hlen] using hk
    obtain ⟨l1, r1⟩ := key q hq k hk'
    obtain ⟨l2, r2⟩ := key q' hq' k hk'
    have e' : q / 2 ^ (k + 1) = q' / 2 ^ (k + 1) := e
    rw [l1, r1, l2, r2, e']
    exact ⟨rfl, rfl⟩

variable {H}

/-- **Two openings that agree are tied where they part.** They part at level `t`: one node above
it, two at it. There each one's sibling is the other's node. -/
theorem PairAgrees.tie {height : ℕ} {o o' : Opening} (h : PairAgrees H height o o') {t : ℕ}
    (ht : t < height) (hpart : o.leafIndex / 2 ^ (t + 1) = o'.leafIndex / 2 ^ (t + 1))
    (hne : o.leafIndex / 2 ^ t ≠ o'.leafIndex / 2 ^ t) :
    o'.path.getD t default = ownAt H o t ∧ o.path.getD t default = ownAt H o' t := by
  obtain ⟨hl, hr⟩ := h.2 t ht hpart
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hpart
  unfold leftAt at hl
  unfold rightAt at hr
  generalize o.leafIndex / 2 ^ t = x at hpart hne hl hr
  generalize o'.leafIndex / 2 ^ t = y at hpart hne hl hr
  by_cases hx : x % 2 = 0
  · have hy : ¬ y % 2 = 0 := by omega
    rw [ite_eq_left hx, ite_eq_right hy] at hl hr
    exact ⟨hl.symm, hr⟩
  · have hy : y % 2 = 0 := by omega
    rw [ite_eq_right hx, ite_eq_left hy] at hl hr
    exact ⟨hr.symm, hl⟩

end LeanPcs

end
