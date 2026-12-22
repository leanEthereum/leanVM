/-
  LeanVM.Protocol.Pcs.Agree

  The leanPCS openings the verifier rebuilds from a proof's bytes agree wherever they meet.
-/

module

public import LeanVM.Protocol.Pcs.OpenDecode

/-!
# The rebuilt openings of leanPCS agree

The verifier opens a commitment by climbing one partial tree from the leaves it reads
(`openWithHash`): a level's nodes are paired, each pair hashed once. So every query's path is read
off the same nodes, `labelAt levels top l j` at level `l` and position `j` (`climbLevels_label`, the
sibling of leanVM's in `LeanVM.Guest.Child.Agree`).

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

/-! ## One partial tree -/

/-- The position beside `j`. -/
def besideAt (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

/-- The node at position `i` among a level's pairs. -/
def nodeIn (pairs : List (ℕ × Digest320 × Digest320)) (i : ℕ) : Digest320 :=
  match pairs.find? (·.1 = i / 2) with
  | some (_, l, r) => if i % 2 = 0 then l else r
  | none => default

/-- The node at level `l` and position `j` of the partial tree a climb builds: among the level's
pairs, or, past the levels, among the nodes reached. -/
def labelAt (levels : List (List (ℕ × Digest320 × Digest320))) (top : List (ℕ × Digest320))
    (l j : ℕ) : Digest320 :=
  match levels[l]? with
  | some pairs => nodeIn pairs j
  | none => ((top.find? (·.1 = j)).map (·.2)).getD default

/-- A position's sibling among a level's pairs is the node beside it. -/
theorem nodeIn_beside (pairs : List (ℕ × Digest320 × Digest320)) (j : ℕ) :
    nodeIn pairs (besideAt j) = siblingIn pairs j := by
  have h1 : besideAt j / 2 = j / 2 := by unfold besideAt; split <;> omega
  unfold nodeIn siblingIn
  rw [h1]
  generalize List.find? _ pairs = o
  rcases o with _ | ⟨_, l, r⟩
  · rfl
  · by_cases h : j % 2 = 0
    · have h2 : ¬ besideAt j % 2 = 0 := by
        unfold besideAt
        simp only [h, ↓reduceIte]
        omega
      simp only [h, h2, ↓reduceIte]
    · have h2 : besideAt j % 2 = 0 := by
        unfold besideAt
        simp only [h, ↓reduceIte]
        omega
      simp only [h, h2, ↓reduceIte]

/-- A node among a level's pairs. -/
theorem nodeIn_eq {nodes : List (ℕ × Digest320)} {pairs : List (ℕ × Digest320 × Digest320)}
    (hp : Paired nodes pairs) {i : ℕ} {l r : Digest320} (hm : (i / 2, l, r) ∈ pairs) :
    nodeIn pairs i = if i % 2 = 0 then l else r := by
  unfold nodeIn
  rw [show pairs.find? (·.1 = i / 2) = some (i / 2, l, r) from find?_of_pairwise hp.ascending hm]

/-- **Every node of a level in ascending positions climbs along the partial tree**: after `l`
levels it is the tree's node above it, and its `l`-th sibling is the tree's node beside that. -/
theorem climbLevels_label : ∀ (height : ℕ)
    {nodes : List (ℕ × Digest320)} {bytes : Bytes}
    {levels : List (List (ℕ × Digest320 × Digest320))} {top : List (ℕ × Digest320)} {rest : Bytes},
    (nodes.map (·.1)).Pairwise (· < ·) →
    climbLevelsWithHash (m := Id) H height nodes bytes = some (levels, top, rest) →
    ∀ i d, (i, d) ∈ nodes →
      (∀ l ≤ height, climbWithHash (m := Id) H d i ((siblingsOf levels i).take l) =
        labelAt levels top l (i / 2 ^ l)) ∧
      ∀ l < height, (siblingsOf levels i).getD l default = labelAt levels top l (besideAt (i / 2 ^ l))
  | 0, nodes, bytes, levels, top, rest, hasc, h, i, d, hm => by
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
    obtain rfl : l = 0 := by omega
    simp only [siblingsOf_nil, List.take_nil, pow_zero, Nat.div_one, labelAt, List.getElem?_nil,
      find?_of_pairwise hasc hm, Option.map_some, Option.getD_some]
    rfl
  | height + 1, nodes, bytes, levels, top, rest, hasc, h, i, d, hm => by
    rw [climbLevelsWithHash_succ_id] at h
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · rw [hpu] at h
      cases h
    rw [hpu] at h
    dsimp only at h
    rcases hr : climbLevelsWithHash (m := Id) H height
        (pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))) b0 with
      _ | ⟨levels', top', rest'⟩
    · rw [hr] at h
      cases h
    rw [hr] at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    have hp := pairUp_paired nodes bytes hasc hpu
    have hup : ((pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))).map
        (·.1)).Pairwise (· < ·) := by
      rw [List.map_map]
      exact hp.ascending
    obtain ⟨a, b, hab, hd⟩ := hp.holds i d hm
    have hpar : (i / 2, H (digestBytes a ++ digestBytes b)) ∈
        pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2)) :=
      List.mem_map.mpr ⟨_, hab, rfl⟩
    obtain ⟨ih1, ih2⟩ := climbLevels_label height hup hr _ _ hpar
    have hsib : siblingIn pairs i = if i % 2 = 0 then b else a := hp.siblingIn_eq hab
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · rcases l with _ | l
      · simp only [List.take_zero, pow_zero, Nat.div_one, labelAt, List.getElem?_cons_zero,
          nodeIn_eq hp hab, hd]
        rfl
      · have hstep : climbWithHash (m := Id) H d i
            (siblingIn pairs i :: (siblingsOf levels' (i / 2)).take l) =
            climbWithHash (m := Id) H (H (digestBytes a ++ digestBytes b)) (i / 2)
              ((siblingsOf levels' (i / 2)).take l) := by
          rw [hsib, ← hd]
          by_cases hi : i % 2 = 0 <;> simp only [climbWithHash, hi, ↓reduceIte] <;> rfl
        rw [siblingsOf_cons, List.take_succ_cons, hstep, ih1 l (by omega)]
        simp only [labelAt, List.getElem?_cons_succ, pow_succ', Nat.div_div_eq_div_mul]
    · rcases l with _ | l
      · rw [siblingsOf_cons, List.getD_cons_zero, pow_zero, Nat.div_one]
        simp only [labelAt, List.getElem?_cons_zero, nodeIn_beside]
      · rw [siblingsOf_cons, List.getD_cons_succ, ih2 l (by omega)]
        simp only [labelAt, List.getElem?_cons_succ, pow_succ', Nat.div_div_eq_div_mul]

/-- An opening read off the bytes: its leaf among the leaves read and its siblings in the partial
tree the climb builds. -/
theorem openWithHash_parts {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {ops : List Opening}
    (h : openWithHash (m := Id) H root height width row ps bytes = some (ops, rest)) :
    ∃ leaves b0 levels top b1,
      readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b0) ∧
      climbLevelsWithHash (m := Id) H height
        (leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) b0 = some (levels, top, b1) ∧
      ops = ps.map fun q ↦ ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩ := by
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
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · rw [hpu] at h
      cases h
    rw [hpu] at h
    dsimp only at h
    rcases hr : climbLevelsWithHash (m := Id) H height
        (pairs.map fun p ↦ (p.1, H (digestBytes p.2.1 ++ digestBytes p.2.2))) b0 with
      _ | ⟨levels', top', rest'⟩
    · rw [hr] at h
      cases h
    rw [hr] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rw [List.length_cons, length_of_climbLevelsWithHash height hr]

/-! ## An opening's queries agree -/

/-- An opening whose node and sibling at level `k` are the partial tree's has its parent's two
children there. -/
private theorem sides_label {levels : List (List (ℕ × Digest320 × Digest320))}
    {top : List (ℕ × Digest320)} {o : Opening} {k : ℕ}
    (hown : ownAt H o k = labelAt levels top k (o.leafIndex / 2 ^ k))
    (hsib : o.path.getD k default = labelAt levels top k (besideAt (o.leafIndex / 2 ^ k))) :
    leftAt H o k = labelAt levels top k (2 * (o.leafIndex / 2 ^ (k + 1))) ∧
      rightAt H o k = labelAt levels top k (2 * (o.leafIndex / 2 ^ (k + 1)) + 1) := by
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
    refine sides_label H ?_ (h2 k hk)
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
