/-
  LeanVM.Protocol.ToArkLib.Merkle

  Binary Merkle trees over an abstract hash: the root of `2^k` leaves, the authentication path of
  a leaf, and the verifier's recomputation of the root from a leaf and a path: an honest path
  climbs to the root. Candidate for ArkLib.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Merkle trees

A tree over `2^k` leaves is built level by level: the leaves are hashed by `hashLeaf`, and each
parent is `hashPair` of its two children, the left child first. The authentication path of a
leaf is the list of its siblings, leaf level first; a verifier recomputes the root by climbing
the path, placing the running node on the left at an even index and on the right at an odd one,
and compares it with the root it holds, after checking that the path has one sibling per level
of the announced depth and that the index is below the leaf count. Without the first check a
row whose bytes are two child digests opens as a leaf one level short, since nothing separates
the leaf hash from the node hash; without the second an index is read modulo the leaf count.

Nothing here depends on the hash: `rootOfPath_path`, a leaf's path climbing to the root, is an
identity of definitions.
-/

namespace LeanVM.Protocol.MerkleTree

@[expose] public section

variable {L D : Type} (hashLeaf : L → D) (hashPair : D → D → D)

/-! ## The tree -/

/-- The parents of a level of `2^(k+1)` nodes: adjacent pairs hashed, the left child first. -/
def parents {k : ℕ} (level : Vector D (2 ^ (k + 1))) : Vector D (2 ^ k) :=
  Vector.ofFn fun j ↦
    hashPair (level[2 * j.val]'(by have := j.isLt; rw [Nat.pow_succ]; omega))
      (level[2 * j.val + 1]'(by have := j.isLt; rw [Nat.pow_succ]; omega))

/-- The root of a level of `2^k` digests. -/
def rootOfLevel : (k : ℕ) → Vector D (2 ^ k) → D
  | 0, level => level[0]
  | k + 1, level => rootOfLevel k (parents hashPair level)

/-- The root of `2^k` leaves. -/
def root {k : ℕ} (leaves : Vector L (2 ^ k)) : D :=
  rootOfLevel hashPair k (leaves.map hashLeaf)

/-- The index of the node sharing a parent with node `i`: `i + 1` at an even index, `i - 1` at
an odd one (`i ^^^ 1`). -/
def sibling (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

theorem sibling_lt {k i : ℕ} (hi : i < 2 ^ (k + 1)) : sibling i < 2 ^ (k + 1) := by
  unfold sibling; rw [Nat.pow_succ] at *; split <;> omega

theorem div_two_lt {k i : ℕ} (hi : i < 2 ^ (k + 1)) : i / 2 < 2 ^ k := by
  rw [Nat.pow_succ] at hi; omega

/-- The authentication path of node `i` of a level of `2^k` nodes: its sibling at this level,
then the path of its parent. -/
def pathOfLevel : (k : ℕ) → Vector D (2 ^ k) → Fin (2 ^ k) → List D
  | 0, _, _ => []
  | k + 1, level, i =>
    level[sibling i.val]'(sibling_lt i.isLt) ::
      pathOfLevel k (parents hashPair level) ⟨i.val / 2, div_two_lt i.isLt⟩

/-- The authentication path of leaf `i`: its siblings from the leaf level up to the root. -/
def path {k : ℕ} (leaves : Vector L (2 ^ k)) (i : Fin (2 ^ k)) : List D :=
  pathOfLevel hashPair k (leaves.map hashLeaf) i

/-! ## The verifier -/

/-- Climb a path from a node at index `i`: at an even index the node is the left child of the
next node, at an odd one the right child. -/
def climb (node : D) (i : ℕ) : List D → D
  | [] => node
  | s :: rest => climb (if i % 2 = 0 then hashPair node s else hashPair s node) (i / 2) rest

/-- The root that a leaf at index `i` and a path claim. -/
def rootOfPath (leaf : L) (i : ℕ) (path : List D) : D :=
  climb hashPair (hashLeaf leaf) i path

/-- Accept a leaf at index `i` under the root of a tree of depth `k`: the path has one sibling
per level, the index is below the leaf count, and the path climbs to the root. -/
def verify [DecidableEq D] (k : ℕ) (root : D) (i : ℕ) (leaf : L) (path : List D) : Bool :=
  decide (path.length = k ∧ i < 2 ^ k ∧ rootOfPath hashLeaf hashPair leaf i path = root)

/-! ## An honest path is accepted -/

theorem getElem_parents {k : ℕ} (level : Vector D (2 ^ (k + 1))) (j : ℕ) (hj : j < 2 ^ k) :
    (parents hashPair level)[j] =
      hashPair (level[2 * j]'(by rw [Nat.pow_succ]; omega))
        (level[2 * j + 1]'(by rw [Nat.pow_succ]; omega)) := by
  simp [parents]

/-- Climbing the path of a node reaches the root of its level. -/
theorem climb_pathOfLevel :
    ∀ (k : ℕ) (level : Vector D (2 ^ k)) (i : Fin (2 ^ k)),
      climb hashPair level[i] i (pathOfLevel hashPair k level i) = rootOfLevel hashPair k level
  | 0, level, i => by
    obtain ⟨i, hi⟩ := i
    have : i = 0 := by simp at hi; omega
    subst this
    simp [pathOfLevel, climb, rootOfLevel]
  | k + 1, level, i => by
    rw [pathOfLevel, climb, rootOfLevel, ← climb_pathOfLevel k (parents hashPair level)]
    congr 1
    · simp only [Fin.getElem_fin, getElem_parents]
      unfold sibling
      split
      · simp only [show 2 * (i.val / 2) = i.val by omega]
      · simp only [show 2 * (i.val / 2) = i.val - 1 by omega, show i.val - 1 + 1 = i.val by omega]
    · rfl

/-- A path has one sibling per level. -/
theorem length_pathOfLevel :
    ∀ (k : ℕ) (level : Vector D (2 ^ k)) (i : Fin (2 ^ k)),
      (pathOfLevel hashPair k level i).length = k
  | 0, _, _ => rfl
  | k + 1, level, i => by simp [pathOfLevel, length_pathOfLevel k]

theorem length_path {k : ℕ} (leaves : Vector L (2 ^ k)) (i : Fin (2 ^ k)) :
    (path hashLeaf hashPair leaves i).length = k :=
  length_pathOfLevel hashPair k (leaves.map hashLeaf) i

/-- The path of a leaf climbs to the root of the tree. -/
theorem rootOfPath_path {k : ℕ} (leaves : Vector L (2 ^ k)) (i : Fin (2 ^ k)) :
    rootOfPath hashLeaf hashPair leaves[i] i (path hashLeaf hashPair leaves i) =
      root hashLeaf hashPair leaves := by
  have := climb_pathOfLevel hashPair k (leaves.map hashLeaf) i
  simpa [rootOfPath, path, root] using this

/-! ## The nodes of the tree -/

section Nodes

variable [Inhabited D]

/-- Node `i` of level `l` above a level of `2^k` nodes, level `0` that level itself; `default`
outside the tree. -/
def nodeOfLevel : ℕ → (k : ℕ) → Vector D (2 ^ k) → ℕ → D
  | 0, k, level, i => if h : i < 2 ^ k then level[i] else default
  | _ + 1, 0, _, _ => default
  | l + 1, k + 1, level, i => nodeOfLevel l k (parents hashPair level) i

theorem nodeOfLevel_zero {k : ℕ} (level : Vector D (2 ^ k)) {i : ℕ} (hi : i < 2 ^ k) :
    nodeOfLevel hashPair 0 k level i = level[i] := by
  simp only [nodeOfLevel, hi, ↓reduceDIte]

/-- A node of the tree is the hash of its two children. -/
theorem nodeOfLevel_succ : ∀ (l k : ℕ) (level : Vector D (2 ^ k)) (p : ℕ), l < k →
    p < 2 ^ (k - (l + 1)) →
    nodeOfLevel hashPair (l + 1) k level p =
      hashPair (nodeOfLevel hashPair l k level (2 * p)) (nodeOfLevel hashPair l k level (2 * p + 1))
  | 0, k + 1, level, p, _, hp => by
    have hp' : p < 2 ^ k := by simpa using hp
    show nodeOfLevel hashPair 0 k (parents hashPair level) p = _
    rw [nodeOfLevel_zero _ _ hp', getElem_parents,
      nodeOfLevel_zero _ _ (by rw [Nat.pow_succ]; omega),
      nodeOfLevel_zero _ _ (by rw [Nat.pow_succ]; omega)]
  | l + 1, k + 1, level, p, hl, hp => by
    show nodeOfLevel hashPair (l + 1) k (parents hashPair level) p = _
    rw [nodeOfLevel_succ l k _ p (by omega) (by simpa using hp)]
    rfl

/-- The top node of the tree is its root. -/
theorem nodeOfLevel_top : ∀ (k : ℕ) (level : Vector D (2 ^ k)),
    nodeOfLevel hashPair k k level 0 = rootOfLevel hashPair k level
  | 0, level => nodeOfLevel_zero _ _ (Nat.two_pow_pos 0)
  | k + 1, level => by
    show nodeOfLevel hashPair k k (parents hashPair level) 0 = _
    rw [nodeOfLevel_top k, rootOfLevel]

/-- A node's path is its siblings among the nodes of the tree, a level at a time. -/
theorem pathOfLevel_eq : ∀ (k : ℕ) (level : Vector D (2 ^ k)) (i : Fin (2 ^ k)),
    pathOfLevel hashPair k level i =
      (List.range k).map fun l ↦ nodeOfLevel hashPair l k level (sibling (i.val / 2 ^ l))
  | 0, _, _ => rfl
  | k + 1, level, i => by
    rw [pathOfLevel, pathOfLevel_eq k, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.pow_zero, Nat.div_one, nodeOfLevel_zero _ _ (sibling_lt i.isLt)]
    refine congrArg _ (List.map_congr_left fun l _ ↦ ?_)
    show nodeOfLevel hashPair l k (parents hashPair level) (sibling (i.val / 2 / 2 ^ l)) =
      nodeOfLevel hashPair l k (parents hashPair level) (sibling (i.val / 2 ^ (l + 1)))
    exact congrArg (fun j ↦ nodeOfLevel hashPair l k (parents hashPair level) (sibling j))
      (by rw [Nat.div_div_eq_div_mul]; exact congrArg (i.val / ·) Nat.pow_succ'.symm)

end Nodes

end
end LeanVM.Protocol.MerkleTree
