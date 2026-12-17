/-
  LeanVM.Protocol.ToArkLib.Merkle

  Binary Merkle trees over an abstract hash: the root of `2^k` leaves, the authentication path of
  a leaf, and the nodes of the tree. Candidate for ArkLib.
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Merkle trees

A tree over `2^k` leaves is built level by level: the leaves are hashed by `hashLeaf`, and each
parent is `hashPair` of its two children, the left child first. The authentication path of a
leaf is the list of its siblings, leaf level first.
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

/-! ## The parents -/

theorem getElem_parents {k : ℕ} (level : Vector D (2 ^ (k + 1))) (j : ℕ) (hj : j < 2 ^ k) :
    (parents hashPair level)[j] =
      hashPair (level[2 * j]'(by rw [Nat.pow_succ]; omega))
        (level[2 * j + 1]'(by rw [Nat.pow_succ]; omega)) := by
  simp [parents]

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
