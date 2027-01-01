/-
  LeanVM.Guest.B1.Da.Tree

  The guest's trees of three-cell digests as LeanDA's Merkle trees.
-/

module

public import Common.LeanDa.WithHash
public import LeanVM.Guest.B1.Da.Interface
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Protocol.LeanPcs.Shake
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Common.LeanDa.WithHashBridge

/-!
# The guest's trees as LeanDA's

LeanDA roots a tree over the leaves `f 0 … f (2^d - 1)` as `merkleRoot π d f`, its nodes
SHAKE256-320 of their children; the guest builds it level by level (`nodeRoot`), a node three cells
(`digestCells1`).

* `mRoot d g`: the tree over the leaves `g i`, level by level; `toBytes_mRoot`: as bytes it is
  `merkleRootWithHash`; `nodeRoot_mRoot`: it is the guest's `nodeRoot`;
* `readsAt_treeCells`: the cells of a level, node by node;
* `treeLvl leaves l`: level `l` of the tree, each node the node of two of the level below
  (`treeLvl_succ_getD`), read from a level's cells by `pair_reads`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1

@[expose] public section

/-! ## Trees of digests -/

/-- One level up a tree of digests. -/
def upD (g : ℕ → LeanPcs.Digest320) (i : ℕ) : LeanPcs.Digest320 := nodeOf (g (2 * i)) (g (2 * i + 1))

/-- The root of the tree of digests over the leaves `g 0 … g (2^d - 1)`. -/
def mRoot : ℕ → (ℕ → LeanPcs.Digest320) → LeanPcs.Digest320
  | 0, g => g 0
  | d + 1, g => mRoot d (upD g)

/-- `mRoot` is the statement's `merkleRoot`. -/
theorem mRoot_eq_merkleRoot : ∀ (d : ℕ) (g : ℕ → LeanPcs.Digest320),
    mRoot d g = LeanDa.merkleRoot keccakF1600 d g
  | 0, _ => rfl
  | d + 1, g => mRoot_eq_merkleRoot d (upD g)

theorem toBytes_mRoot (d : ℕ) (g : ℕ → LeanPcs.Digest320) :
    (mRoot d g).toRootBytes = LeanDa.merkleRootWithHash (LeanDa.hashOver keccakF1600) d
      (LeanPcs.Digest320.toRootBytes ∘ g) := by
  rw [mRoot_eq_merkleRoot]
  exact LeanDa.merkleRoot_eq _ d g

theorem nodeLevel_range (d : ℕ) (g : ℕ → LeanPcs.Digest320) :
    nodeLevel ((List.range (2 ^ (d + 1))).map g) = (List.range (2 ^ d)).map (upD g) := by
  have hlen : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  rw [nodeLevel, List.length_map, List.length_range, hlen]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have h1 : 2 * i < 2 ^ (d + 1) := by rw [pow_succ]; omega
  have h2 : 2 * i + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
    List.getElem?_range h2, Option.map_some, Option.getD_some, upD]

/-- **The guest's root is the root of the digests.** -/
theorem nodeRoot_mRoot : ∀ (d : ℕ) (g : ℕ → LeanPcs.Digest320),
    nodeRoot d ((List.range (2 ^ d)).map g) = mRoot d g
  | 0, _ => rfl
  | d + 1, g => by
    rw [nodeRoot, nodeLevel_range, nodeRoot_mRoot d, mRoot]

/-! ## A level's cells -/

theorem length_treeCells (nodes : List LeanPcs.Digest320) : (treeCells nodes).length = 3 * nodes.length := by
  induction nodes with
  | nil => rfl
  | cons a l ih =>
    rw [treeCells, List.flatMap_cons, List.length_append, ← treeCells, ih, List.length_cons,
      show (digestCells1 a).length = 3 from rfl]
    ring

/-- **The cells of a list of nodes are read node by node.** -/
theorem readsAt_treeCells {rd : Reader} : ∀ (nodes : List LeanPcs.Digest320) (p : E),
    ReadsAt rd p (treeCells nodes) ↔
      ∀ i < nodes.length, ReadsAt rd (p * gen ^ (3 * i)) (digestCells1 (nodes.getD i default))
  | [], p => by simp [treeCells, readsAt_nil]
  | a :: l, p => by
    have e : ∀ i, p * gen ^ (digestCells1 a).length * gen ^ (3 * i) = p * gen ^ (3 * (i + 1)) := fun i => by
      rw [show (digestCells1 a).length = 3 from rfl, mul_assoc, ← pow_add, show 3 + 3 * i = 3 * (i + 1) by ring]
    rw [treeCells, List.flatMap_cons, readsAt_append, ← treeCells, readsAt_treeCells l]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => rw [← e]; exact h i (by simpa using hi)
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
      rw [e]
      exact h (i + 1) (by simpa using hi)

/-! ## A tree's levels -/

/-- Level `l` of the tree over `leaves`. -/
def treeLvl (leaves : List LeanPcs.Digest320) (l : ℕ) : List LeanPcs.Digest320 := nodeLevel^[l] leaves

theorem treeLvl_succ (leaves : List LeanPcs.Digest320) (l : ℕ) :
    treeLvl leaves (l + 1) = nodeLevel (treeLvl leaves l) :=
  Function.iterate_succ_apply' _ _ _

theorem length_treeLvl {leaves : List LeanPcs.Digest320} {k : ℕ} (h : leaves.length = 2 ^ k) :
    ∀ l ≤ k, (treeLvl leaves l).length = 2 ^ (k - l)
  | 0, _ => by simp [treeLvl, h]
  | l + 1, hl => by
    rw [treeLvl_succ, nodeLevel, List.length_map, List.length_range, length_treeLvl h l (by omega),
      show k - l = (k - (l + 1)) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]

theorem nodeLevel_getD {nodes : List LeanPcs.Digest320} {p : ℕ} (hp : p < nodes.length / 2) :
    (nodeLevel nodes).getD p default =
      nodeOf (nodes.getD (2 * p) default) (nodes.getD (2 * p + 1) default) := by
  simp [nodeLevel, List.getD_eq_getElem?_getD, hp]

theorem nodeRoot_treeLvl : ∀ (k : ℕ) (nodes : List LeanPcs.Digest320),
    nodeRoot k nodes = (treeLvl nodes k).headD default
  | 0, _ => rfl
  | k + 1, nodes => by
    rw [nodeRoot, nodeRoot_treeLvl k, treeLvl, treeLvl, Function.iterate_succ_apply]

/-- A level's children `2p` and `2p + 1`, for `p` below the next level's length. -/
theorem pair_lt_length_treeLvl {leaves : List LeanPcs.Digest320} {k l p : ℕ} (h : leaves.length = 2 ^ k)
    (hl : l < k) (hp : p < 2 ^ (k - l - 1)) : 2 * p + 1 < (treeLvl leaves l).length := by
  have e : 2 ^ (k - l) = 2 * 2 ^ (k - l - 1) := by rw [← pow_succ']; congr 1; omega
  rw [length_treeLvl h l hl.le, e]
  omega

/-- Node `p` of level `l + 1` is the node of its children at level `l`. -/
theorem treeLvl_succ_getD {leaves : List LeanPcs.Digest320} {k l p : ℕ} (h : leaves.length = 2 ^ k)
    (hl : l < k) (hp : p < 2 ^ (k - l - 1)) :
    (treeLvl leaves (l + 1)).getD p default =
      nodeOf ((treeLvl leaves l).getD (2 * p) default) ((treeLvl leaves l).getD (2 * p + 1) default) := by
  have := pair_lt_length_treeLvl h hl hp
  rw [treeLvl_succ, nodeLevel_getD (by omega)]

/-- **A level's children `2p` and `2p + 1`**, read through a level loop's pointer `q·(g^p)^6`. -/
theorem pair_reads {rd : Reader} {q : E} {L : List LeanPcs.Digest320} {p : ℕ} (h : ReadsAt rd q (treeCells L))
    (hp : 2 * p + 1 < L.length) :
    ReadsAt rd (q * (gen ^ p) ^ 6) (digestCells1 (L.getD (2 * p) default)) ∧
      ReadsAt rd (q * (gen ^ p) ^ 6 * gen ^ 3) (digestCells1 (L.getD (2 * p + 1) default)) := by
  have h' := (readsAt_treeCells _ _).mp h
  refine ⟨?_, ?_⟩
  · rw [← pow_mul, show p * 6 = 3 * (2 * p) by omega]
    exact h' _ (by omega)
  · rw [← pow_mul, mul_assoc, ← pow_add, show p * 6 + 3 = 3 * (2 * p + 1) by omega]
    exact h' _ hp

end
end LeanVM.Guest.B1.Da
