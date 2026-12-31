/-
  LeanVM.Guest.B1.Da.VerifyMath

  From the digests and sums `da_verify` computes, a witness that opens its claim
  (`Da.MatrixWitness.Opens`).
-/

module

public import LeanVM.Guest.B1.Da.Nodes
public import LeanVM.Guest.B1.Da.DualMath
import LeanVM.Guest.WithHashBridge
import Common.LeanDa.Commitment
import LeanVM.ToMathlib.Finset
import Common.LeanDa.WithHashBridge
import Common.LeanDa.ReedSolomon
import Mathlib.Data.List.GetD
import LeanVM.Core.Value.Tower

/-!
# The claim `da_verify` returns is opened

Given `r` rows (`1 ≤ r ≤ LeanDa.maxRows`, padded to `2^L = LeanDa.maxRows`) and the symbols of
cell `(i, h)` (`syms i h`, `128` words of `E` with a zero limb `2`, LeanDA's symbols by their low
limbs, `symbolOf`), with every row orthogonal to the dual codeword
of `z` (`Σ_h Σ_e dualAt z (128 h + e) · sym i h e = 0`), `opens_of` builds the witness: the rows the
cells concatenate (`daRows`). It opens the root `daRoot`, the root of the tree over the blob roots
(`daTree`; `blobLeaf`: a row's tree over its cell digests `cellD`, or the padding blob root
`daPadRoot`) hashed with the row count, and `z`:
LeanDA's commitment (`LeanDa.commitCodewords`, Benedikt Wagner's LeanDA as `Common.LeanDa` transcribes
the crate) is computed level by level (`LeanDa.treeRoot_map_range`), and `dualAt` is LeanDA's dual codeword
(`dualAt_eq`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-! ## Blocks of a list -/

theorem flatMap_getD {α : Type} (f : ℕ → List α) (m : ℕ) (hf : ∀ j, (f j).length = m) (d : α) :
    ∀ n j e, j < n → e < m → ((List.range n).flatMap f).getD (m * j + e) d = (f j).getD e d
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, j, e, hj, he => by
    have hl : ((List.range n).flatMap f).length = m * n := by
      simp [List.length_flatMap, hf, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge j n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hl]; nlinarith), flatMap_getD f m hf d n j e h he]
    · obtain rfl : j = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl,
        show m * j + e - m * j = e by omega]

theorem length_flatMap_range {α : Type} (f : ℕ → List α) (m n : ℕ) (hf : ∀ j, (f j).length = m) :
    ((List.range n).flatMap f).length = n * m := by
  simp [List.length_flatMap, hf]

/-- Block `j` of a list of blocks of `m`. -/
theorem block_eq {α : Type} [Inhabited α] (f : ℕ → List α) (m : ℕ) (hf : ∀ j, (f j).length = m)
    {n j : ℕ} (hj : j < n) (d : α) : ((((List.range n).flatMap f).drop (j * m)).take m) = f j := by
  have hl := length_flatMap_range f m n hf
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hl, hf]
    have : m ≤ n * m - j * m := by
      rw [← Nat.sub_mul]; exact Nat.le_mul_of_pos_left m (by omega)
    omega
  · intro e h1 h2
    rw [hf] at h2
    rw [List.getElem_take, List.getElem_drop]
    have := flatMap_getD f m hf d n j e hj h2
    have hk : j * m + e < ((List.range n).flatMap f).length := by rw [hl]; nlinarith
    rw [← List.getD_eq_getElem _ d hk, show j * m + e = m * j + e by ring, this,
      List.getD_eq_getElem _ _ (by rw [hf]; exact h2)]

/-! ## Symbols -/

/-- **LeanDA's symbol of a word**: its low two limbs, the word itself where its limb `2` is zero. -/
def symbolOf (c : E) : LeanDa.Symbol := ⟨c.limb 0, c.limb 1⟩

theorem toE_symbolOf {c : E} (h : c.limb 2 = 0) : (symbolOf c).toE = c := (eq_ofLimbs_of_limb2 h).symm

/-- A word's symbol's entry of a list of words with zero limbs `2` is the word's entry. -/
theorem toE_getD_map {l : List E} (h : ∀ c ∈ l, c.limb 2 = 0) (b : ℕ) :
    ((l.map symbolOf).getD b 0).toE = l.getD b 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hb : l[b]? with
  | none => exact LeanDa.Symbol.toE_zero
  | some c => exact toE_symbolOf (h c (List.mem_of_getElem? hb))

/-! ## The digests -/

section
variable (r L : ℕ) (syms : ℕ → ℕ → List E)

/-- Cell `(i, h)`'s digest. -/
def cellD (i h : ℕ) : LeanPcs.Digest320 := LeanDa.shakeOver keccakF1600 (cellsBytes (syms i h))

/-- Blob `i`'s root among the padded rows: its tree over its cell digests, or the padding blob's. -/
def blobLeaf (i : ℕ) : LeanPcs.Digest320 := if i < r then mRoot 7 (cellD syms i) else daPadRoot

/-- The tree over the blob roots. -/
def daTree : LeanPcs.Digest320 := mRoot L (blobLeaf r syms)

/-- The root: the tree's, hashed with the row count (`mix_in_count`). -/
def daRoot : LeanPcs.Digest320 :=
  LeanDa.shakeOver keccakF1600 (LeanPcs.digestBytes (daTree r L syms) ++ LeanDa.countBytes r)

/-- The rows: each the concatenation of its `128` cells, as LeanDA's symbols. -/
def daRows : List (List LeanDa.Symbol) :=
  (List.range r).map fun i => ((List.range 128).flatMap (syms i)).map symbolOf

end

/-! ## The witness -/

/-- A row's term of the inner product, on words with zero limbs `2`. -/
theorem dual_mul_rowE (z : E) {l : List E} (h : ∀ c ∈ l, c.limb 2 = 0) (b : Fin (2 ^ 14)) :
    LeanDa.dualCodewordAt z b * LeanDa.rowE (fun b ↦ (l.map symbolOf).getD b 0) b = dualAt z b * l.getD b 0 := by
  rw [dualAt_eq]
  congr 1
  exact toE_getD_map h b

/-- **The witness opens the claim.** -/
theorem opens_of {r L : ℕ} {syms : ℕ → ℕ → List E} {z : E} (hr1 : 1 ≤ r)
    (hr : r ≤ LeanDa.maxRows) (hL : LeanDa.maxRows = 2 ^ L)
    (hsyms : ∀ i h, (syms i h).length = 128) (htop : ∀ i < r, ∀ h < 128, ∀ c ∈ syms i h, c.limb 2 = 0)
    (hdot : ∀ i < r, ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0) :
    (⟨daRows r syms⟩ : LeanVM.Da.MatrixWitness).Opens (daRoot r L syms) z := by
  have hrow : ∀ i, (((List.range 128).flatMap (syms i)).map symbolOf).length = 2 ^ LeanDa.logM :=
    fun i => by rw [List.length_map, length_flatMap_range _ 128 _ (hsyms i)]; rfl
  have hcell : ∀ i, ∀ h < 128, LeanDa.listCell (((List.range 128).flatMap (syms i)).map symbolOf) h =
      (syms i h).map symbolOf := fun i h hh => by
    rw [LeanDa.listCell, ← List.map_drop, ← List.map_take]
    exact congrArg _ (block_eq (syms i) 128 (hsyms i) hh 0)
  have hlen : (daRows r syms).length = r := by simp [daRows]
  have hrows : ∀ row ∈ daRows r syms, row.length = 2 ^ LeanDa.logM := by
    intro row hrow'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hrow'
    exact hrow i
  -- a row's blob root
  have hblob : ∀ i < r, LeanDa.listBlobRootWithHash (LeanDa.hashOver keccakF1600)
      (((List.range 128).flatMap (syms i)).map symbolOf) = (mRoot 7 (cellD syms i)).toRootBytes := by
    intro i hi
    have hcells : (List.range LeanDa.cellsPerRow).map (LeanDa.listCellDigestWithHash
        (LeanDa.hashOver keccakF1600) (((List.range 128).flatMap (syms i)).map symbolOf)) =
        (List.range (2 ^ 7)).map fun h => (cellD syms i h).toRootBytes := by
      refine List.map_congr_left fun h hh => ?_
      rw [LeanDa.listCellDigestWithHash, hcell i h (List.mem_range.mp hh), List.flatMap_map]
      rfl
    rw [LeanDa.listBlobRootWithHash, hcells, LeanDa.treeRoot_map_range, toBytes_mRoot]
    rfl
  refine ⟨by rw [hlen]; exact hr1, by rw [hlen]; exact hr, hrows, ?_, ?_⟩
  · -- the commitment
    have hrL : r ≤ 2 ^ L := hL ▸ hr
    apply LeanDa.toRootBytes_injective
    rw [LeanVM.Da.commitCells_keccakF1600 _ hrows (by rw [hlen]; exact hr), LeanDa.commitCodewordsWithHash,
      hlen, hL]
    have hlist : (daRows r syms).map (LeanDa.listBlobRootWithHash (LeanDa.hashOver keccakF1600)) ++
        List.replicate (2 ^ L - r) (LeanDa.paddingBlobRootWithHash (LeanDa.hashOver keccakF1600)) =
        (List.range (2 ^ L)).map fun i => (blobLeaf r syms i).toRootBytes := by
      refine List.ext_getElem (by simp [hlen]; omega) fun i h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h2
      rw [List.getElem_map, List.getElem_range, blobLeaf]
      by_cases hi : i < r
      · rw [List.getElem_append_left (by simp [hlen, hi]), List.getElem_map, ite_pos' hi, ← hblob i hi]
        simp [daRows]
      · rw [List.getElem_append_right (by simp [hlen]; omega), List.getElem_replicate, ite_neg' hi,
          paddingBlobRoot_eq_daPadRoot]
    rw [hlist, LeanDa.treeRoot_map_range, daRoot, daTree, show (fun i => (blobLeaf r syms i).toRootBytes) =
      LeanPcs.Digest320.toRootBytes ∘ blobLeaf r syms from rfl, ← toBytes_mRoot, LeanDa.toRootBytes_toList]
    rfl
  · -- orthogonality
    intro row hrow'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow'
    have hi' := List.mem_range.mp hi
    rw [LeanDa.innerProduct_eq_sum]
    have hrt : ∀ c ∈ (List.range 128).flatMap (syms i), c.limb 2 = 0 := fun c hc => by
      obtain ⟨h, hh, hc⟩ := List.mem_flatMap.mp hc
      exact htop i hi' h (List.mem_range.mp hh) c hc
    have hfun := dual_mul_rowE z hrt
    rw [Finset.sum_congr rfl fun b _ => hfun b, Fin.sum_univ_eq_sum_range (fun b => dualAt z b *
      ((List.range 128).flatMap (syms i)).getD b 0) (2 ^ 14),
      show 2 ^ 14 = 128 * 128 by norm_num, Finset.sum_range_mul 128 128]
    refine (Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun e he => ?_).trans (hdot i hi')
    have hh' := Finset.mem_range.mp hh
    have he' := Finset.mem_range.mp he
    rw [flatMap_getD (syms i) 128 (hsyms i) 0 128 h e hh' he']

end
end LeanVM.Guest.B1.Da
