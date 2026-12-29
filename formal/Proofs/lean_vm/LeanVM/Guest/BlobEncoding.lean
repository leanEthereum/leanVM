/-
  LeanVM.Guest.BlobEncoding

  The rows LeanDA's encoder makes of blobs are codewords, which `assemble_valid` asks of them.
-/

module

public import LeanVM.Guest.AggregateNode
public import LeanVM.Protocol.Whir.Fast.NovelPoly
import Common.LeanDa.DualCode
import Mathlib.LinearAlgebra.Lagrange

/-!
# Encoded blobs are codewords

The statement describes LeanDA's encoding (`Spec/Schemes/LeanDa.lean`) and does not define it: a
blob is the evaluations on the points `0 … 2^13 - 1` of the polynomial of degree below `2^13` they
determine, limb by limb, and its row is that polynomial's evaluations on the points
`0 … 2^14 - 1`. Annex D computes them with its additive NTTs, the inverse one on the blob's points,
then the forward one on the row's.

* `encodeRow` is that computation, on the transforms that the proofs already have: `interp`, the
  inverse NTT, and `evalOn`, the prover's NTT (`Spec/Prover/Ntt.lean`).
* `encodeRow_eval`: it computes what the statement describes.
* `take_encodeRow`: so a blob is its row's first half.
* `BlobMatrix.isCodewords_of_encodeRow`: a matrix of encoded blobs meets the hypothesis of
  `assemble_valid`, because the dual codeword of every challenge is orthogonal to such evaluations
  (`LeanDa.innerProduct_dualCodewordAt_eval`, `BlobMatrix.isCodewords_of_eval`).
-/

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Whir.Fast Polynomial

@[expose] public section

/-! ## The encoder -/

/-- One limb of a row, from the blob's: the polynomial of degree below `2^13` with these values on
the points below `2^13`, evaluated on the points below `2^14`. -/
def encodeLimb (blob : Array K) : Array K := evalOn hatTable 13 1 (interp 13 blob)

/-- **LeanDA's encoder** (`encode_rows`, `crates/lean_da/src/encode.rs`), on one blob: each limb of
its symbols encoded (`encodeLimb`). -/
def encodeRow (blob : List LeanDa.Symbol) : List LeanDa.Symbol :=
  let lo := encodeLimb (blob.map (·.lo)).toArray
  let hi := encodeLimb (blob.map (·.hi)).toArray
  (List.range (2 ^ LeanDa.logM)).map fun b ↦ ⟨lo.getD b 0, hi.getD b 0⟩

/-! ## What it computes -/

/-- Interpolation on the points below `2^m`, then evaluation on those below `2^(m+R)`: both read
one polynomial of degree below `2^m`. -/
theorem exists_eval_evalOn_interp {m R : ℕ} (hm : m + R ≤ 64) {y : Array K}
    (hy : y.size = 2 ^ m) :
    ∃ P : K[X], P.degree < 2 ^ m ∧ (∀ v < 2 ^ m, y.getD v 0 = P.eval (K.ofBits v)) ∧
      ∀ p < 2 ^ (m + R), (evalOn hatTable m R (interp m y)).getD p 0 = P.eval (K.ofBits p) := by
  have hinj : Set.InjOn K.ofBits (Finset.range (2 ^ m) : Set ℕ) := K.ofBits_injOn.mono fun v hv ↦
    (Finset.mem_range.mp hv).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdeg := Lagrange.degree_interpolate_lt (fun v ↦ y.getD v 0) hinj
  rw [Finset.card_range, Nat.cast_pow, Nat.cast_ofNat] at hdeg
  have hval := fun v (hv : v < 2 ^ m) ↦
    (Lagrange.eval_interpolate_at_node (fun v ↦ y.getD v 0) hinj (Finset.mem_range.mpr hv)).symm
  refine ⟨_, hdeg, hval, fun p hp ↦ ?_⟩
  rw [evalOn_getD hm (size_interp hy).le hp, novelPoly_interp (by omega) hy hdeg hval]

/-- **The encoder computes the encoding that the statement describes**: a blob is the evaluations
on the points `0 … 2^13 - 1` of two polynomials of degree below `2^13`, one for each limb, and its
row is their evaluations on the points `0 … 2^14 - 1`. -/
theorem encodeRow_eval {blob : List LeanDa.Symbol} (h : blob.length = 2 ^ 13) :
    ∃ lo hi : K[X], lo.degree < 2 ^ 13 ∧ hi.degree < 2 ^ 13 ∧
      blob = (List.range (2 ^ 13)).map (fun b ↦
        ⟨lo.eval (LeanDa.point b), hi.eval (LeanDa.point b)⟩) ∧
      encodeRow blob = (List.range (2 ^ LeanDa.logM)).map fun b ↦
        ⟨lo.eval (LeanDa.point b), hi.eval (LeanDa.point b)⟩ := by
  obtain ⟨lo, hlo, hlo_blob, hlo_row⟩ := exists_eval_evalOn_interp (m := 13) (R := 1)
    (by norm_num) (y := (blob.map (·.lo)).toArray) (by rw [List.size_toArray, List.length_map, h])
  obtain ⟨hi, hhi, hhi_blob, hhi_row⟩ := exists_eval_evalOn_interp (m := 13) (R := 1)
    (by norm_num) (y := (blob.map (·.hi)).toArray) (by rw [List.size_toArray, List.length_map, h])
  refine ⟨lo, hi, hlo, hhi, ?_, List.map_congr_left fun b hb ↦ ?_⟩
  · refine List.ext_getElem (by rw [List.length_map, List.length_range, h]) fun b hb hb' ↦ ?_
    have hb2 : b < 2 ^ 13 := h ▸ hb
    have h1 := hlo_blob b hb2
    have h2 := hhi_blob b hb2
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some] at h1 h2
    rw [List.getElem_map, List.getElem_range, LeanDa.point, ← h1, ← h2]
  · rw [encodeLimb, encodeLimb, hlo_row b (List.mem_range.mp hb), hhi_row b (List.mem_range.mp hb)]
    rfl

/-- **The encoding is systematic**: a blob is its row's first half. -/
theorem take_encodeRow {blob : List LeanDa.Symbol} (h : blob.length = 2 ^ 13) :
    (encodeRow blob).take (2 ^ 13) = blob := by
  obtain ⟨lo, hi, -, -, hblob, hrow⟩ := encodeRow_eval h
  rw [hrow, ← List.map_take, List.take_range, Nat.min_eq_left (by rw [LeanDa.logM]; norm_num)]
  exact hblob.symm

/-! ## Its rows are codewords -/

-- Of any length, so that the elaborator does not evaluate a row's.
private theorem tabulated {α : Type} {f : ℕ → α} {n : ℕ} {l : List α}
    (h : l = (List.range n).map f) (d : α) : l.length = n ∧ ∀ i < n, l.getD i d = f i := by
  subst h
  refine ⟨by rw [List.length_map, List.length_range], fun i hi ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **Rows of evaluations are codewords**: rows whose symbols are the evaluations on the points
`0 … 2^14 - 1` of two polynomials of degree below `2^13`, one for each limb. -/
theorem BlobMatrix.isCodewords_of_eval {matrix : BlobMatrix}
    (h : ∀ row ∈ matrix.rows, ∃ lo hi : K[X], lo.degree < 2 ^ 13 ∧ hi.degree < 2 ^ 13 ∧
      row = (List.range (2 ^ LeanDa.logM)).map fun b ↦
        ⟨lo.eval (LeanDa.point b), hi.eval (LeanDa.point b)⟩) : matrix.IsCodewords := by
  intro row hr
  obtain ⟨lo, hi, hlo, hhi, hrow⟩ := h row hr
  obtain ⟨hlength, hsymbol⟩ := tabulated hrow 0
  refine ⟨hlength, fun z ↦ ?_⟩
  rw [← LeanDa.innerProduct_dualCodewordAt_eval hlo hhi z]
  exact congrArg _ (funext fun b ↦ hsymbol b b.isLt)

/-- **Encoded blobs are codewords**: the matrix whose rows are the encoder's, of blobs of `2^13`
symbols, meets the hypothesis of `assemble_valid`. -/
theorem BlobMatrix.isCodewords_of_encodeRow {matrix : BlobMatrix}
    {blobs : List (List LeanDa.Symbol)}
    (hblobs : ∀ blob ∈ blobs, blob.length = 2 ^ 13) (h : matrix.rows = blobs.map encodeRow) :
    matrix.IsCodewords := by
  refine isCodewords_of_eval fun row hr ↦ ?_
  rw [h] at hr
  obtain ⟨blob, hblob, rfl⟩ := List.mem_map.mp hr
  obtain ⟨lo, hi, hlo, hhi, -, hrow⟩ := encodeRow_eval (hblobs blob hblob)
  exact ⟨lo, hi, hlo, hhi, hrow⟩

end
end LeanVM.Aggregate
