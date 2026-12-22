module

public import ProverAsm.Commit.X64.StandardTablesAlloc
public import NativeRustcX64.Hasher.Bytes

/-!
# `standard`'s result in memory

From words to the statement's bytes: `usizeAt_of_W` (`UsizeAt`), `ksAt_of_words` (`KsAt` of `ws.map kOf`), and
the flat index of rows end to end (`getD_flatMap_rows`), so that the vector's words (`Scaled`) are
`evalsW dim` (`evalsW_getD`) and the tables' (`TablesIn`) are `tablesW dim` (`tablesW_getD`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverAsm.Statement.Commit ProverAsm.FieldE LeanVM.Parameters
open LeanVM.Protocol.KeccakHash NativeRustcX64.Hasher

@[expose] public section

/-- **The tables** of rows below `n`: word `x` of row `j`'s 768 at word `768 j + x` of `T`. -/
def TablesIn (d : DataMem) (T : BitVec 64) (dim n : Nat) : Prop :=
  ∀ j < n, ∀ x < 768, W d (T + BitVec.ofNat 64 (8 * (768 * j + x))) ((tW dim j).getD x 0)

end

public section

/-- The lengths of rows `0` to `j - 1`. -/
private def pre {α : Type} (R : Nat → List α) (j : Nat) : Nat := ((List.range j).map fun t => (R t).length).sum

private theorem pre_succ {α : Type} (R : Nat → List α) (j : Nat) : pre R (j + 1) = pre R j + (R j).length := by
  simp [pre, List.range_succ]

private theorem pre_mono {α : Type} (R : Nat → List α) {j n : Nat} (h : j ≤ n) : pre R j ≤ pre R n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pre_succ]; omega

/-- **Entry `u` of row `j`** of rows end to end, at the sum of the lengths of the rows before. -/
theorem getD_flatMap_rows {α : Type} (R : Nat → List α) (a : α) :
    ∀ n j u, j < n → u < (R j).length →
      ((List.range n).flatMap R).getD (((List.range j).map fun t => (R t).length).sum + u) a = (R j).getD u a
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, u, hj, hu => by
    show ((List.range (n + 1)).flatMap R).getD (pre R j + u) a = _
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl : ((List.range n).flatMap R).length = pre R n := by simp [pre, List.length_flatMap]
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge j n with h | h
    · have h1 := pre_mono R (show j + 1 ≤ n from h)
      rw [pre_succ] at h1
      rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_rows R a n j u h hu
    · obtain rfl : j = n := by omega
      rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

theorem length_flatMap_rows {α : Type} (R : Nat → List α) (n : Nat) :
    ((List.range n).flatMap R).length = ((List.range n).map fun t => (R t).length).sum := by
  simp [List.length_flatMap]

/-- Row `j` of the evaluations starts at word `aOf dim j`. -/
theorem aOf_eq_pre (dim j : Nat) : aOf dim j = ((List.range j).map fun t => (evW dim t).length).sum := by
  simp only [aOf, length_evW]

theorem evalsW_getD {dim j u : Nat} (hj : j < dim) (hu : u < dim - j) :
    (evalsW dim).getD (aOf dim j + u) 0 = (evW dim j).getD u 0 := by
  rw [aOf_eq_pre, evalsW]
  exact getD_flatMap_rows (evW dim) 0 dim j u hj (by rw [length_evW]; exact hu)

theorem length_evalsW (dim : Nat) : (evalsW dim).length = aOf dim dim := by
  rw [evalsW, length_flatMap_rows, aOf_eq_pre]

theorem pre_tW (dim j : Nat) : ((List.range j).map fun t => (tW dim t).length).sum = 768 * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [length_tW]; omega

theorem tablesW_getD {dim j x : Nat} (hj : j < dim) (hx : x < 768) :
    (tablesW dim).getD (768 * j + x) 0 = (tW dim j).getD x 0 := by
  rw [← pre_tW dim j, tablesW]
  exact getD_flatMap_rows (tW dim) 0 dim j x hj (by rw [length_tW]; exact hx)

theorem length_tablesW (dim : Nat) : (tablesW dim).length = 768 * dim := by
  rw [tablesW, length_flatMap_rows, pre_tW]

/-! ## Bytes -/

theorem toBytes_kOf (w : BitVec 64) : K.toBytes (kOf w) = (List.range 8).map (byteOf w) :=
  wordBytes_ofBitVec w

/-- **Words in memory are their bytes.** -/
theorem bytesAt_words {d : DataMem} :
    ∀ (ws : List (BitVec 64)) (a : BitVec 64), (∀ g < ws.length, W d (a + BitVec.ofNat 64 (8 * g)) (ws.getD g 0)) →
      BytesAt d a ((ws.map kOf).flatMap K.toBytes)
  | [], _, _ => fun i h => absurd h (by simp)
  | w :: ws, a, h => fun i hi => by
    simp only [List.map_cons, List.flatMap_cons, toBytes_kOf] at hi ⊢
    rcases Nat.lt_or_ge i 8 with hi8 | hi8
    · rw [List.getElem_append_left (by simpa using hi8)]
      have := h 0 (by simp) i hi8
      simp only [Nat.mul_zero, BitVec.add_zero, List.getD_cons_zero] at this
      simpa using this
    · rw [List.getElem_append_right (by simpa using hi8)]
      have ih := bytesAt_words ws (a + BitVec.ofNat 64 8) (fun g hg => by
        have := h (g + 1) (by simp; omega)
        rw [show 8 * (g + 1) = 8 + 8 * g by omega, ← addr_add] at this
        simpa using this) (i - 8) (by simp [List.length_flatMap] at hi ⊢; omega)
      rw [addr_add, show 8 + (i - 8) = i by omega] at ih
      simpa using ih

/-- **`F64` words in memory**: `ws.map kOf` at `a`. -/
theorem ksAt_of_words {d : DataMem} {ws : List (BitVec 64)} {a : BitVec 64} (hnw : NoWrap a (8 * ws.length))
    (h : ∀ g < ws.length, W d (a + BitVec.ofNat 64 (8 * g)) (ws.getD g 0)) : KsAt d a (ws.map kOf) :=
  ⟨by simpa using hnw, bytesAt_words ws a h⟩

/-- **A `usize` in memory.** -/
theorem usizeAt_of_W {d : DataMem} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : W d a (BitVec.ofNat 64 n)) :
    UsizeAt d a n := by
  refine ⟨hn, fun i hi => ?_⟩
  have e : wordBytes n.toUInt64 = (List.range 8).map (byteOf (BitVec.ofNat 64 n)) := wordBytes_ofBitVec _
  simp only [e, List.length_map, List.length_range] at hi
  simp only [e, List.getElem_map, List.getElem_range]
  exact h i hi

end

end ProverAsm.Commit.X64.Standard
