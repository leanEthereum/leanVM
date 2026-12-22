module

public import ProverAsm.Mle.BitFoldColumns
public import ProverAsm.Model.KeccakGkr.Open.StepSums

/-!
# `fold_group`'s model as the code computes it

The contract states `out` as `foldGroup` (`Open/Model.lean`): the slots' byte columns folded by
`BitFold::fold_columns` with the byte tables. The code computes the AVX2 `fold_columns` with the
nibble tables, which `ProverAsm.Mle.foldColumns` models. `foldGroup_getD_eq`: the two agree, on the
columns `colsOf`, for a `BitFold` of `8 N` weights.

- `colsOf`: the columns `foldGroup` folds, as a function.
- `colsOf_eq`: byte `q` of column `j` is byte `j % 8` of the word of slot `j / 8` at step
  `stepOf q`, or zero for a column past the slots.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open LeanVM.Parameters Finset ProverAsm.Model.KeccakGkr

@[expose] public section

/-- The `N` columns `foldGroup N` folds: column `j` of slot `j / 8`, zero past the slots. -/
def colsArr (N : Nat) (cs : Array K) (n : Nat) (slots : List Nat) (start : Nat) :
    Array (Array UInt8) :=
  Array.ofFn (n := N) fun jj ↦
    if jj.val / 8 < slots.length then
      (byteColumns fun s ↦ cs.getD (slots.getD (jj.val / 8) 0 * n + start + s) 0).getD
        (jj.val % 8) #[]
    else Array.replicate 64 0

/-- Byte `q` of column `j` of `colsArr`. -/
def colsOf (N : Nat) (cs : Array K) (n : Nat) (slots : List Nat) (start : Nat) (j q : Nat) :
    UInt8 :=
  ((colsArr N cs n slots start).getD j #[]).getD q 0

end

public section

theorem foldGroup_eq (N : Nat) (fold : BitFold) (cs : Array K) (n : Nat) (slots : List Nat)
    (start : Nat) : foldGroup N fold cs n slots start = fold.foldColumns (colsArr N cs n slots start) :=
  rfl

/-- **The byte tables' fold is the nibble tables'**: row `q < 64` of `foldGroup N` of
`BitFold::new(ws)`, `8 N` weights, is row `q` of the AVX2 `fold_columns` on its columns. -/
theorem foldGroup_getD_eq (N : Nat) (ws : Array E) (hws : ws.size = 8 * N) (cs : Array K)
    (n : Nat) (slots : List Nat) (start : Nat) {q : Nat} (hq : q < 64) :
    (foldGroup N (BitFold.new ws) cs n slots start).getD q 0 =
      ProverAsm.Mle.foldColumns (ProverAsm.Mle.bitFoldNew ws) (colsOf N cs n slots start) N q := by
  rw [ProverAsm.Mle.foldColumns_eq ws _ N (by simpa [ProverAsm.Mle.block] using hq),
    ← ProverAsm.Mle.sum_subsetSum_eq_bitDot, foldGroup_eq, foldColumns_getD _ _ hq]
  have hsize : (colsArr N cs n slots start).size = N := by simp [colsArr]
  rw [hsize]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j < N := Finset.mem_range.mp hj
  rw [tables_new_getD, ite_eq_left (by rw [hws]; omega), ProverAsm.Mle.byteSums_getD _ (UInt8.toNat_lt _)]
  rfl

/-- **The columns**: byte `q < 64` of column `j < N` is byte `j % 8` of the word of slot `j / 8`
at step `stepOf q` from `start`, or zero past the slots. -/
theorem colsOf_eq (N : Nat) (cs : Array K) (n : Nat) (slots : List Nat) (start : Nat) {j q : Nat}
    (hj : j < N) (hq : q < 64) :
    colsOf N cs n slots start j q =
      if j / 8 < slots.length then
        ((cs.getD (slots.getD (j / 8) 0 * n + start + stepOf q) 0).lane >>>
          (8 * (j % 8)).toUInt64).toUInt8
      else 0 := by
  unfold colsOf colsArr
  rw [getD_ofFn_lt _ hj]
  split_ifs with hs
  · rw [byteColumns, getD_ofFn_lt _ (Nat.mod_lt _ (by decide)), getD_ofFn_lt _ hq]
  · simp [Array.getD_eq_getD_getElem?, hq]

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
