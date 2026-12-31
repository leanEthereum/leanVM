module

public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Guest.Fast.Da
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts

/-!
# `da_verify`'s matrix, off the sites

`dvWitR T d L dl₀ fo` reads the DA matrix `da_verify` checks off its frame `fo`, the dictionary `d`
an argument: its words (`n_blob_g`, `weights`, `roots`, the word `8`), the row count (`gLogR`),
then each blob's frames (the blob loop's iteration, the blob, each cell loop's iteration, the cell
check) by their calls' words, each cell's `128` symbols, at the sites' cells (`daWords`; the
symbols' cells `dvSymCells` built once), the powers `g^i`, `g^h` stepped. **`dvWitR_eq`**: it is
`Fast.dvWitN` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1 LeanVM.Guest.B1.Da LeanVM.Protocol.Verifier LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

/-- The cell check's symbols' cells. -/
def dvSymCells (T : CellTabs) : List ℕ := (List.range 128).map fun j ↦ siteAt T.daWords (12 + j)

/-- The symbols of the cell whose cell-loop iteration is called on `x = g^h`, at the cells `sc`
(`dvSymCells`), the weights `w` and the blob's buffer `base`. -/
def dvCellSymsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (sc : List ℕ) (w base x : E) :
    List E :=
  let c := frR d (fn_idx% da_verify_blob_loop0) [x, w, base] []
  let cc := frR d (fn_idx% da_verify_cell) [fwR d L c (siteAt T.daWords 7)]
    [fwR d L c (siteAt T.daWords 8), fwR d L c (siteAt T.daWords 9), fwR d L c (siteAt T.daWords 10),
      fwR d L c (siteAt T.daWords 11)]
  fwList d L cc sc

/-- `n` cells' symbols, from the cell of `x = g^h` on. -/
def dvRowR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (sc : List ℕ) (w base : E) :
    E → ℕ → List E
  | _, 0 => []
  | x, n + 1 => dvCellSymsR T d L sc w base x ++ dvRowR T d L sc w base (x * gen) n

/-- Blob `i`'s row, `x = g^i`, `da_verify`'s words `a`. -/
def dvBlobRowR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (sc : List ℕ) (a : Array E) (x : E) :
    List E :=
  let lb := frR d (fn_idx% da_verify_loop0) [x, a.getD 0 0, a.getD 1 0, a.getD 2 0] []
  let b := frR d (fn_idx% da_verify_blob) [a.getD 1 0]
    [fwR d L lb (siteAt T.daWords 3), fwR d L lb (siteAt T.daWords 4), fwR d L lb (siteAt T.daWords 5)]
  dvRowR T d L sc (a.getD 1 0) (fwR d L b (siteAt T.daWords 6)) 1 128

/-- `n` blobs' rows, from blob `i` on, `x = g^i`. -/
def dvRowsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (sc : List ℕ) (a : Array E) :
    E → ℕ → List (List E)
  | _, 0 => []
  | x, n + 1 => dvBlobRowR T d L sc a x :: dvRowsR T d L sc a (x * gen) n

/-- **`da_verify`'s matrix, off its frame `fo`** (`dvWitN`). -/
def dvWitR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (dl₀ : K → Option ℕ) (fo : Option K) :
    LeanVM.Da.MatrixWitness :=
  let a := (fwList d L fo ((List.range 3).map (siteAt T.daWords))).toArray
  ⟨(dvRowsR T d L (dvSymCells T) a 1
    (min (gLogR d dl₀ (a.getD 0 0)) (guest_const% DA_MAX_ROWS))).map (·.map symbolOf)⟩

/-! ## The reader is `dvWitN` -/

theorem dvRowR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (sc : List ℕ) (w base : E)
    (m : ℕ) (f : ℕ → List E) (hf : ∀ h < m, dvCellSymsR T d L sc w base (gen ^ h) = f h) :
    ∀ n k, k + n ≤ m → dvRowR T d L sc w base (gen ^ k) n = (List.range' k n).flatMap f
  | 0, _, _ => rfl
  | n + 1, k, hk => by
    rw [dvRowR, B1.gen_pow_mul_gen, dvRowR_eq T d L sc w base m f hf n (k + 1) (by omega),
      List.range'_succ, List.flatMap_cons, hf k (by omega)]

theorem dvRowsR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (sc : List ℕ) (a : Array E)
    (r : ℕ) (f : ℕ → List E) (hf : ∀ i < r, dvBlobRowR T d L sc a (gen ^ i) = f i) :
    ∀ n k, k + n ≤ r → dvRowsR T d L sc a (gen ^ k) n = (List.range' k n).map f
  | 0, _, _ => rfl
  | n + 1, k, h => by
    rw [dvRowsR, B1.gen_pow_mul_gen, dvRowsR_eq T d L sc a r f hf n (k + 1) (by omega), List.range'_succ,
      List.map_cons, hf k (by omega)]

/-- The frame map's value `v` of function `j`'s call, `j` its own index. -/
theorem framesR_canon (d : Dict) (L : MemoryImage κ) {j : ℕ} (hj : canonIndex j = j)
    (args rets : List E) (v : ℕ) :
    framesR d L j args rets (.n v) = fwR d L (frR d j args rets) (cellOf j v) := by
  rw [framesR_n, hj]

/-- **Off the frame map's frame, the reader is `dvWitN`.** -/
theorem dvWitR_eq {d : Dict} {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec (dlR d dl₀))
    (L : MemoryImage κ) (args rets : List E) :
    dvWitR cellTabs d L dl₀ (frR d (fn_idx% da_verify) args rets) =
      dvWitN (framesR d L (fn_idx% da_verify) args rets) (framesR d L) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := daWords_head
  generalize hσ' : framesR d L (fn_idx% da_verify) args rets = σ
  generalize hfo : frR d (fn_idx% da_verify) args rets = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% da_verify) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_canon d L canon_da_verify]
  generalize ha : (fwList d L fo ((List.range 3).map (siteAt cellTabs.daWords))).toArray = a
  have ha' : ∀ k < 3, a.getD k 0 = fwR d L fo (siteAt cellTabs.daWords k) := fun k hk ↦ by
    rw [← ha, fwList_map, getD_toArray_map_range _ _ hk]
  have hrows : min (gLogR d dl₀ (a.getD 0 0)) (guest_const% DA_MAX_ROWS) = dvRows σ := by
    rw [ha' 0 (by omega), h0, ← hσ, gLogR_eq hdl]
    rfl
  unfold dvWitR dvWitN
  rw [ha]
  dsimp only
  rw [hrows, LeanVM.Da.MatrixWitness.mk.injEq]
  unfold daRows
  have hr := dvRowsR_eq cellTabs d L (dvSymCells cellTabs) a (dvRows σ)
    (fun i ↦ (List.range 128).flatMap (dvSymsPN σ (framesR d L) i)) (fun i hi ↦ ?_) (dvRows σ) 0
    (by omega)
  · rw [pow_zero] at hr
    rw [hr, ← List.range_eq_range', List.map_map]
    rfl
  unfold dvBlobRowR
  dsimp only
  have hrow := dvRowR_eq cellTabs d L (dvSymCells cellTabs) (a.getD 1 0)
    (fwR d L (frR d (fn_idx% da_verify_blob) [a.getD 1 0]
      [fwR d L (frR d (fn_idx% da_verify_loop0) [gen ^ i, a.getD 0 0, a.getD 1 0, a.getD 2 0] [])
        (siteAt cellTabs.daWords 3),
       fwR d L (frR d (fn_idx% da_verify_loop0) [gen ^ i, a.getD 0 0, a.getD 1 0, a.getD 2 0] [])
        (siteAt cellTabs.daWords 4),
       fwR d L (frR d (fn_idx% da_verify_loop0) [gen ^ i, a.getD 0 0, a.getD 1 0, a.getD 2 0] [])
        (siteAt cellTabs.daWords 5)]) (siteAt cellTabs.daWords 6))
    128 (dvSymsPN σ (framesR d L) i) (fun h hh ↦ ?_) 128 0 (by omega)
  · rw [pow_zero] at hrow
    rw [hrow, ← List.range_eq_range']
  unfold dvSymsPN
  rw [ite_eq_left ⟨hi, hh⟩]
  unfold dvCellSymsR dvSymCells cellSymsOf dvCellVN dvBlobVN dvBlobLVN
  rw [fwList_map]
  simp only [ha' 0 (by omega), ha' 1 (by omega), ha' 2 (by omega), h0, h1, h2,
    h3, h4, h5, h6, h7, h8, h9, h10, h11, ← hσ]
  refine List.map_congr_left fun j hj ↦ ?_
  rw [daWords_sym (List.mem_range.mp hj)]
  simp only [← framesR_canon d L canon_da_verify_loop0, ← framesR_canon d L canon_da_verify_blob,
    ← framesR_canon d L canon_da_blob_loop, ← framesR_canon d L canon_da_verify_cell]

end

end LeanVM.Guest.DecodeR
