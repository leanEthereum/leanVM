module

public import LeanVM.Guest.DecodeR.Cells
import LeanVM.ToMathlib.List
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# leanXMSS's signature, off the sites

`xmssSigR T d L fo` reads the leanXMSS signature `main_loop2`'s iteration checks off its
frame `fo`, the dictionary `d` an argument: the windows', randomizer's and digits' words (the
exponents of the windows and digits off the lane table, `logGTR`), then each
chain's start at the arm its group's digit takes (`xmssStartCells`), each level's sibling (one
cell at every arm), at the sites' cells (`Sites/Inventory.lean`). **`xmssSigR_eq`**: it is
`Fast.xmssSigOfN` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1.Sig

@[expose] public section

variable {κ : ℕ}

/-- Chain `q`'s start, at the arm its group's digit takes (`ks`: the digits' exponents). -/
def xmssStartCells (T : CellTabs) (ks : List ℕ) : List ℕ :=
  (List.range 64).map fun q ↦ siteAt T.xmssStartsCls (9 * (q / 4) +
    siteAt T.xmssStartsIds (256 * (4 * lxTabIdx (q / 4) + q % 4) + ks.getD (q / 4) 0))

/-- **leanXMSS's signature, off `main_loop2`'s frame `fo`** (`xmssSigOfN`). -/
def xmssSigR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    LeanXmss.SignatureFields :=
  let kw := logGTList d 256 (fwList d L fo (siteList T.xmssWins 4))
  let rhos := (fwList d L fo (siteList T.xmssRhos 1)).toArray
  let ks := logGTList d 256 (fwList d L fo (siteList T.xmssDigits 16))
  let starts := (fwList d L fo (xmssStartCells T ks)).toArray
  let sibs := (fwList d L fo (siteList T.xmssSibs 32)).toArray
  ⟨⟨lxLeafOf kw, lxLeafOf_lt kw⟩, xv (rhos.getD 0 0), fun i ↦ xv (starts.getD i.val 0),
    fun l ↦ xv (sibs.getD l.val 0)⟩

/-! ## The reader is `xmssSigOfN` -/

/-- **Off the frame map's frame, the reader is `xmssSigOfN`**, the lane table holding the first
`256` powers (`Lanes256`). -/
theorem xmssSigR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    xmssSigR cellTabs d L (frR d (fn_idx% main_loop2) args []) =
      xmssSigOfN (framesR d L (fn_idx% main_loop2) args []) := by
  have hg : (logGTR d · 256) = (logGTWith gLanes · 256) :=
    funext (hl.logGTR_eq le_rfl)
  generalize hσ' : framesR d L (fn_idx% main_loop2) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop2) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop2) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_xmss]
  have hkw : (fwList d L fo (siteList cellTabs.xmssWins 4)).map (logGTWith gLanes · 256) =
      (List.range 4).map fun w ↦ logGTWith gLanes (σ (.n ((val% «main_loop2» "windows[0]") + w))) 256 := by
    simp only [xmssWins_list, fwList_map, List.map_map, Function.comp_def, hσ]
  have hks : (fwList d L fo (siteList cellTabs.xmssDigits 16)).map (logGTWith gLanes · 256) =
      (List.range 16).map fun k ↦ logGTWith gLanes (σ (.n (lxDigitBase + k))) 256 := by
    simp only [xmssDigits_list, fwList_map, List.map_map, Function.comp_def, hσ]
  have hk256 : ∀ x : E, logGTWith gLanes x 256 < 256 := fun x ↦ logGTWith_lt _ x (by norm_num)
  unfold xmssSigR xmssSigOfN xmssSigOfA
  simp only [logGTList_eq, hg, hkw]
  rw [LeanXmss.SignatureFields.mk.injEq]
  refine ⟨rfl, ?_, funext fun i ↦ ?_, funext fun l ↦ ?_⟩
  · rw [xmssRhos_list, fwList_map, getD_toArray_map_range _ _ (by norm_num), hσ]
  · have hi : i.val < 64 := i.isLt
    rw [hks, xmssStartCells, fwList_map, getD_toArray_map_range _ _ hi,
      List.getD_map_range _ (by omega), xmssStarts_at hi (hk256 _)]
    unfold lxChainCell lxArmsTaken
    rw [lxGroupTab_eq, offAtA_tabA, List.getD_map_range _ (by omega)]
    simp only [xmssTabs, hσ]
  · have hl32 : l.val < 32 := l.isLt
    have hw : l.val / 8 < 4 := by omega
    rw [xmssSibs_list (hk256 (σ (.n ((val% «main_loop2» "windows[0]") + l.val / 8)))), fwList_map,
      getD_toArray_map_range _ _ hl32, List.getD_map_range _ hw]
    simp only [xmssTabs, hσ]

end

end LeanVM.Guest.DecodeR
