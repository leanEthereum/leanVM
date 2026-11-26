module

public import LeanVM.Guest.DecodeR.Cells
import LeanVM.ToMathlib.List

/-!
# leanXMSS's signature, off the sites

`xmssSigR T d L fo` reads the leanXMSS signature `main_loop2`'s iteration checks off its
frame `fo`, the dictionary `d` an argument: the windows', randomizers' and digits' words (the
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

/-- Chain `q % 58`'s start in layer `q / 58`, at the arm its group's digit takes (`ks`: the
digits' exponents, `15` a layer). -/
def xmssStartCells (T : CellTabs) (ks : List ℕ) : List ℕ :=
  (List.range 116).map fun q ↦ siteAt T.xmssStartsCls (8 * (15 * (q / 58) + q % 58 / 4) +
    siteAt T.xmssStartsIds (256 * (4 * lxTabIdx (q % 58 / 4) + q % 58 % 4) +
      ks.getD (q / 58 * 15 + q % 58 / 4) 0))

/-- **leanXMSS's signature, off `main_loop2`'s frame `fo`** (`xmssSigOfN`). -/
def xmssSigR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    EthLib.Cryptography.Xmss.Signature :=
  let kw := logGTList d 256 (fwList d L fo (siteList T.xmssWins 4))
  let rhos := (fwList d L fo (siteList T.xmssRhos 2)).toArray
  let ks := logGTList d 256 (fwList d L fo (siteList T.xmssDigits 30))
  let starts := (fwList d L fo (xmssStartCells T ks)).toArray
  let sibs := (fwList d L fo (siteList T.xmssSibs 32)).toArray
  xmssSigOfLayers (UInt32.ofNatLT (lxLeafOf kw) (lxLeafOf_lt kw)) fun lay ↦
    ⟨xl (rhos.getD lay.val 0),
      Vector.ofFn fun i : Fin EthLib.Cryptography.Xmss.Constants.V ↦
        xl (starts.getD (58 * lay.val + i.val) 0),
      Vector.ofFn fun l : Fin EthLib.Cryptography.Xmss.Constants.LAYER_HEIGHT ↦
        xl (sibs.getD (16 * lay.val + l.val) 0)⟩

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
      (List.range 4).map fun w ↦ logGTWith gLanes (σ (.n (71 + w))) 256 := by
    simp only [xmssWins_list, fwList_map, List.map_map, Function.comp_def, hσ]
  have hks : (fwList d L fo (siteList cellTabs.xmssDigits 30)).map (logGTWith gLanes · 256) =
      (List.range 30).map fun k ↦
        logGTWith gLanes (σ (.n (lxDigitBase (k / 15) + k % 15))) 256 := by
    simp only [xmssDigits_list, fwList_map, List.map_map, Function.comp_def, hσ]
  have hk256 : ∀ x : E, logGTWith gLanes x 256 < 256 := fun x ↦ logGTWith_lt _ x (by norm_num)
  unfold xmssSigR xmssSigOfN xmssSigOfA
  simp only [logGTList_eq, hg, hkw]
  congr 1
  funext lay
  have hl : lay.val < 2 := lay.isLt
  unfold xPartA
  rw [EthLib.Cryptography.Xmss.LayerSignature.mk.injEq]
  refine ⟨?_, Vector.ext fun i hi ↦ ?_, Vector.ext fun l hl16 ↦ ?_⟩
  · rw [xmssRhos_list, fwList_map, getD_toArray_map_range _ _ hl, hσ]
  · have hi : i < 58 := hi
    simp only [Vector.getElem_ofFn]
    rw [hks, xmssStartCells, fwList_map, getD_toArray_map_range _ _ (by omega),
      show (58 * lay.val + i) / 58 * 15 + (58 * lay.val + i) % 58 / 4 =
        lay.val * 15 + i / 4 by omega,
      List.getD_map_range _ (by omega), show (lay.val * 15 + i / 4) / 15 = lay.val by omega,
      show (lay.val * 15 + i / 4) % 15 = i / 4 by omega,
      xmssStarts_at (by omega) (hk256 _), show (58 * lay.val + i) / 58 = lay.val by omega,
      show (58 * lay.val + i) % 58 = i by omega]
    unfold lxChainCell lxArmsTaken
    rw [lxGroupTab_eq, offAtA_tabA, List.getD_map_range _ (by omega)]
    simp only [xmssTabs, hσ]
  · have hl16 : l < 16 := hl16
    have hw : 2 * lay.val + l / 8 < 4 := by omega
    simp only [Vector.getElem_ofFn]
    rw [xmssSibs_list (hk256 (σ (.n (71 + (2 * lay.val + l / 8))))), fwList_map,
      getD_toArray_map_range _ _ (by omega), List.getD_map_range _ hw,
      show (16 * lay.val + l) / 8 = 2 * lay.val + l / 8 by omega,
      show (16 * lay.val + l) % 8 = l % 8 by omega]
    simp only [xmssTabs, hσ]

end

end LeanVM.Guest.DecodeR
