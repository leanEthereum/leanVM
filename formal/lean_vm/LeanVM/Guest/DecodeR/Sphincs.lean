module

public import LeanVM.Guest.DecodeR.Xmss
import LeanVM.Guest.ValRef
import LeanVM.ToMathlib.List
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»

/-!
# leanSPHINCS's signature, off the sites

`sphincsSigR T d L fo` reads the leanSPHINCS signature `verify_sig_lean_sphincs` checks
off its frame `fo`, the dictionary `d` an argument: its words (`rho`, `PK.seed`, each layer's
counter and `sp_wots` call), the FORS trees' secrets, the paths' bits and pairs (`sibR`), and
each layer's chain starts off its `sp_wots` frame (`wotsChainsR`: each group's selector's
exponent, then each chain's start at that arm), at the sites' cells. **`sphincsSigR_eq`**: it is
`Fast.sphincsSigOfN` of the frame map's frame.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Fast LeanVM.Guest.Sites
open LeanVM.Ram LeanVM.Guest.B1.Sig

@[expose] public section

variable {κ : ℕ}

/-- The pair's child at path entry `k` the bit does not name (`sibN`), off the bits' and the
pairs' words. -/
def sibR (bits kids kids1 : Array E) (k : ℕ) : E :=
  if bits.getD k 0 = 1 then kids.getD k 0 else kids1.getD k 0

/-- The arms the selector words of groups `g, g + 1, …` name, off the lane table: below `64`,
the last group's below `4`. -/
def wotsLogs (d : Dict) : ℕ → List E → List ℕ
  | _, [] => []
  | g, x :: xs => logGTR d x (if g < 21 then 64 else 4) :: wotsLogs d (g + 1) xs

theorem wotsLogs_getD (d : Dict) : ∀ (l : List E) (g k : ℕ), k < l.length →
    (wotsLogs d g l).getD k 0 = logGTR d (l.getD k 0) (if g + k < 21 then 64 else 4)
  | [], _, _, h => absurd h (by simp)
  | _ :: _, g, 0, _ => by simp [wotsLogs]
  | _ :: l, g, k + 1, h => by
    rw [wotsLogs, List.getD_cons_succ, List.getD_cons_succ,
      wotsLogs_getD d l (g + 1) k (by simpa using h), show g + 1 + k = g + (k + 1) by omega]

@[simp] theorem length_wotsLogs (d : Dict) : ∀ (g : ℕ) (l : List E),
    (wotsLogs d g l).length = l.length
  | _, [] => rfl
  | g, _ :: l => congrArg (· + 1) (length_wotsLogs d (g + 1) l)

theorem wotsLogs_lt (d : Dict) : ∀ (g : ℕ) (l : List E), ∀ k ∈ wotsLogs d g l, k < 64
  | _, [], _, h => absurd h List.not_mem_nil
  | g, x :: l, k, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (logGTR_lt d x (by split <;> omega)).trans_le (by split <;> omega)
    · exact wotsLogs_lt d (g + 1) l k h

/-- Chains `i, i + 1, …`' starts, `n` of them, off `sp_wots`' frame `w`: chain `i`'s at the arm
its group `i / 3` takes (`ks`). -/
def wotsStartsFrom (T : CellTabs) (d : Dict) (L : MemoryImage κ) (w : Option K) (ks : Array ℕ) :
    ℕ → ℕ → List E
  | _, 0 => []
  | i, n + 1 => fwR d L w (siteAt T.wotsStarts (64 * i + ks.getD (i / 3) 0)) ::
      wotsStartsFrom T d L w ks (i + 1) n

theorem wotsStartsFrom_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (w : Option K)
    (ks : Array ℕ) : ∀ n i, wotsStartsFrom T d L w ks i n =
      (List.range' i n).map fun i ↦ fwR d L w (siteAt T.wotsStarts (64 * i + ks.getD (i / 3) 0))
  | 0, _ => rfl
  | n + 1, i => by
    rw [wotsStartsFrom, wotsStartsFrom_eq T d L w ks n (i + 1), List.range'_succ, List.map_cons]

@[simp] theorem length_wotsStartsFrom (T : CellTabs) (d : Dict) (L : MemoryImage κ) (w : Option K)
    (ks : Array ℕ) : ∀ n i, (wotsStartsFrom T d L w ks i n).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (length_wotsStartsFrom T d L w ks n (i + 1))

/-- **`sp_wots`' chain starts, off its frame `w`**. -/
def wotsChainsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (w : Option K) : Array E :=
  (wotsStartsFrom T d L w (wotsLogs d 0 (fwSitesFrom d L w T.wotsSels 0 22)).toArray 0
    64).toArray

/-- The siblings of path entries `k, k + 1, …`, `n` of them, off the frame `fo`: entry `j`'s bit
at the site `bits`, then the pair's child it does not name, at `kids` or `kids1` (`sibR`), one of
the two read. -/
def sibsFrom (d : Dict) (L : MemoryImage κ) (fo : Option K) (bits kids kids1 : Array ℕ) :
    ℕ → ℕ → List E
  | _, 0 => []
  | k, n + 1 =>
    (if fwR d L fo (siteAt bits k) = 1 then fwR d L fo (siteAt kids k)
      else fwR d L fo (siteAt kids1 k)) :: sibsFrom d L fo bits kids kids1 (k + 1) n

theorem sibsFrom_eq (d : Dict) (L : MemoryImage κ) (fo : Option K) (bits kids kids1 : Array ℕ) :
    ∀ n k, sibsFrom d L fo bits kids kids1 k n = (List.range' k n).map fun j ↦
      if fwR d L fo (siteAt bits j) = 1 then fwR d L fo (siteAt kids j)
      else fwR d L fo (siteAt kids1 j)
  | 0, _ => rfl
  | n + 1, k => by
    rw [sibsFrom, sibsFrom_eq d L fo bits kids kids1 n (k + 1), List.range'_succ, List.map_cons]

@[simp] theorem length_sibsFrom (d : Dict) (L : MemoryImage κ) (fo : Option K)
    (bits kids kids1 : Array ℕ) : ∀ n k, (sibsFrom d L fo bits kids kids1 k n).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg (· + 1) (length_sibsFrom d L fo bits kids kids1 n (k + 1))

/-- Entry `j`'s sibling is `sibR`'s off the three sites' words. -/
theorem sibsFrom_getD (d : Dict) (L : MemoryImage κ) (fo : Option K) (bits kids kids1 : Array ℕ)
    {n j : ℕ} (hj : j < n) :
    ((sibsFrom d L fo bits kids kids1 0 n).toArray).getD j 0 =
      sibR (fwList d L fo (siteList bits n)).toArray (fwList d L fo (siteList kids n)).toArray
        (fwList d L fo (siteList kids1 n)).toArray j := by
  rw [sibsFrom_eq, ← List.range_eq_range', getD_toArray_map_range _ _ hj, sibR, siteList,
    siteList, siteList, fwList_map, fwList_map, fwList_map, getD_toArray_map_range _ _ hj,
    getD_toArray_map_range _ _ hj, getD_toArray_map_range _ _ hj]

/-- FORS tree `c`'s opening: its secret (`sec`), its path's siblings (`fs`). -/
def forsR (sec fs : Array E) (c : ℕ) : EthLib.Cryptography.Sphincs.TreeOpening :=
  ⟨sd (sec.getD c 0), Vector.ofFn fun z ↦ sd (fs.getD (10 * c + z.val) 0)⟩

/-- Layer `l`'s signature: its counter's word (`ws`, `verify_sig_lean_sphincs`' words), its chain
starts `cs`, its path's siblings (`ps`). -/
def spLayerR (ws ps cs : Array E) (l : ℕ) (layer : EthLib.Cryptography.Sphincs.Layer) :
    EthLib.Cryptography.Sphincs.LayerSignature layer :=
  ⟨UInt32.ofNat (beWordAt 0 (cellNat (ws.getD (2 + 5 * l) 0))),
    Vector.ofFn fun i ↦ sd (cs.getD i.val 0),
    Vector.ofFn fun j ↦ sd (ps.getD (10 * l + j.val) 0)⟩

/-- Layer `l`'s `sp_wots` call: its arguments and its return, off the words `ws`. -/
def wotsArgsR (ws : Array E) (l : ℕ) : List E :=
  [ws.getD 1 0, ws.getD (3 + 5 * l) 0, ws.getD (4 + 5 * l) 0, ws.getD (5 + 5 * l) 0]
def wotsRetsR (ws : Array E) (l : ℕ) : List E := [ws.getD (6 + 5 * l) 0]

/-- **leanSPHINCS's signature, off `verify_sig_lean_sphincs`' frame `fo`** (`sphincsSigOfN`). -/
def sphincsSigR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    EthLib.Cryptography.Sphincs.Signature :=
  let ws := (fwSitesFrom d L fo T.sphincsWords 0 17).toArray
  let sec := (fwSitesFrom d L fo T.forsSecrets 0 24).toArray
  let fs := (sibsFrom d L fo T.forsBits T.forsKids T.forsKids1 0 240).toArray
  let ps := (sibsFrom d L fo T.pathBits T.pathKids T.pathKids1 0 30).toArray
  let c0 := wotsChainsR T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 0) (wotsRetsR ws 0))
  let c1 := wotsChainsR T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 1) (wotsRetsR ws 1))
  let c2 := wotsChainsR T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 2) (wotsRetsR ws 2))
  ⟨sd (ws.getD 0 0), Vector.ofFn fun c ↦ forsR sec fs c.val, spLayerR ws ps c0 0 .bottom,
    spLayerR ws ps c1 1 .middle, spLayerR ws ps c2 2 .top⟩

/-! ## The reader is `sphincsSigOfN` -/

theorem spWords_rho : spWords.getD 0 0 = val% «verify_sig_lean_sphincs» "rho" := rfl
theorem spWords_pp : spWords.getD 1 0 = val% «verify_sig_lean_sphincs» "pp" := rfl

theorem spWords_layer {l : ℕ} (hl : l < 3) : spWords.getD (2 + 5 * l) 0 = spCtr l ∧
    spWords.getD (3 + 5 * l) 0 = spA0 l ∧ spWords.getD (4 + 5 * l) 0 = spA1 l ∧
    spWords.getD (5 + 5 * l) 0 = spEnc l ∧ spWords.getD (6 + 5 * l) 0 = spLeaf l := by
  interval_cases l <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `sp_wots`' chain starts, off the frame map's frame, are `layerA`'s. -/
theorem wotsChainsR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args rets : List E)
    {i : ℕ} (hi : i < 64) :
    (wotsChainsR cellTabs d L (frR d (fn_idx% sp_wots) args rets)).getD i 0 =
      framesR d L (fn_idx% sp_wots) args rets
        (.n (cwCellA spTabs.lanes 21 spTabs.sel spTabs.first spTabs.rest spTabs.last
          (framesR d L (fn_idx% sp_wots) args rets) i)) := by
  generalize hw' : framesR d L (fn_idx% sp_wots) args rets = w
  generalize hwo : frR d (fn_idx% sp_wots) args rets = wo
  have hw : ∀ v, w (.n v) = fwR d L wo (cellOf (fn_idx% sp_wots) v) := fun v ↦ by
    rw [← hw', ← hwo, framesR_n, canon_sp_wots]
  have hb : (if i / 3 < 21 then 64 else 4) ≤ 64 := by split <;> omega
  have hg := hl.logGTR_eq (hb.trans (by omega))
  change _ = w (.n (cwCellA gLanes 21 spSel.toArray (tabA spFirst) (tabA spRest) (tabA spLast) w i))
  rw [cwCellA_eq, spStart_eq, wotsChainsR, fwSitesFrom_zero, wotsStartsFrom_eq,
    ← List.range_eq_range', getD_toArray_map_range _ _ hi, List.getD_toArray, wotsSels_list,
    fwList_map,
    wotsLogs_getD _ _ _ _ (by simp only [List.length_map, List.length_range]; omega), Nat.zero_add,
    List.getD_map_range _ (by omega), hg,
    wotsStarts_at hi ((logGTWith_lt _ _ (by split <;> omega)).trans_le hb), hw, hw]
  rfl

theorem sphincsSigR_eq {d : Dict} (hd : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    sphincsSigR cellTabs d L (frR d (fn_idx% verify_sig_lean_sphincs) args []) =
      sphincsSigOfN (framesR d L (fn_idx% verify_sig_lean_sphincs) args []) (framesR d L) := by
  generalize hσ' : framesR d L (fn_idx% verify_sig_lean_sphincs) args [] = σ
  generalize hfo : frR d (fn_idx% verify_sig_lean_sphincs) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% verify_sig_lean_sphincs) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_verify_sig_lean_sphincs]
  have hws : ∀ k < 17, ((fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray).getD k 0 =
      σ (.n (spWords.getD k 0)) := fun k hk ↦ by
    rw [sphincsWords_list, fwList_map, getD_toArray_map_range _ _ hk, hσ]
  have hsib : ∀ (bits kids kids1 : Array E) (tb tk : List (List ℕ)) (n c z : ℕ),
      10 * c + z < n → z < 10 →
      (∀ k < n, bits.getD k 0 = σ (.n (offAt tb (k / 10) (k % 10)))) →
      (∀ k < n, kids.getD k 0 = σ (.n (offAt tk (k / 10) (k % 10)))) →
      (∀ k < n, kids1.getD k 0 = σ (.n (offAt tk (k / 10) (k % 10) + 1))) →
      sibR bits kids kids1 (10 * c + z) = sibN σ (offAtA (tabA tb) c z) (offAtA (tabA tk) c z) := by
    intro bits kids kids1 tb tk n c z hn hz hb hk hk1
    have h1 : (10 * c + z) / 10 = c := by omega
    have h2 : (10 * c + z) % 10 = z := by omega
    rw [sibR, sibN, hb _ hn, hk _ hn, hk1 _ hn, offAtA_tabA, offAtA_tabA, h1, h2]
  have hread : ∀ (f : ℕ → ℕ) (n k : ℕ), k < n →
      ((fwList d L fo ((List.range n).map fun k ↦
        cellOf (fn_idx% verify_sig_lean_sphincs) (f k))).toArray).getD k 0 = σ (.n (f k)) :=
    fun f n k hk ↦ by rw [fwList_map, getD_toArray_map_range _ _ hk, hσ]
  have hargs : ∀ l < 3, wotsArgsR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray l =
      spWotsArgs σ l ∧ wotsRetsR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray l =
      spWotsRets σ l := fun l hl ↦ by
    obtain ⟨-, h3, h4, h5, h6⟩ := spWords_layer hl
    simp only [wotsArgsR, wotsRetsR, spWotsArgs, spWotsRets, hws _ (show 1 < 17 by omega),
      hws _ (show 3 + 5 * l < 17 by omega), hws _ (show 4 + 5 * l < 17 by omega),
      hws _ (show 5 + 5 * l < 17 by omega), hws _ (show 6 + 5 * l < 17 by omega), spWords_pp,
      h3, h4, h5, h6]
    exact ⟨trivial, trivial⟩
  have hlayer : ∀ ly : EthLib.Cryptography.Sphincs.Layer,
      spLayerR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray
        (sibsFrom d L fo cellTabs.pathBits cellTabs.pathKids cellTabs.pathKids1 0 30).toArray
        (wotsChainsR cellTabs d L (frR d (fn_idx% sp_wots)
          (wotsArgsR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray ly.toNat)
          (wotsRetsR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray ly.toNat)))
          ly.toNat ly =
        layerA spTabs σ (framesR d L (fn_idx% sp_wots) (spWotsArgs σ ly.toNat)
          (spWotsRets σ ly.toNat)) ly := by
    intro ly
    have hl : ly.toNat < 3 := by cases ly <;> decide
    have hh : ly.height ≤ 10 := by cases ly <;> decide
    obtain ⟨ha, hr⟩ := hargs ly.toNat hl
    rw [ha, hr]
    unfold spLayerR layerA
    rw [EthLib.Cryptography.Sphincs.LayerSignature.mk.injEq]
    refine ⟨?_, Vector.ext fun i hi ↦ ?_, Vector.ext fun j hj ↦ ?_⟩
    · rw [hws _ (by omega), (spWords_layer hl).1]
    · simp only [Vector.getElem_ofFn]
      exact congrArg sd (wotsChainsR_eq hd L _ _ hi)
    · have hj' : j < 10 := by omega
      simp only [Vector.getElem_ofFn]
      congr 1
      rw [sibsFrom_getD _ _ _ _ _ _ (by omega)]
      refine hsib _ _ _ _ _ 30 _ _ (by omega) hj' ?_ ?_ ?_ <;> intro k hk
      · rw [pathBits_list]; exact hread _ 30 k hk
      · rw [pathKids_list]; exact hread _ 30 k hk
      · rw [pathKids1_list]; exact hread _ 30 k hk
  unfold sphincsSigR sphincsSigOfN sphincsSigOfA
  dsimp only
  simp only [fwSitesFrom_zero]
  refine (EthLib.Cryptography.Sphincs.Signature.mk.injEq ..).mpr
    ⟨?_, Vector.ext fun c hc ↦ ?_, hlayer .bottom, hlayer .middle, hlayer .top⟩
  · rw [hws 0 (by omega), spWords_rho]
  · have hc : c < 24 := hc
    simp only [Vector.getElem_ofFn, forsR, forsOpeningA]
    rw [EthLib.Cryptography.Sphincs.TreeOpening.mk.injEq]
    refine ⟨?_, Vector.ext fun z hz ↦ ?_⟩
    · rw [forsSecrets_list, hread _ 24 _ hc]
    · have hz : z < 10 := hz
      simp only [Vector.getElem_ofFn]
      congr 1
      rw [sibsFrom_getD _ _ _ _ _ _ (by omega)]
      refine hsib _ _ _ _ _ 240 _ _ (by omega) hz ?_ ?_ ?_ <;> intro k hk
      · rw [forsBits_list]; exact hread _ 240 k hk
      · rw [forsKids_list]; exact hread _ 240 k hk
      · rw [forsKids1_list]; exact hread _ 240 k hk

end

end LeanVM.Guest.DecodeR
