module

public import LeanVM.Guest.DecodeR.Xmss
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sig_lean_sphincs»

/-!
# leanSPHINCS's signature, off the sites

`sphincsSigR T lanes d L fo` reads the leanSPHINCS signature `verify_sig_lean_sphincs` checks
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

/-- Chain `i`'s start cell at the arm group `i / 3`'s selector word names (`sels`). -/
def wotsCells (T : CellTabs) (lanes : List ℕ) (sels : Array E) : List ℕ :=
  (List.range 64).map fun i ↦ siteAt T.wotsStarts
    (64 * i + logGTWith lanes (sels.getD (i / 3) 0) (if i / 3 < 21 then 64 else 4))

/-- **`sp_wots`' chain starts, off its frame `w`**. -/
def wotsChainsR (T : CellTabs) (lanes : List ℕ) (d : Dict) (L : MemoryImage κ) (w : Option K) :
    Array E :=
  (fwList d L w (wotsCells T lanes (fwList d L w (siteList T.wotsSels 22)).toArray)).toArray

/-- FORS tree `c`'s opening: its secret (`sec`), its path off the bits' and pairs' words. -/
def forsR (sec fb fk fk1 : Array E) (c : ℕ) : Sphincs.ForsTreeOpening :=
  ⟨cellVal (sec.getD c 0), fun z ↦ cellVal (sibR fb fk fk1 (10 * c + z.val))⟩

/-- Layer `l`'s signature: its counter's word (`ws`, `verify_sig_lean_sphincs`' words), its chain
starts `cs`, its path off the bits' and pairs' words. -/
def spLayerR (ws pb pk pk1 cs : Array E) (l : ℕ) (layer : Sphincs.Layer) :
    Sphincs.LayerSignature layer :=
  ⟨BitVec.ofNat 32 (beWordAt 0 (cellNat (ws.getD (2 + 5 * l) 0))),
    fun i ↦ cellVal (cs.getD i.val 0),
    fun j ↦ cellVal (sibR pb pk pk1 (10 * l + j.val))⟩

/-- Layer `l`'s `sp_wots` call: its arguments and its return, off the words `ws`. -/
def wotsArgsR (ws : Array E) (l : ℕ) : List E :=
  [ws.getD 1 0, ws.getD (3 + 5 * l) 0, ws.getD (4 + 5 * l) 0, ws.getD (5 + 5 * l) 0]
def wotsRetsR (ws : Array E) (l : ℕ) : List E := [ws.getD (6 + 5 * l) 0]

/-- **leanSPHINCS's signature, off `verify_sig_lean_sphincs`' frame `fo`** (`sphincsSigOfN`). -/
def sphincsSigR (T : CellTabs) (lanes : List ℕ) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    Sphincs.Signature :=
  let ws := (fwList d L fo (siteList T.sphincsWords 17)).toArray
  let sec := (fwList d L fo (siteList T.forsSecrets 24)).toArray
  let fb := (fwList d L fo (siteList T.forsBits 240)).toArray
  let fk := (fwList d L fo (siteList T.forsKids 240)).toArray
  let fk1 := (fwList d L fo (siteList T.forsKids1 240)).toArray
  let pb := (fwList d L fo (siteList T.pathBits 30)).toArray
  let pk := (fwList d L fo (siteList T.pathKids 30)).toArray
  let pk1 := (fwList d L fo (siteList T.pathKids1 30)).toArray
  let c0 := wotsChainsR T lanes d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 0) (wotsRetsR ws 0))
  let c1 := wotsChainsR T lanes d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 1) (wotsRetsR ws 1))
  let c2 := wotsChainsR T lanes d L (frR d (fn_idx% sp_wots) (wotsArgsR ws 2) (wotsRetsR ws 2))
  ⟨cellVal (ws.getD 0 0), fun c ↦ forsR sec fb fk fk1 c.val,
    LeanVM.Cost.depFin3 (spLayerR ws pb pk pk1 c0 0 0) (spLayerR ws pb pk pk1 c1 1 1)
      (spLayerR ws pb pk pk1 c2 2 2)⟩

/-! ## The reader is `sphincsSigOfN` -/

theorem spWords_rho : spWords.getD 0 0 = val% «verify_sig_lean_sphincs» "rho" := rfl
theorem spWords_pp : spWords.getD 1 0 = val% «verify_sig_lean_sphincs» "pp" := rfl

theorem spWords_layer {l : ℕ} (hl : l < 3) : spWords.getD (2 + 5 * l) 0 = spCtr l ∧
    spWords.getD (3 + 5 * l) 0 = spA0 l ∧ spWords.getD (4 + 5 * l) 0 = spA1 l ∧
    spWords.getD (5 + 5 * l) 0 = spEnc l ∧ spWords.getD (6 + 5 * l) 0 = spLeaf l := by
  interval_cases l <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `sp_wots`' chain starts, off the frame map's frame, are `layerA`'s. -/
theorem wotsChainsR_eq (d : Dict) (L : MemoryImage κ) (args rets : List E) {i : ℕ}
    (hi : i < 64) :
    (wotsChainsR cellTabs gLanes d L (frR d (fn_idx% sp_wots) args rets)).getD i 0 =
      framesR d L (fn_idx% sp_wots) args rets
        (.n (cwCellA spTabs.lanes 21 spTabs.sel spTabs.first spTabs.rest spTabs.last
          (framesR d L (fn_idx% sp_wots) args rets) i)) := by
  generalize hw' : framesR d L (fn_idx% sp_wots) args rets = w
  generalize hwo : frR d (fn_idx% sp_wots) args rets = wo
  have hw : ∀ v, w (.n v) = fwR d L wo (cellOf (fn_idx% sp_wots) v) := fun v ↦ by
    rw [← hw', ← hwo, framesR_n, canon_sp_wots]
  have hb : (if i / 3 < 21 then 64 else 4) ≤ 64 := by split <;> omega
  change _ = w (.n (cwCellA gLanes 21 spSel.toArray (tabA spFirst) (tabA spRest) (tabA spLast) w i))
  rw [cwCellA_eq, spStart_eq, wotsChainsR, wotsCells,
    fwList_map, getD_toArray_map_range _ _ hi, wotsSels_list, fwList_map,
    getD_toArray_map_range _ _ (by omega),
    wotsStarts_at hi ((logGTWith_lt _ _ (by split <;> omega)).trans_le hb), hw, hw]
  rfl

theorem sphincsSigR_eq (d : Dict) (L : MemoryImage κ) (args : List E) :
    sphincsSigR cellTabs gLanes d L (frR d (fn_idx% verify_sig_lean_sphincs) args []) =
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
  have hlayer : ∀ (l : Sphincs.Layer),
      spLayerR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray
        (fwList d L fo (siteList cellTabs.pathBits 30)).toArray
        (fwList d L fo (siteList cellTabs.pathKids 30)).toArray
        (fwList d L fo (siteList cellTabs.pathKids1 30)).toArray
        (wotsChainsR cellTabs gLanes d L (frR d (fn_idx% sp_wots)
          (wotsArgsR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray l.val)
          (wotsRetsR (fwList d L fo (siteList cellTabs.sphincsWords 17)).toArray l.val))) l.val l =
        layerA spTabs σ (framesR d L (fn_idx% sp_wots) (spWotsArgs σ l.val) (spWotsRets σ l.val))
          l.val l := by
    intro l
    have hl := l.isLt
    obtain ⟨ha, hr⟩ := hargs l.val hl
    rw [ha, hr]
    apply layerSignature_ext
    · simp only [spLayerR, layerA]
      rw [hws _ (by unfold Sphincs.layerCount at hl; omega), (spWords_layer hl).1]
    · funext i
      exact congrArg cellVal (wotsChainsR_eq d L _ _ i.isLt)
    · funext j
      have hj := j.isLt
      unfold Sphincs.layerHeight at hj
      simp only [spLayerR, layerA]
      congr 1
      refine hsib _ _ _ _ _ 30 _ _ (by unfold Sphincs.layerCount at hl; split at hj <;> omega)
        (by split at hj <;> omega) ?_ ?_ ?_ <;> intro k hk
      · rw [pathBits_list]; exact hread _ 30 k hk
      · rw [pathKids_list]; exact hread _ 30 k hk
      · rw [pathKids1_list]; exact hread _ 30 k hk
  unfold sphincsSigR sphincsSigOfN sphincsSigOfA
  dsimp only
  apply signature_ext
  · rw [hws 0 (by omega), spWords_rho]
  · funext c
    have hc := c.isLt
    unfold Sphincs.forsTreeCount at hc
    apply forsTreeOpening_ext
    · simp only [forsR, forsOpeningA]
      rw [forsSecrets_list, hread _ 24 _ hc]
    · funext z
      have hz := z.isLt
      unfold Sphincs.forsTreeHeight at hz
      simp only [forsR, forsOpeningA]
      congr 1
      refine hsib _ _ _ _ _ 240 _ _ (by omega) hz ?_ ?_ ?_ <;> intro k hk
      · rw [forsBits_list]; exact hread _ 240 k hk
      · rw [forsKids_list]; exact hread _ 240 k hk
      · rw [forsKids1_list]; exact hread _ 240 k hk
  · funext l
    match l with
    | ⟨0, _⟩ => exact hlayer 0
    | ⟨1, _⟩ => exact hlayer 1
    | ⟨2, _⟩ => exact hlayer 2

end

end LeanVM.Guest.DecodeR
