module

import LeanVM.ToMathlib.List
import Mathlib.Tactic.IntervalCases
public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Ram.Lang.Rewrite

/-!
# leanSPHINCS's check, off the sites and the hinted values

`sphincsCheckR T d L pcs fo` reads the raw leanSPHINCS check `main_loop3`'s iteration makes off its
frame `fo`, the dictionary `d` an argument: the words of `main_loop3`'s owner table (the site
`sphincsFrame`, `spNameW`), each layer's `sp_layer` frame (looked up by its call's words,
`layerArgsR`) and its words (the site `layerFrame`), the dispatches' exponents off the lane table,
then the signature's bytes in the statement's layout (`Sig.spSigBytes`): each hinted value's bytes
off the values' index (`rowValR`) at its instruction's `pc` in its arm (the positions as `pc`s,
`pcsK`) and its frame's pointer (`main_loop3`'s, or its layer's), a chain at its top digit its
stream's window, eagerly, so no closure holds the dictionary. **`sphincsCheckR_eq`**: it is
`Fast.spCsA` of the frame map's frame and `Sig.spSigOf` of the hinted values `Fast.svN` reads.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Fast LeanVM.Guest.Sites LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

theorem flatMap_congr_left {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

/-- The word of a name of `main_loop3`'s, off its owners' words `ws` (`Fast.spNameA`). -/
def spNameW (ws : Array E) (x : SphName) : E :=
  match spWordIdx x with
  | some j => ws.getD j 0
  | none => 0

/-- Layer `l`'s call's arguments (`spLayerArgs`), each term evaluated at `main_loop3`'s words `ws`:
no term built. -/
def layerArgsR (ws : Array E) (l : ℕ) : List E :=
  if l = 0 then
    [spNameW ws (.c 0), spNameW ws (.c 1),
      (spNameW ws (.hx 1) + spNameW ws (.hx 2) * word 32 0) * word (2 ^ 40) 0 + spNameW ws (.hx 0),
      spNameW ws (.fkey 0), spNameW ws (.fkey 1)]
  else if l = 1 then
    [spNameW ws (.c 0), spNameW ws (.c 1) + word 0 (2 ^ (15 + 1)),
      spNameW ws (.hx 2) * word (2 ^ 40) 0 + spNameW ws (.hx 1), spNameW ws (.pt 0 8), spNameW ws (.pt 0 9)]
  else
    [spNameW ws (.c 0), spNameW ws (.c 1) + word 0 (2 ^ (15 + 2)), spNameW ws (.hx 2),
      spNameW ws (.pt 1 8), spNameW ws (.pt 1 9)]

theorem layerArgsR_eq (ws : Array E) (l : ℕ) :
    layerArgsR ws l = (spLayerArgs l).map (Tm.eval (spNameW ws)) := by
  unfold layerArgsR spLayerArgs spCl spK0 spK1
  split_ifs <;> rfl

/-- **A stream's window's digest**, off its two cells' number: its `18` bytes from byte `2c`
(`windowDigR_eq`). -/
def windowDigR (c : ℕ) (a b : E) : BitVec (8 * 18) :=
  BitVec.ofFin ⟨(cellNat a + 2 ^ 128 * cellNat b) / 2 ^ (16 * c) % 2 ^ (8 * 18),
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem windowDigR_eq (c : ℕ) (hc : c < 8) (a b : E) :
    HashSig.ofLittleEndianBytes 18 (streamWindow ⟨c, hc⟩ a b) = windowDigR c a b := by
  apply BitVec.eq_of_toNat_eq
  have hN : a.toBytes ++ b.toBytes = leBytes (cellNat a + 256 ^ 16 * cellNat b) (16 + 16) := by
    rw [leBytes_add_mul _ _ _ _ (by have := cellNat_lt a; norm_num; omega),
      ← cellBytes_eq_leBytes, ← cellBytes_eq_leBytes]
    rfl
  have hw : ((leBytes (cellNat a + 256 ^ 16 * cellNat b) (16 + 16)).drop (2 * c)).take 18 =
      leBytes ((cellNat a + 256 ^ 16 * cellNat b) / 256 ^ (2 * c)) 18 := by
    rw [show 16 + 16 = 2 * c + (18 + (14 - 2 * c)) by omega, ← leBytes_append,
      List.drop_left' (length_leBytes _ _), ← leBytes_append, List.take_left' (length_leBytes _ _)]
  have h1 : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
  have h2 : (256 : ℕ) ^ (2 * c) = 2 ^ (16 * c) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    ring_nf
  have h3 : (256 : ℕ) ^ 18 = 2 ^ (8 * 18) := by norm_num
  simp only [HashSig.ofLittleEndianBytes, streamWindow, windowDigR, BitVec.toNat_ofNat,
    BitVec.toNat_ofFin]
  rw [hN, hw]
  change leNat _ % _ = _
  rw [leNat_leBytes, h1, h2, h3, Nat.mod_mod]

/-- Stream cell `m` of a layer's call, off its words `lw` (`spSt`). -/
def stCellW (lw : Array E) (m : ℕ) : E :=
  if m = spStreamCells - 1 then lw.getD 58 0 + yW else lw.getD (18 + m) 0

/-- Layer `l`'s chains' bytes `i, i + 1, …`, `n` of them, off its words `lw` and groups' arms
`arms`: at its top digit the stream's window, else its value at the layer's frame `fpl`. -/
def spChainBytesR (d : Dict) (pcs : Array K) (lw : Array E) (arms : Array ℕ) (l : ℕ) (fpl : K) :
    ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, i =>
    (if (if i % 2 = 0 then arms.getD (i / 2) 0 / 16 else arms.getD (i / 2) 0 % 16) = 15 then
      streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ (stCellW lw ((48 + 18 * i) / 16 - 3))
        (stCellW lw ((48 + 18 * i) / 16 - 3 + 1))
    else rowValR d (pcs.getD (spPcIdx (.chain l i) (arms.getD (i / 2) 0)) 1) fpl) ++
      spChainBytesR d pcs lw arms l fpl n (i + 1)

/-- Layer `l`'s path's bytes at heights `z, z + 1, …`, `n` of them, each at its window's arm and
`main_loop3`'s frame `fp`. -/
def spPathBytesR (d : Dict) (pcs : Array K) (ws : Array E) (fp : K) (l : ℕ) : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, z =>
    rowValR d (pcs.getD (spPcIdx (.sib l z)
        (logGTR d (ws.getD (8 + spSibWin l z) 0) (spWinArms (spSibWin l z)))) 1) fp ++
      spPathBytesR d pcs ws fp l n (z + 1)

/-- **Layer `l`'s bytes**, off `main_loop3`'s words `ws` and frame `fp`: its counter's four bytes
and its chains' bytes, in its `sp_layer` call's frame (looked up by the call's words), then its
path's. -/
def layerBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (ws : Array E) (fp : K)
    (l : ℕ) : List UInt8 :=
  let fol := frR d (fn_idx% sp_layer) (layerArgsR ws l) [ws.getD (56 + 2 * l) 0, ws.getD (57 + 2 * l) 0]
  let lw := (fwList d L fol (siteList T.layerFrame spLayerWordsList.length)).toArray
  let fpl := fol.getD 0
  let arms := (logGTList d 256 ((List.range 18).map fun g ↦ lw.getD g 0)).toArray
  (rowValR d (pcs.getD (spPcIdx (.ctr l) 0) 1) fpl).take 4 ++
    spChainBytesR d pcs lw arms l fpl Sphincs.chainCount 0 ++
    spPathBytesR d pcs ws fp l (Sphincs.layerHeights.getD l 0) 0

/-- Layers `l, l + 1, …`' bytes, `n` of them (`layerBytesR`). -/
def layersBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (ws : Array E) (fp : K) :
    ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, l => layerBytesR T d L pcs ws fp l ++ layersBytesR T d L pcs ws fp n (l + 1)

/-- FORS tree `ch`'s siblings' bytes at heights `z, z + 1, …`, `n` of them, at their windows'
arms (`fws`). -/
def forsSibBytesR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) (ch : ℕ) : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, z =>
    rowValR d (pcs.getD (spPcIdx (.forsSib ch z)
        (if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0)) 1) fp ++
      forsSibBytesR d pcs fws fp ch n (z + 1)

/-- FORS trees `ch, ch + 1, …`' bytes, `n` of them: each one's secret, then its siblings'. -/
def forsBytesR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) : ℕ → ℕ → List UInt8
  | 0, _ => []
  | n + 1, ch =>
    (rowValR d (pcs.getD (spPcIdx (.forsSecret ch) (fws.getD (2 * ch) 0)) 1) fp ++
      forsSibBytesR d pcs fws fp ch spHeight 0) ++ forsBytesR d pcs fws fp n (ch + 1)

/-- **A raw leanSPHINCS check, off `main_loop3`'s frame `fo`** (`Fast.spCsA`, `Sig.spSigOf`): the
claim's cells and the signature, its bytes `R`'s, the FORS trees', the layers'. -/
def sphincsCheckR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (fo : Option K) :
    List E × Sphincs.Signature :=
  let ws := (fwList d L fo (siteList T.sphincsFrame spWordsList.length)).toArray
  let fp := fo.getD 0
  let fws := (logGTList d spArms ((List.range (2 * spTrees)).map fun w ↦ ws.getD (13 + w) 0)).toArray
  ((List.range 8).map (ws.getD · 0),
    .ofBytes (rowValR d (pcs.getD (spPcIdx .rand 0) 1) fp ++ forsBytesR d pcs fws fp spTrees 0 ++
      layersBytesR T d L pcs ws fp 3 0))

/-! ## The reader is the frame map's -/

theorem spChainBytesR_eq (d : Dict) (pcs : Array K) (lw : Array E) (arms : Array ℕ) (l : ℕ) (fpl : K) :
    ∀ n i, spChainBytesR d pcs lw arms l fpl n i = (List.range' i n).flatMap fun i ↦
      if (if i % 2 = 0 then arms.getD (i / 2) 0 / 16 else arms.getD (i / 2) 0 % 16) = 15 then
        streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ (stCellW lw ((48 + 18 * i) / 16 - 3))
          (stCellW lw ((48 + 18 * i) / 16 - 3 + 1))
      else rowValR d (pcs.getD (spPcIdx (.chain l i) (arms.getD (i / 2) 0)) 1) fpl
  | 0, _ => rfl
  | n + 1, i => by
    rw [spChainBytesR, spChainBytesR_eq d pcs lw arms l fpl n (i + 1), List.range'_succ, List.flatMap_cons]

theorem spPathBytesR_eq (d : Dict) (pcs : Array K) (ws : Array E) (fp : K) (l : ℕ) :
    ∀ n z, spPathBytesR d pcs ws fp l n z = (List.range' z n).flatMap fun z ↦
      rowValR d (pcs.getD (spPcIdx (.sib l z)
        (logGTR d (ws.getD (8 + spSibWin l z) 0) (spWinArms (spSibWin l z)))) 1) fp
  | 0, _ => rfl
  | n + 1, z => by
    rw [spPathBytesR, spPathBytesR_eq d pcs ws fp l n (z + 1), List.range'_succ, List.flatMap_cons]

theorem layersBytesR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (ws : Array E)
    (fp : K) : ∀ n l, layersBytesR T d L pcs ws fp n l = (List.range' l n).flatMap (layerBytesR T d L pcs ws fp)
  | 0, _ => rfl
  | n + 1, l => by
    rw [layersBytesR, layersBytesR_eq T d L pcs ws fp n (l + 1), List.range'_succ, List.flatMap_cons]

theorem forsSibBytesR_eq (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) (ch : ℕ) : ∀ n z,
    forsSibBytesR d pcs fws fp ch n z = (List.range' z n).flatMap fun z ↦
      rowValR d (pcs.getD (spPcIdx (.forsSib ch z)
        (if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0)) 1) fp
  | 0, _ => rfl
  | n + 1, z => by
    rw [forsSibBytesR, forsSibBytesR_eq d pcs fws fp ch n (z + 1), List.range'_succ, List.flatMap_cons]

theorem forsBytesR_eq (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) : ∀ n ch,
    forsBytesR d pcs fws fp n ch = (List.range' ch n).flatMap fun ch ↦
      rowValR d (pcs.getD (spPcIdx (.forsSecret ch) (fws.getD (2 * ch) 0)) 1) fp ++
        forsSibBytesR d pcs fws fp ch spHeight 0
  | 0, _ => rfl
  | n + 1, ch => by
    rw [forsBytesR, forsBytesR_eq d pcs fws fp n (ch + 1), List.range'_succ, List.flatMap_cons]

theorem spNameW_eq {ws : Array E} {σ : Val}
    (h : ∀ j < spWordNames.length, ws.getD j 0 = σ (.n (spTabs.words.getD j 0))) :
    spNameW ws = spNameA spTabs σ := by
  funext x
  unfold spNameW spNameA
  cases hj : spWordIdx x with
  | none => rfl
  | some j => exact h j (spWordIdx_spec hj).1

theorem stCellW_eq {lw : Array E} {τ : Val}
    (h : ∀ j < slWordNames.length, lw.getD j 0 = τ (.n (spTabs.layer.getD j 0))) {m : ℕ}
    (hm : m < spStreamCells) : stCellW lw m = (spSt m).eval (slNameA spTabs τ) := by
  have hl : slWordNames.length = 59 := rfl
  unfold stCellW spSt
  split_ifs with h40
  · simp only [Tm.eval, slNameA, slWordIdx, spStreamCells]
    rw [h 58 (by omega)]
  · have hm' : m < spStreamCells - 1 := by omega
    simp only [Tm.eval, slNameA, slWordIdx, hm', ↓reduceIte]
    rw [h (18 + m) (by simp only [spStreamCells] at hm'; omega)]

/-- **Off the frame map's frame, the check is `Fast.spCsA` and `Sig.spSigOf`** of the hinted values
`Fast.svN` reads at the values `Extraction.freeAt R`, the lane table holding the first `256` powers
and the values' index `R`'s (`hR`). -/
theorem sphincsCheckR_eq {d : Dict} (hl : Lanes256 d) {R : List (Registers K × Vector UInt8 18)}
    (hR : ∀ pc fp, rowValR d pc fp = (Extraction.freeAt R ⟨pc, fp⟩).toList) (L : MemoryImage κ)
    (pcs : Array ℕ) (args : List E) :
    sphincsCheckR cellTabs d L (pcsK pcs) (frR d (fn_idx% main_loop3) args []) =
      (spCsA spTabs (framesR d L (fn_idx% main_loop3) args []),
        spSigOf (svN pcs (Extraction.freeAt R) (fun j a r ↦ (emGet d (callKey (canonIndex j) a r)).getD 0)
          (framesR d L) args)) := by
  have hlen : spWordsList.length = spWordNames.length := rfl
  have hlenl : spLayerWordsList.length = slWordNames.length := rfl
  have hsl : slWordNames.length = 59 := rfl
  generalize hσ' : framesR d L (fn_idx% main_loop3) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop3) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop3) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_main_loop3]
  have hfp : (emGet d (callKey (canonIndex (fn_idx% main_loop3)) args [])).getD 0 = fo.getD 0 := by
    rw [← hfo]
    rfl
  set fpl := fun l ↦ (emGet d (callKey (canonIndex (fn_idx% sp_layer)) (spLayerArgsA spTabs σ l)
    (spLayerRetsA spTabs σ l))).getD 0 with hfpl
  set τ := fun l ↦ framesR d L (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l)
    with hτ
  have hsv : svN pcs (Extraction.freeAt R) (fun j a r ↦ (emGet d (callKey (canonIndex j) a r)).getD 0)
      (framesR d L) args = spValsA spTabs pcs (Extraction.freeAt R) (fo.getD 0) fpl σ τ := by
    unfold svN
    simp only [hσ', hfp]
    rfl
  unfold sphincsCheckR
  dsimp only
  rw [Prod.mk.injEq, hsv]
  set vals := spValsA spTabs pcs (Extraction.freeAt R) (fo.getD 0) fpl σ τ with hvals
  set ws := (fwList d L fo (siteList cellTabs.sphincsFrame spWordsList.length)).toArray with hws'
  have hws : ∀ j < spWordNames.length, ws.getD j 0 = σ (.n (spTabs.words.getD j 0)) := fun j hj ↦ by
    rw [hws', sphincsFrame_list, fwList_map, getD_toArray_map_range _ _ (hlen ▸ hj), ← hσ,
      show spTabs.words = spWordsList.toArray from rfl, List.getD_toArray]
  have hnm := spNameW_eq hws
  have hw : ∀ x j, spWordIdx x = some j → ws.getD j 0 = spNameA spTabs σ x := fun x j hj ↦ by
    rw [← hnm, spNameW, hj]
  -- the FORS windows' arms
  have hfw : ∀ w < 2 * spTrees, ((logGTList d spArms ((List.range (2 * spTrees)).map fun w ↦
      ws.getD (13 + w) 0)).toArray).getD w 0 = spFwArmA spTabs σ w := fun w hw' ↦ by
    rw [logGTList_eq, List.map_map, getD_toArray_map_range _ _ hw', Function.comp_apply,
      hl.logGTR_eq (by decide), hw (.fw w) (13 + w) (by simp [spWordIdx, hw'])]
    rfl
  -- each layer's bytes
  have hlay : ∀ l < 3, layerBytesR cellTabs d L (pcsK pcs) ws (fo.getD 0) l =
      (vals (.ctr l)).toList.take 4 ++
        (List.range Sphincs.chainCount).flatMap (fun i ↦ (vals (.chain l i)).toList) ++
        (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z ↦ (vals (.sib l z)).toList := by
    intro l hl3
    have hargs : layerArgsR ws l = spLayerArgsA spTabs σ l := by rw [layerArgsR_eq, hnm]; rfl
    have ht0 : spWordIdx (.t l 0) = some (56 + 2 * l) := by
      simp only [spWordIdx, show l < 3 ∧ 0 < 2 from ⟨hl3, by decide⟩, ↓reduceIte, Nat.add_zero]
    have ht1 : spWordIdx (.t l 1) = some (57 + 2 * l) := by
      simp only [spWordIdx, show l < 3 ∧ 1 < 2 from ⟨hl3, by decide⟩, ↓reduceIte]
      congr 1
      omega
    have hrets : [ws.getD (56 + 2 * l) 0, ws.getD (57 + 2 * l) 0] = spLayerRetsA spTabs σ l := by
      rw [hw _ _ ht0, hw _ _ ht1]
      rfl
    unfold layerBytesR
    simp only [hargs, hrets]
    set fol := frR d (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l) with hfol
    have hτl : ∀ v, τ l (.n v) = fwR d L fol (cellOf (fn_idx% sp_layer) v) := fun v ↦ by
      rw [hτ, hfol, framesR_n, canon_sp_layer]
    set lw := (fwList d L fol (siteList cellTabs.layerFrame spLayerWordsList.length)).toArray with hlw'
    have hlw : ∀ j < slWordNames.length, lw.getD j 0 = τ l (.n (spTabs.layer.getD j 0)) := fun j hj ↦ by
      rw [hlw', layerFrame_list, fwList_map, getD_toArray_map_range _ _ (hlenl ▸ hj), ← hτl,
        show spTabs.layer = spLayerWordsList.toArray from rfl, List.getD_toArray]
    have harm : ∀ g < 18, ((logGTList d 256 ((List.range 18).map fun g ↦ lw.getD g 0)).toArray).getD g 0 =
        slGrpArmA spTabs (τ l) g := fun g hg ↦ by
      rw [logGTList_eq, List.map_map, getD_toArray_map_range _ _ hg, Function.comp_apply,
        hl.logGTR_eq le_rfl, hlw g (by omega)]
      unfold slGrpArmA slNameA
      simp only [slWordIdx, hg, ↓reduceIte]
      rfl
    rw [spChainBytesR_eq, spPathBytesR_eq, ← List.range_eq_range', ← List.range_eq_range']
    congr 1
    congr 1
    · rw [hR, getD_pcsK]
      rfl
    · refine flatMap_congr_left fun i hi ↦ ?_
      have hi : i < 36 := List.mem_range.1 hi
      rw [harm _ (by omega)]
      show _ = (spValsA spTabs pcs (Extraction.freeAt R) (fo.getD 0) fpl σ τ (.chain l i)).toList
      simp only [spValsA]
      have hdg : (if i % 2 = 0 then slGrpArmA spTabs (τ l) (i / 2) / 16
          else slGrpArmA spTabs (τ l) (i / 2) % 16) = slDigitA spTabs (τ l) i := rfl
      rw [hdg]
      split_ifs
      · rw [stCellW_eq hlw (m := (48 + 18 * i) / 16 - 3) (by simp only [spStreamCells]; omega),
          stCellW_eq hlw (m := (48 + 18 * i) / 16 - 3 + 1) (by simp only [spStreamCells]; omega)]
        simp [spEnd]
      · rw [hR, getD_pcsK]
        rfl
    · refine flatMap_congr_left fun z hz ↦ ?_
      have hz : z < Sphincs.layerHeights.getD l 0 := List.mem_range.1 hz
      have hwz : spSibWin l z < 5 := by
        unfold spSibWin spTopWin
        split_ifs <;> omega
      have hb : spWinArms (spSibWin l z) ≤ 256 := by unfold spWinArms; split_ifs <;> decide
      rw [hw (.win (spSibWin l z)) (8 + spSibWin l z) (by simp [spWordIdx, hwz]), hl.logGTR_eq hb,
        hR, getD_pcsK]
      rfl
  refine ⟨?_, ?_⟩
  · unfold spCsA spCs
    exact List.map_congr_left fun i hi ↦ hw (.c i) i (by simp [spWordIdx, List.mem_range.1 hi])
  · unfold spSigOf spSigBytes
    congr 1
    rw [forsBytesR_eq, layersBytesR_eq, ← List.range_eq_range', ← List.range_eq_range']
    congr 1
    congr 1
    · rw [hR, getD_pcsK]
      rfl
    · refine flatMap_congr_left fun ch hch ↦ ?_
      have hch : ch < spTrees := List.mem_range.1 hch
      rw [forsSibBytesR_eq, ← List.range_eq_range']
      congr 1
      · rw [hfw _ (by omega), hR, getD_pcsK]
        rfl
      · refine flatMap_congr_left fun z _ ↦ ?_
        rw [show (if z < spHalf then ((logGTList d spArms ((List.range (2 * spTrees)).map fun w ↦
            ws.getD (13 + w) 0)).toArray).getD (2 * ch) 0 else ((logGTList d spArms
              ((List.range (2 * spTrees)).map fun w ↦ ws.getD (13 + w) 0)).toArray).getD (2 * ch + 1) 0) =
            (if z < spHalf then spFwArmA spTabs σ (2 * ch) else spFwArmA spTabs σ (2 * ch + 1)) by
          rw [hfw _ (by omega), hfw _ (by omega)], hR, getD_pcsK]
        rfl
    · exact flatMap_congr_left fun l hl3 ↦ hlay l (List.mem_range.1 hl3)
end

end LeanVM.Guest.DecodeR
