module

import LeanVM.ToMathlib.List
public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: lean5000000INCS's signature off its frames

`sphincsSigR` (`Guest/DecodeR/Sphincs.lean`) reads `851` cells of `verify_sig_lean_sphincs`'
frame and, for each of its three layers, `86` cells of `sp_wots`' frame and the arms of `22`
selectors off the lane table: **`sphincsSig_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

/-! ## Cells' values -/

/-- `beWordAt 0 w`: a cell's number's last word, its bytes reversed. -/
theorem beWordAt_le {w : ℕ} (hw : w < 2 ^ 128) :
    LeanVM.Guest.B1.Sig.beWordAt.c0.price 0 w ≤ 541 := by
  have := op_div_le_128 (a := w) (b := 2 ^ 24) hw (by norm_num)
  have := op_div_le_128 (a := w) (b := 2 ^ 16) hw (by norm_num)
  have := op_div_le_128 (a := w) (b := 2 ^ 8) hw (by norm_num)
  have := op_mod_le_128 (a := w / 2 ^ 24) (b := 256) (by omega) (by norm_num)
  have := op_mod_le_128 (a := w / 2 ^ 16) (b := 256) (by omega) (by norm_num)
  have := op_mod_le_128 (a := w / 2 ^ 8) (b := 256) (by omega) (by norm_num)
  have := op_mod_le_128 (a := w) (b := 256) hw (by norm_num)
  have h1 : w / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h2 : w / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h3 : w / 2 ^ 8 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h4 : w % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [LeanVM.Guest.B1.Sig.beWordAt.c0.price_eq]
  generalize op .divide w (2 ^ 24) = x1 at *
  generalize op .divide w (2 ^ 16) = x2 at *
  generalize op .divide w (2 ^ 8) = x3 at *
  generalize op .modulo (w / 2 ^ 24) 256 = x4 at *
  generalize op .modulo (w / 2 ^ 16) 256 = x5 at *
  generalize op .modulo (w / 2 ^ 8) 256 = x6 at *
  generalize op .modulo w 256 = x7 at *
  generalize w / 2 ^ 24 % 256 = y1 at *
  generalize w / 2 ^ 16 % 256 = y2 at *
  generalize w / 2 ^ 8 % 256 = y3 at *
  generalize w % 256 = y4 at *
  bound_ops
  link_norm
  omega

/-! ## FORS, a layer -/

/-- FORS tree `c < 24`'s opening: its secret, `10` siblings. -/
theorem forsR_le (sec fs : Array E) {c : ℕ} (hc : c < 24) :
    forsR.c0.price sec fs c ≤ 12745 := by
  have e10 : Sphincs.forsTreeHeight = 10 := rfl
  have := cellNat_le (sec.getD c 0)
  have hf : ∀ {α : Type} (f : Fin Sphincs.forsTreeHeight → α),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun z ↦ forsR.c0.lam0.price fs c z + capture 2) 0 ≤
          Sphincs.forsTreeHeight * (757 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun z ↦ by
      have := z.isLt
      have := cellNat_le (fs.getD (10 * c + z.val) 0)
      rw [forsR.c0.lam0.price_eq]
      bound_ops
      link_norm
      omega
  rw [forsR.c0.price_eq, length_ofFnFrom]
  bound_by [hf]
  link_norm
  omega

/-- Layer `l < 3`'s signature: its counter, `64` chains' starts, its path. -/
theorem spLayerR_le (ws ps cs : Array E) {l : ℕ} (hl : l < 3) (layer : Sphincs.Layer) :
    spLayerR.c0.price ws ps cs l layer ≤ 50997 := by
  have e64 : Sphincs.chainCount = 64 := rfl
  have hh : Sphincs.layerHeight layer ≤ 10 := by
    unfold Sphincs.layerHeight
    split <;> decide
  have e3 : Sphincs.layerCount = 3 := rfl
  have := layer.isLt
  have hlh : LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price layer ≤ 76 := by
    have := Ext.op_le_word (o := .equal) (a := layer.val) (b := 2) (by omega) (by omega) (by decide)
    rw [LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price_eq]
    link_norm
    split <;> omega
  have hc := Guest.B1.Sig.cellNat_lt (ws.getD (2 + 5 * l) 0)
  have := cellNat_le (ws.getD (2 + 5 * l) 0)
  have := beWordAt_le hc
  have hb : LeanVM.Guest.B1.Sig.beWordAt 0 (LeanVM.Guest.B1.Sig.cellNat (ws.getD (2 + 5 * l) 0)) <
      2 ^ 32 := by
    unfold LeanVM.Guest.B1.Sig.beWordAt; omega
  have h64 : ∀ {α : Type} (f : Sphincs.ChainIndex → α),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ spLayerR.c0.lam0.price cs i + capture 1) 0 ≤
          Sphincs.chainCount * (113 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun i ↦ by
      have := cellNat_le (cs.getD i.val 0)
      rw [spLayerR.c0.lam0.price_eq]
      link_norm
      omega
  have hp : ∀ {α : Type} (f : Fin (Sphincs.layerHeight layer) → α),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun j ↦ spLayerR.c0.lam1.price ps l layer j + capture 3) 0 ≤
          Sphincs.layerHeight layer * (791 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by omega) f _ fun j ↦ by
      have := j.isLt
      have := cellNat_le (ps.getD (10 * l + j.val) 0)
      rw [spLayerR.c0.lam1.price_eq]
      bound_ops
      link_norm
      omega
  rw [spLayerR.c0.price_eq, length_ofFnFrom, length_ofFnFrom]
  bound_by [h64, hp]
  bound_ops
  link_norm
  omega

/-- **A path's siblings off a frame** (`sibsFrom`), `n` of them: a bit's word and one pair's
child's a sibling. -/
theorem sibsFrom_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (fo : Option K) {bits kids kids1 : Array ℕ}
    (hb : Small bits) (hk : Small kids) (hk1 : Small kids1) : ∀ n k, k + n < 2 ^ 62 →
      Auto.LeanVM.Guest.DecodeR.sibsFrom.c0.price d L fo bits kids kids1 k n ≤
        n * (2 * cW + 3400) + 100
  | 0, k, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.sibsFrom.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, k, hn => by
    have := sibsFrom_le h fo hb hk hk1 n (k + 1) (by omega)
    have := siteAt_le hb (k := k) (by omega)
    have := siteAt_le hk (k := k) (by omega)
    have := siteAt_le hk1 (k := k) (by omega)
    have := fwR_le h fo (siteAt_lt14 hb k)
    have := fwR_le h fo (siteAt_lt14 hk k)
    have := fwR_le h fo (siteAt_lt14 hk1 k)
    rw [Auto.LeanVM.Guest.DecodeR.sibsFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    split <;> split <;> omega

/-! ## `sp_wots`' chains -/

/-- The selectors' arms off the lane table (`wotsLogs`), groups from `g`. -/
theorem wotsLogs_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) :
    ∀ (g : ℕ) (l : List E), g + l.length < 2 ^ 62 →
      Auto.LeanVM.Guest.DecodeR.wotsLogs.c0.price d g l ≤ l.length * 800 + 60
  | g, [], _ => by
    rw [Auto.LeanVM.Guest.DecodeR.wotsLogs.c0.price_eq]
    link_norm
    omega
  | g, x :: l, hg => by
    have := logGTR_le h x (b := 64) (by omega)
    have := logGTR_le h x (b := 4) (by omega)
    have := wotsLogs_le h (g + 1) l (by simp at hg; omega)
    rw [Auto.LeanVM.Guest.DecodeR.wotsLogs.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    split <;> link_norm <;> omega

/-- Chains `i, i + 1, …`' starts off `sp_wots`' frame (`wotsStartsFrom`), `n` of them: each
its arm's cell and its word. -/
theorem wotsStartsFrom_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ}
    {pdl₀ : K → ℕ} {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (w : Option K) {T : CellTabs}
    (hT : TabsSmall T) {ks : Array ℕ} (hks : ∀ j, ks.getD j 0 < 64) :
    ∀ n i, i + n ≤ 64 →
      Auto.LeanVM.Guest.DecodeR.wotsStartsFrom.c0.price T d L w ks i n ≤ n * (cW + 2700) + 100
  | 0, i, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.wotsStartsFrom.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, hn => by
    have := wotsStartsFrom_le h w hT hks n (i + 1) (by omega)
    have := hks (i / 3)
    have := siteAt_le hT.wotsStarts (k := 64 * i + ks.getD (i / 3) 0) (by omega)
    have := fwR_le h w (siteAt_lt14 hT.wotsStarts (64 * i + ks.getD (i / 3) 0))
    rw [Auto.LeanVM.Guest.DecodeR.wotsStartsFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    generalize 64 * i + ks.getD (i / 3) 0 = k at *
    link_norm
    rw [Nat.succ_mul]
    omega

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- **`sp_wots`' chain starts off its frame**: `22` selectors and their arms, `64` starts. -/
theorem wotsChainsR_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (w : Option K) : wotsChainsR.c0.price T d L w ≤ 321000 := by
  have hks : ∀ j, ((wotsLogs d 0 (fwSitesFrom d L w T.wotsSels 0 22)).toArray).getD j 0 < 64 :=
    fun j ↦ by
      rw [List.getD_toArray, List.getD_eq_getElem?_getD]
      cases hj : (wotsLogs d 0 (fwSitesFrom d L w T.wotsSels 0 22))[j]? with
      | none => simp
      | some x => exact wotsLogs_lt d 0 _ x (List.mem_of_getElem? hj)
  have := fwSitesFrom_le (h L) w hT.wotsSels 22 0 (by omega)
  have := wotsLogs_le (h L) 0 (fwSitesFrom d L w T.wotsSels 0 22)
    (by simp only [length_fwSitesFrom]; omega)
  have := wotsStartsFrom_le (h L) w hT hks 64 0 (by omega)
  rw [wotsChainsR.c0.price_eq]
  simp only [length_fwSitesFrom, length_wotsLogs, length_wotsStartsFrom] at *
  link_norm
  omega

/-! ## The signature -/

theorem wotsArgsR_le (ws : Array E) {l : ℕ} (hl : l < 3) : wotsArgsR.c0.price ws l ≤ 617 := by
  rw [wotsArgsR.c0.price_eq]
  bound_ops
  link_norm
  omega

theorem wotsRetsR_le (ws : Array E) {l : ℕ} (hl : l < 3) : wotsRetsR.c0.price ws l ≤ 184 := by
  rw [wotsRetsR.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- Layer `l < 3`'s `sp_wots` frame and its chains: the frame's lookup on a key of `5` words. -/
theorem wotsLayer_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (ws : Array E) (l : ℕ) :
    frRC.price d (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l) +
      wotsChainsR.c0.price T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l)) ≤ 341000 := by
  have := fr_le (h L) (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l) (w := 5) rfl (by omega)
  have := wotsChainsR_le h hT L (frR d (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l))
  omega

/-- **lean5000000INCS's signature off its frames**: `851` cells of `verify_sig_lean_sphincs`' frame,
three layers' `sp_wots` frames. -/
theorem sphincsSig_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : sphincsSigRC.price T d L fo ≤ 3114000 := by
  have e24 : Sphincs.forsTreeCount = 24 := rfl
  have e3 : Sphincs.layerCount = 3 := rfl
  have hfors : ∀ {α : Type} (f : Sphincs.ForsTreeIndex → α) (c0 c1 : Array E),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun c ↦ sphincsSigRC.lam0.price c0 c1 c + capture 2) 0 ≤
          Sphincs.forsTreeCount * (12735 + Ext.step) + last := fun f c0 c1 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun c ↦ by
      have := c.isLt
      have := forsR_le c1 c0 (c := c.val) (by omega)
      rw [sphincsSigRC.lam0.price_eq]
      link_norm
      omega
  have hon : ∀ a, a < 3 → LeanVM.Ram.Auto.Fin.ofNat.c2.price a ≤ 47 := fun a ha ↦ by
    rw [LeanVM.Ram.Auto.Fin.ofNat.c2.price_eq]
    bound_ops
    link_norm
    omega
  have := fwSitesFrom_le (h L) fo hT.sphincsWords 17 0 (by omega)
  have := fwSitesFrom_le (h L) fo hT.forsSecrets 24 0 (by omega)
  have := sibsFrom_le (h L) fo hT.forsBits hT.forsKids hT.forsKids1 240 0 (by omega)
  have := sibsFrom_le (h L) fo hT.pathBits hT.pathKids hT.pathKids1 30 0 (by omega)
  have hws := fun l ↦ wotsLayer_le h hT L (fwSitesFrom d L fo T.sphincsWords 0 17).toArray l
  rw [sphincsSigRC.price_eq, length_ofFnFrom]
  bound_by [hfors, hon, wotsArgsR_le, wotsRetsR_le, spLayerR_le, cellNat_le]
  have := hws 0
  have := hws 1
  have := hws 2
  simp only [length_fwSitesFrom, length_sibsFrom] at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
