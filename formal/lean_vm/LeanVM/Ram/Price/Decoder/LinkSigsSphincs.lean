module

public import LeanVM.Ram.Price.Decoder.LinkSigsXmss

/-!
# Compiled prices: leanSPHINCS's signature off its frames

`sphincsSigR` (`Guest/DecodeR/Sphincs.lean`) reads `851` cells of `verify_sig_lean_sphincs`'
frame and, for each of its three layers, `86` cells of `sp_wots`' frame and `64` logarithms by
search: **`sphincsSig_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Cost (PrimitiveOperation)

@[expose] public section

/-! ## Cells' values -/

/-- A path entry's sibling (`sibR`): the bit's word compared, a pair's child. -/
theorem sibR_le (bits kids kids1 : Array E) (k : ℕ) : sibR.c0.price bits kids kids1 k ≤ 507 := by
  rw [sibR.c0.price_eq]
  link_norm
  split <;> split <;> omega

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
theorem forsR_le (sec fb fk fk1 : Array E) {c : ℕ} (hc : c < 24) :
    forsR.c0.price sec fb fk fk1 c ≤ 12745 := by
  have e10 : Sphincs.forsTreeHeight = 10 := rfl
  have := cellNat_le (sec.getD c 0)
  have hf : ∀ {α : Type} (f : Fin Sphincs.forsTreeHeight → α),
      LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.ofFnFrom.c0.price f
        (fun z ↦ forsR.c0.lam0.price fb fk fk1 c z + capture 4) 0 ≤
          Sphincs.forsTreeHeight * (757 + Ext.step) + last := fun f ↦
    ofFnFrom_le_const (by decide) f _ fun z ↦ by
      have := z.isLt
      have := sibR_le fb fk fk1 (10 * c + z.val)
      have := cellNat_le (sibR fb fk fk1 (10 * c + z.val))
      rw [forsR.c0.lam0.price_eq]
      bound_ops
      link_norm
      omega
  rw [forsR.c0.price_eq, length_ofFnFrom']
  bound_by [hf]
  link_norm
  omega

/-- Layer `l < 3`'s signature: its counter, `64` chains' starts, its path. -/
theorem spLayerR_le (ws pb pk pk1 cs : Array E) {l : ℕ} (hl : l < 3) (layer : Sphincs.Layer) :
    spLayerR.c0.price ws pb pk pk1 cs l layer ≤ 50997 := by
  have e64 : Sphincs.chainCount = 64 := rfl
  have hh : Sphincs.layerHeight layer ≤ 10 := by
    unfold Sphincs.layerHeight
    split <;> decide
  have e3 : Sphincs.layerCount = 3 := rfl
  have := layer.isLt
  have hlh : LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price layer ≤ 76 := by
    have := op_le_word' (o := .equal) (a := layer.val) (b := 2) (by omega) (by omega) (by decide)
    rw [LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price_eq]
    link_norm
    split <;> omega
  have hc := cellNat_lt (ws.getD (2 + 5 * l) 0)
  have := cellNat_le (ws.getD (2 + 5 * l) 0)
  have := beWordAt_le hc
  have hb : LeanVM.Guest.B1.Sig.beWordAt 0 (LeanVM.Guest.B1.Sig.cellNat (ws.getD (2 + 5 * l) 0)) <
      2 ^ 32 := by
    unfold LeanVM.Guest.B1.Sig.beWordAt; omega
  have h64 : ∀ {α : Type} (f : Sphincs.ChainIndex → α),
      LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ spLayerR.c0.lam0.price cs i + capture 1) 0 ≤
          Sphincs.chainCount * (113 + Ext.step) + last := fun f ↦
    ofFnFrom_le_const (by decide) f _ fun i ↦ by
      have := cellNat_le (cs.getD i.val 0)
      rw [spLayerR.c0.lam0.price_eq]
      link_norm
      omega
  have hp : ∀ {α : Type} (f : Fin (Sphincs.layerHeight layer) → α),
      LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.ofFnFrom.c0.price f
        (fun j ↦ spLayerR.c0.lam1.price pb pk pk1 l layer j + capture 5) 0 ≤
          Sphincs.layerHeight layer * (791 + Ext.step) + last := fun f ↦
    ofFnFrom_le_const (by omega) f _ fun j ↦ by
      have := j.isLt
      have := sibR_le pb pk pk1 (10 * l + j.val)
      have := cellNat_le (sibR pb pk pk1 (10 * l + j.val))
      rw [spLayerR.c0.lam1.price_eq]
      bound_ops
      link_norm
      omega
  rw [spLayerR.c0.price_eq, length_ofFnFrom', length_ofFnFrom']
  bound_by [h64, hp]
  bound_ops
  link_norm
  omega

/-! ## `sp_wots`' chains -/

/-- Chain `i < 64`'s start cell (`wotsCells`' closure): its selector's logarithm. -/
theorem wotsCell_le {T : CellTabs} (hT : SmallTabs T) {lanes : List ℕ}
    (hl : ∀ x ∈ lanes, x < 2 ^ 64) (sels : Array E) {i : ℕ} (hi : i < 64) :
    wotsCells.c0.lam0.price T lanes sels i ≤ 20409 := by
  have hm : (if i / 3 < 21 then 64 else 4) ≤ 64 := by split <;> omega
  have := logGTWith_le hl (sels.getD (i / 3) 0) (m := if i / 3 < 21 then 64 else 4) (by omega)
  have hg := logGTWith_lt lanes (sels.getD (i / 3) 0)
    (b := if i / 3 < 21 then 64 else 4) (by split <;> omega)
  have := siteAt_le hT.wotsStarts (k := 64 * i + LeanVM.Guest.Fast.logGTWith lanes
    (sels.getD (i / 3) 0) (if i / 3 < 21 then 64 else 4)) (by omega)
  rw [wotsCells.c0.lam0.price_eq]
  bound_ops
  by_cases hc : i / 3 < 21 <;> simp only [hc, ↓reduceIte] at * <;> link_norm <;> omega

/-- The `64` chains' start cells. -/
theorem wotsCells_le {T : CellTabs} (hT : SmallTabs T) {lanes : List ℕ}
    (hl : ∀ x ∈ lanes, x < 2 ^ 64) (sels : Array E) :
    wotsCells.c0.price T lanes sels ≤ 1354157 := by
  have hm : ∀ f : ℕ → ℕ, List.map.c0.price f
      (fun i ↦ wotsCells.c0.lam0.price T lanes sels i + capture 3) (List.range 64) ≤
        64 * (20276 + Ext.step) + (case + body) := fun f ↦ by
    simpa using map_le_mem f (fun i ↦ wotsCells.c0.lam0.price T lanes sels i + capture 3)
      (c := 20276) (List.range 64) fun i hi ↦ by
        have := wotsCell_le hT hl sels (List.mem_range.1 hi)
        link_norm
        omega
  rw [wotsCells.c0.price_eq]
  bound_by [hm, rangeLoop_le']
  link_norm
  omega

theorem mem_wotsCells_lt {T : CellTabs} {lanes : List ℕ} {sels : Array E} {c : ℕ}
    (h : c ∈ wotsCells T lanes sels) : c < 2 ^ 16 := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  exact siteAt_lt _ _

@[simp] theorem length_wotsCells (T : CellTabs) (lanes : List ℕ) (sels : Array E) :
    (wotsCells T lanes sels).length = 64 := by
  simp [wotsCells]

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- **`sp_wots`' chain starts off its frame**: `22` selectors, `64` starts. -/
theorem wotsChainsR_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (L : MemoryImage κ)
    (w : Option K) : wotsChainsR.c0.price T lanes d L w ≤ 2441293 := by
  have := siteMap_le hT.wotsSels (n := 22) (by omega)
  have := fwList_le h L w _ fun c hc ↦ mem_siteList_lt (a := T.wotsSels) (n := 22) hc
  have := wotsCells_le hT hl (fwList d L w (siteList T.wotsSels 22)).toArray
  have := fwList_le h L w _ fun c hc ↦ mem_wotsCells_lt (T := T) (lanes := lanes)
    (sels := (fwList d L w (siteList T.wotsSels 22)).toArray) hc
  rw [wotsChainsR.c0.price_eq]
  bound_by [rangeLoop_le']
  simp only [length_fwList, length_siteList, length_wotsCells] at *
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
theorem wotsLayer_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (L : MemoryImage κ) (ws : Array E)
    (l : ℕ) :
    frRC.price d 20 (wotsArgsR ws l) (wotsRetsR ws l) +
      wotsChainsR.c0.price T lanes d L (frR d 20 (wotsArgsR ws l) (wotsRetsR ws l)) ≤
        2450450 := by
  have := fr_le h 20 (wotsArgsR ws l) (wotsRetsR ws l) (w := 5) rfl (by omega)
  have := wotsChainsR_le h hT hl L (frR d 20 (wotsArgsR ws l) (wotsRetsR ws l))
  omega

/-- **leanSPHINCS's signature off its frames**: `851` cells of `verify_sig_lean_sphincs`' frame,
three layers' `sp_wots` frames. -/
theorem sphincsSig_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T)
    {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (L : MemoryImage κ)
    (fo : Option K) : sphincsSigRC.price T lanes d L fo ≤ 19185933 := by
  have e24 : Sphincs.forsTreeCount = 24 := rfl
  have e3 : Sphincs.layerCount = 3 := rfl
  have hfors : ∀ {α : Type} (f : Sphincs.ForsTreeIndex → α) (c0 c1 c2 c3 : Array E),
      LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.ofFnFrom.c0.price f
        (fun c ↦ sphincsSigRC.lam0.price c0 c1 c2 c3 c + capture 4) 0 ≤
          Sphincs.forsTreeCount * (12735 + Ext.step) + last := fun f c0 c1 c2 c3 ↦
    ofFnFrom_le_const (by decide) f _ fun c ↦ by
      have := c.isLt
      have := forsR_le c0 c3 c2 c1 (c := c.val) (by omega)
      rw [sphincsSigRC.lam0.price_eq]
      link_norm
      omega
  have hon : ∀ a, a < 3 → LeanVM.Ram.Auto.Fin.ofNat.c2.price a ≤ 47 := fun a ha ↦ by
    rw [LeanVM.Ram.Auto.Fin.ofNat.c2.price_eq]
    bound_ops
    link_norm
    omega
  have hsite : ∀ (a : Array ℕ), Small a → ∀ n, n < 2 ^ 64 →
      List.map.c0.price (siteAt a) (fun k ↦ vsPiRC.lam0.price a k + capture 1) (List.range n) ≤
        n * 518 + 54 := fun a ha n hn ↦ siteMap_le ha hn
  have hfw : ∀ (a : Array ℕ) n, fwList.c0.price d L fo (siteList a n) ≤ n * 12363 + 54 :=
    fun a n ↦ by
      simpa using fwList_le h L fo (siteList a n) fun c hc ↦ mem_siteList_lt hc
  have hws := fun l ↦ wotsLayer_le h hT hl L (fwList d L fo (siteList T.sphincsWords 17)).toArray l
  rw [sphincsSigRC.price_eq, length_ofFnFrom']
  bound_by [rangeLoop_le', hfors, hon, hfw, wotsArgsR_le, wotsRetsR_le, spLayerR_le, cellNat_le]
  have := hws 0
  have := hws 1
  have := hws 2
  have := hsite _ hT.sphincsWords 17 (by omega)
  have := hsite _ hT.forsSecrets 24 (by omega)
  have := hsite _ hT.forsBits 240 (by omega)
  have := hsite _ hT.forsKids 240 (by omega)
  have := hsite _ hT.forsKids1 240 (by omega)
  have := hsite _ hT.pathBits 30 (by omega)
  have := hsite _ hT.pathKids 30 (by omega)
  have := hsite _ hT.pathKids1 30 (by omega)
  simp only [length_fwList, length_siteList] at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
