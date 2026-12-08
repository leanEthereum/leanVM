module

import LeanVM.ToMathlib.List
public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: leanSPHINCS's signature off its frames

`sphincsSigR` (`Guest/DecodeR/Sphincs.lean`) reads `41` words, `56` secret cells, `560` FORS and
`60` layer sibling cells of `verify_sig_lean_sphincs`' frame and, for each of its three layers,
`24` group words and `144` start cells of `sp_wots`' frame, the arms of the groups' words and the
counters' marks off the lane table: **`sphincsSig_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

/-! ## FORS, a layer -/

/-- FORS tree `c < 28`'s opening: its secret, `10` siblings, two cells each. -/
theorem forsR_le (sec fs : Array E) {c : ℕ} (hc : c < 28) :
    forsR.c0.price sec fs c ≤ 16000 := by
  have e10 : Sphincs.forsTreeHeight = 10 := rfl
  have hf : ∀ {α : Type} (f : Fin Sphincs.forsTreeHeight → α),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun z ↦ forsR.c0.lam0.price fs c z + capture 2) 0 ≤
          Sphincs.forsTreeHeight * (1000 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun z ↦ by
      have := z.isLt
      rw [forsR.c0.lam0.price_eq]
      generalize fs.getD (2 * (10 * c + z.val)) 0 = a0 at *
      generalize fs.getD (2 * (10 * c + z.val) + 1) 0 = a1 at *
      have := cellNat_le a0
      have := cellNat_le a1
      value_ops a0, a1
      bound_ops
      link_norm
      omega
  rw [forsR.c0.price_eq, length_ofFnFrom]
  bound_by [hf]
  generalize sec.getD (2 * c) 0 = a0 at *
  generalize sec.getD (2 * c + 1) 0 = a1 at *
  have := cellNat_le a0
  have := cellNat_le a1
  value_ops a0, a1
  bound_ops
  link_norm
  omega

/-- Layer `l < 3`'s signature: its counter's four marks' arms, `72` chains' starts, its path. -/
theorem spLayerR_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ}
    {pdl₀ : K → ℕ} {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (ws ls : Array E)
    (cs : Array Sphincs.Digest) {l : ℕ} (hl : l < 3) (layer : Sphincs.Layer) :
    spLayerR.c0.price d ws ls cs l layer ≤ 60000 := by
  have e72 : Sphincs.chainCount = 72 := rfl
  have e3 : Sphincs.layerCount = 3 := rfl
  have hh : Sphincs.layerHeight layer ≤ 10 := by
    unfold Sphincs.layerHeight
    split <;> decide
  have hlay := layer.isLt
  have hlh : LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price layer ≤ 76 := by
    have := Ext.op_le_word (o := .equal) (a := layer.val) (b := 2) (by omega) (by omega) (by decide)
    rw [LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price_eq]
    link_norm
    split <;> omega
  have h72 : ∀ {α : Type} (f : Sphincs.ChainIndex → α),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ spLayerR.c0.lam0.price cs i + capture 1) 0 ≤
          Sphincs.chainCount * (100 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun i ↦ by
      rw [spLayerR.c0.lam0.price_eq]
      mask_op 0, (by norm_num), Sphincs.digestBits
      link_norm
      omega
  have hp : ∀ {α : Type} (f : Fin (Sphincs.layerHeight layer) → α),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun j ↦ spLayerR.c0.lam1.price ls l layer j + capture 3) 0 ≤
          Sphincs.layerHeight layer * (1000 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by omega) f _ fun j ↦ by
      have := j.isLt
      rw [spLayerR.c0.lam1.price_eq]
      generalize ls.getD (2 * (10 * l + j.val)) 0 = a0 at *
      generalize ls.getD (2 * (10 * l + j.val) + 1) 0 = a1 at *
      have := cellNat_le a0
      have := cellNat_le a1
      value_ops a0, a1
      bound_ops
      link_norm
      omega
  have := logGTR_le h (ws.getD (2 + 4 * l) 0) (b := 256) (by omega)
  have := logGTR_le h (ws.getD (3 + 4 * l) 0) (b := 256) (by omega)
  have := logGTR_le h (ws.getD (4 + 4 * l) 0) (b := 256) (by omega)
  have := logGTR_le h (ws.getD (5 + 4 * l) 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD (2 + 4 * l) 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD (3 + 4 * l) 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD (4 + 4 * l) 0) (b := 256) (by omega)
  have := logGTR_lt d (ws.getD (5 + 4 * l) 0) (b := 256) (by omega)
  rw [spLayerR.c0.price_eq, length_ofFnFrom, length_ofFnFrom]
  generalize logGTR d (ws.getD (2 + 4 * l) 0) 256 = x0 at *
  generalize logGTR d (ws.getD (3 + 4 * l) 0) 256 = x1 at *
  generalize logGTR d (ws.getD (4 + 4 * l) 0) 256 = x2 at *
  generalize logGTR d (ws.getD (5 + 4 * l) 0) 256 = x3 at *
  have := Ext.op_le_word (o := .multiply) (a := 4) (b := l) (by omega) (by omega)
  have := Ext.op_le_word (o := .add) (a := 2) (b := 4 * l) (by omega) (by omega)
  have := Ext.op_le_word (o := .add) (a := 3) (b := 4 * l) (by omega) (by omega)
  have := Ext.op_le_word (o := .add) (a := 4) (b := 4 * l) (by omega) (by omega)
  have := Ext.op_le_word (o := .add) (a := 5) (b := 4 * l) (by omega) (by omega)
  have := Ext.op_shl_one_le_word (k := 24) (by omega)
  have := Ext.op_shl_one_le_word (k := 16) (by omega)
  have := Ext.op_shl_one_le_word (k := 8) (by omega)
  have := Ext.op_le_word (o := .multiply) (a := x0) (b := 2 ^ 24) (by omega) (by omega)
  have := Ext.op_le_word (o := .multiply) (a := x1) (b := 2 ^ 16) (by omega) (by omega)
  have := Ext.op_le_word (o := .multiply) (a := x2) (b := 2 ^ 8) (by omega) (by omega)
  have := Ext.op_le_word (o := .add) (a := x0 * 2 ^ 24) (b := x1 * 2 ^ 16) (by omega) (by omega)
  have := Ext.op_le_word (o := .add) (a := x0 * 2 ^ 24 + x1 * 2 ^ 16) (b := x2 * 2 ^ 8)
    (by omega) (by omega)
  have := Ext.op_le_word (o := .add) (a := x0 * 2 ^ 24 + x1 * 2 ^ 16 + x2 * 2 ^ 8) (b := x3)
    (by omega) (by omega)
  have := Ext.op_le_word (o := .bitwiseAnd) (a := x0 * 2 ^ 24 + x1 * 2 ^ 16 + x2 * 2 ^ 8 + x3)
    (b := 2 ^ 32 - 1) (by omega) (by omega)
  bound_by [h72, hp]
  link_norm
  omega

/-! ## `sp_wots`' chains -/

/-- The groups' arms off the lane table (`wotsLogs`). -/
theorem wotsLogs_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ}
    {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) :
    ∀ l : List E, Auto.LeanVM.Guest.DecodeR.wotsLogs.c0.price d l ≤ l.length * 700 + 60
  | [] => by
    rw [Auto.LeanVM.Guest.DecodeR.wotsLogs.c0.price_eq]
    link_norm
    omega
  | x :: l => by
    have := logGTR_le h x (b := 64) (by omega)
    have := wotsLogs_le h l
    rw [Auto.LeanVM.Guest.DecodeR.wotsLogs.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    omega

theorem wotsLogs_lt (d : Dict) : ∀ (l : List E), ∀ x ∈ wotsLogs d l, x < 64
  | [], x, hx => by rw [wotsLogs] at hx; exact absurd hx List.not_mem_nil
  | y :: l, x, hx => by
    rw [wotsLogs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact logGTR_lt d y (by norm_num)
    · exact wotsLogs_lt d l x hx

@[simp] theorem length_wotsStartsFrom {κ : ℕ} (T : CellTabs) (d : Dict) (L : MemoryImage κ)
    (w : Option K) (ks : Array ℕ) : ∀ n i, (wotsStartsFrom T d L w ks i n).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (length_wotsStartsFrom T d L w ks n (i + 1))

/-- Chains `i, i + 1, …`' starts off `sp_wots`' frame (`wotsStartsFrom`), `n` of them: each two
cells at its group's arm, their value. -/
theorem wotsStartsFrom_le {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ}
    {pdl₀ : K → ℕ} {cW cL : ℕ} (h : ReadOK d L dl₀ pdl₀ cW cL) (w : Option K) {T : CellTabs}
    (hT : TabsSmall T) {ks : Array ℕ} (hks : ∀ j, ks.getD j 0 < 64) :
    ∀ n i, i + n ≤ 72 →
      Auto.LeanVM.Guest.DecodeR.wotsStartsFrom.c0.price T d L w ks i n ≤ n * (2 * cW + 4500) + 100
  | 0, i, _ => by
    rw [Auto.LeanVM.Guest.DecodeR.wotsStartsFrom.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, hn => by
    have := wotsStartsFrom_le h w hT hks n (i + 1) (by omega)
    have := hks (i / 3)
    have := siteAt_le hT.wotsStarts (k := 64 * (2 * i) + ks.getD (i / 3) 0) (by omega)
    have := siteAt_le hT.wotsStarts (k := 64 * (2 * i + 1) + ks.getD (i / 3) 0) (by omega)
    have := fwR_le h w (siteAt_lt14 hT.wotsStarts (64 * (2 * i) + ks.getD (i / 3) 0))
    have := fwR_le h w (siteAt_lt14 hT.wotsStarts (64 * (2 * i + 1) + ks.getD (i / 3) 0))
    rw [Auto.LeanVM.Guest.DecodeR.wotsStartsFrom.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    generalize fwR d L w (siteAt T.wotsStarts (64 * (2 * i) + ks.getD (i / 3) 0)) = c0 at *
    generalize fwR d L w (siteAt T.wotsStarts (64 * (2 * i + 1) + ks.getD (i / 3) 0)) = c1 at *
    have := cellNat_le c0
    have := cellNat_le c1
    value_ops c0, c1
    bound_ops
    link_norm
    rw [Nat.succ_mul n]
    omega

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- **`sp_wots`' chain starts off its frame**: `24` group words and their arms, `72` starts. -/
theorem wotsChainsR_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (w : Option K) : wotsChainsR.c0.price T d L w ≤ 563000 := by
  have hks : ∀ j, ((wotsLogs d (fwSitesFrom d L w T.wotsGroups 0 24)).toArray).getD j 0 < 64 :=
    fun j ↦ by
      rw [List.getD_toArray, List.getD_eq_getElem?_getD]
      cases hj : (wotsLogs d (fwSitesFrom d L w T.wotsGroups 0 24))[j]? with
      | none => simp
      | some x => exact wotsLogs_lt d _ x (List.mem_of_getElem? hj)
  have := fwSitesFrom_le (h L) w hT.wotsGroups 24 0 (by omega)
  have := wotsLogs_le (h L) (fwSitesFrom d L w T.wotsGroups 0 24)
  have := wotsStartsFrom_le (h L) w hT hks 72 0 (by omega)
  rw [wotsChainsR.c0.price_eq]
  simp only [length_fwSitesFrom, length_wotsLogs, length_wotsStartsFrom] at *
  link_norm
  omega

/-! ## The signature -/

theorem wotsArgsR_le (ws : Array E) {l : ℕ} (hl : l < 3) : wotsArgsR.c0.price ws l ≤ 1000 := by
  rw [wotsArgsR.c0.price_eq]
  bound_ops
  link_norm
  omega

theorem wotsRetsR_le (ws : Array E) {l : ℕ} (hl : l < 3) : wotsRetsR.c0.price ws l ≤ 520 := by
  rw [wotsRetsR.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- Layer `l < 3`'s `sp_wots` frame and its chains: the frame's lookup on a key of `9` words. -/
theorem wotsLayer_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (ws : Array E) (l : ℕ) :
    frRC.price d (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l) +
      wotsChainsR.c0.price T d L (frR d (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l)) ≤
        600000 := by
  have := fr_le (h L) (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l) (w := 9) rfl (by omega)
  have := wotsChainsR_le h hT L (frR d (fn_idx% sp_wots) (wotsArgsR ws l) (wotsRetsR ws l))
  omega

/-- **leanSPHINCS's signature off its frames**: `717` cells of `verify_sig_lean_sphincs`' frame,
three layers' `sp_wots` frames. -/
theorem sphincsSig_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : sphincsSigRC.price T d L fo ≤ 4400000 := by
  have e28 : Sphincs.forsTreeCount = 28 := rfl
  have e3 : Sphincs.layerCount = 3 := rfl
  have hfors : ∀ {α : Type} (f : Sphincs.ForsTreeIndex → α) (c0 c1 : Array E),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun c ↦ sphincsSigRC.lam0.price c0 c1 c + capture 2) 0 ≤
          Sphincs.forsTreeCount * (16100 + Ext.step) + last := fun f c0 c1 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun c ↦ by
      have := c.isLt
      have := forsR_le c0 c1 (c := c.val) (by omega)
      rw [sphincsSigRC.lam0.price_eq]
      link_norm
      omega
  have hon : ∀ a, a < 3 → LeanVM.Ram.Auto.Fin.ofNat.c2.price a ≤ 47 := fun a ha ↦ by
    rw [LeanVM.Ram.Auto.Fin.ofNat.c2.price_eq]
    bound_ops
    link_norm
    omega
  have := fwSitesFrom_le (h L) fo hT.sphincsWords 41 0 (by omega)
  have := fwSitesFrom_le (h L) fo hT.forsSecrets 56 0 (by omega)
  have := fwSitesFrom_le (h L) fo hT.forsSibs 560 0 (by omega)
  have := fwSitesFrom_le (h L) fo hT.layerSibs 60 0 (by omega)
  have hws := fun l ↦ wotsLayer_le h hT L (fwSitesFrom d L fo T.sphincsWords 0 41).toArray l
  have hsp := fun cs (l : ℕ) (hl : l < 3) (layer : Sphincs.Layer) ↦
    spLayerR_le (h L) (fwSitesFrom d L fo T.sphincsWords 0 41).toArray
      (fwSitesFrom d L fo T.layerSibs 0 60).toArray cs hl layer
  rw [sphincsSigRC.price_eq, length_ofFnFrom]
  bound_by [hfors, hon, wotsArgsR_le, wotsRetsR_le, hsp]
  have := hws 0
  have := hws 1
  have := hws 2
  generalize (fwSitesFrom d L fo T.sphincsWords 0 41).toArray.getD 0 0 = a0 at *
  generalize (fwSitesFrom d L fo T.sphincsWords 0 41).toArray.getD 1 0 = a1 at *
  have := cellNat_le a0
  have := cellNat_le a1
  value_ops a0, a1
  simp only [length_fwSitesFrom] at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
