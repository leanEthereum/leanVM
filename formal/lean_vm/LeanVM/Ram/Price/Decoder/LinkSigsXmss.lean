module

public import LeanVM.Ram.Price.Decoder.LinkSigsCells

/-!
# Compiled prices: leanXMSS's signature off its frame

`xmssSigR` (`Guest/DecodeR/Xmss.lean`) reads `184` cells of `main_loop2`'s frame and the
logarithms of `34` of them: **`xmssSig_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Cost (PrimitiveOperation)

@[expose] public section

/-! ## Comparisons -/

theorem beq_le : ∀ a b : ℕ, a < 2 ^ 64 → b < 2 ^ 64 → Nat.beq.c0.price a b ≤ a * 240 + 240
  | 0, b, _, hb => by
    rw [Nat.beq.c0.price_eq]
    cases b <;> (simp only [Nat.rec_zero]; bound_ops; link_norm; omega)
  | a + 1, 0, ha, _ => by
    rw [Nat.beq.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | a + 1, b + 1, ha, hb => by
    have ih := beq_le a b (by omega) (by omega)
    rw [Nat.beq.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

theorem ble_le : ∀ a b : ℕ, a < 2 ^ 64 → b < 2 ^ 64 → Nat.ble.c0.price a b ≤ b * 240 + 240
  | 0, b, _, hb => by
    rw [Nat.ble.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | a + 1, 0, ha, _ => by
    rw [Nat.ble.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | a + 1, b + 1, ha, hb => by
    have ih := ble_le a b (by omega) (by omega)
    rw [Nat.ble.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- `lxTabIdx p`, a digit's group `p < 15`. -/
theorem lxTabIdx_le {p : ℕ} (hp : p < 15) : LeanVM.Guest.Sites.lxTabIdx.c0.price p ≤ 7400 := by
  have := beq_le p 0 (by omega) (by omega)
  have := ble_le p.succ 14 (by omega) (by omega)
  rw [LeanVM.Guest.Sites.lxTabIdx.c0.price_eq]
  simp only [List.length_cons, List.length_nil]
  bound_ops
  link_norm
  cases p.beq 0 <;> cases p.blt 14 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-! ## Logarithms by search -/

/-- `idxBelow w tab i m`: a round per entry, at most `m`. -/
theorem idxBelow_le {w : ℕ} (hw : w < 2 ^ 64) : ∀ (tab : List ℕ) (i m : ℕ),
    (∀ x ∈ tab, x < 2 ^ 64) → i + m < 2 ^ 64 →
      LeanVM.Guest.Fast.idxBelow.c0.price w tab i m ≤ m * 305 + 170
  | [], i, m, _, _ => by
    rw [LeanVM.Guest.Fast.idxBelow.c0.price_eq]
    link_norm
    omega
  | x :: tab, i, 0, ht, _ => by
    rw [LeanVM.Guest.Fast.idxBelow.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | x :: tab, i, m + 1, ht, him => by
    have ih := idxBelow_le hw tab (i + 1) m (fun y hy ↦ ht y (List.mem_cons_of_mem _ hy))
      (by omega)
    have := ht x List.mem_cons_self
    rw [LeanVM.Guest.Fast.idxBelow.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    split <;> omega

/-- **A logarithm by search among the lanes**, below `m`. -/
theorem logGTWith_le {lanes : List ℕ} (hl : ∀ x ∈ lanes, x < 2 ^ 64) (x : E) {m : ℕ}
    (hm : m < 2 ^ 63) : LeanVM.Guest.Fast.logGTWith.c0.price lanes x m ≤ m * 305 + 351 := by
  have := idxBelow_le (x.limb 0).lane.toNat_lt lanes 0 m hl (by omega)
  rw [LeanVM.Guest.Fast.logGTWith.c0.price_eq]
  link_norm
  split <;> omega

theorem getD_lt {l : List ℕ} {b : ℕ} (hb : 0 < b) (h : ∀ x ∈ l, x < b) (i : ℕ) :
    l.getD i 0 < b := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simpa using hb
  | some x => simpa using h x (List.mem_of_getElem? hi)

/-! ## The leaf, the chains' starts -/

/-- `lxLeafOf kw`, four digits below `256`. -/
theorem lxLeafOf_le {kw : List ℕ} (hkw : ∀ x ∈ kw, x < 256) :
    LeanVM.Ram.Auto.LeanVM.Guest.Fast.lxLeafOf.c0.price kw ≤ 2737 := by
  have g0 := getD_lt (by omega) hkw 0
  have g1 := getD_lt (by omega) hkw 1
  have g2 := getD_lt (by omega) hkw 2
  have g3 := getD_lt (by omega) hkw 3
  have := getD_le kw (i := 0) (by omega) 0
  have := getD_le kw (i := 1) (by omega) 0
  have := getD_le kw (i := 2) (by omega) 0
  have := getD_le kw (i := 3) (by omega) 0
  rw [LeanVM.Ram.Auto.LeanVM.Guest.Fast.lxLeafOf.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- One chain's start cell (`xmssStartCells`' closure), the digits below `256`. -/
theorem startCell_le {T : CellTabs} (hT : SmallTabs T) {ks : List ℕ} (hks : ∀ x ∈ ks, x < 256)
    {q : ℕ} (hq : q < 116) : xmssStartCells.c0.lam0.price T ks q ≤ 14730 := by
  have hp : q % 58 / 4 < 15 := by omega
  have := lxTabIdx_le hp
  have hi : LeanVM.Guest.Sites.lxTabIdx (q % 58 / 4) < 3 := by
    unfold LeanVM.Guest.Sites.lxTabIdx
    cases (q % 58 / 4).beq 0 <;> cases (q % 58 / 4).blt 14 <;> decide
  have := getD_le ks (i := q / 58 * 15 + q % 58 / 4) (by omega) 0
  have hk := getD_lt (by omega) hks (q / 58 * 15 + q % 58 / 4)
  have := siteAt_le hT.xmssStartsIds (k := 256 * (4 * LeanVM.Guest.Sites.lxTabIdx (q % 58 / 4) +
    q % 58 % 4) + ks.getD (q / 58 * 15 + q % 58 / 4) 0) (by omega)
  have hs := siteAt_lt T.xmssStartsIds (256 * (4 * LeanVM.Guest.Sites.lxTabIdx (q % 58 / 4) +
    q % 58 % 4) + ks.getD (q / 58 * 15 + q % 58 / 4) 0)
  have := siteAt_le hT.xmssStartsCls (k := 8 * (15 * (q / 58) + q % 58 / 4) +
    siteAt T.xmssStartsIds (256 * (4 * LeanVM.Guest.Sites.lxTabIdx (q % 58 / 4) +
    q % 58 % 4) + ks.getD (q / 58 * 15 + q % 58 / 4) 0)) (by omega)
  rw [xmssStartCells.c0.lam0.price_eq]
  bound_ops
  link_norm
  omega

/-- **The chains' starts' cells**, `116` of them. -/
theorem xmssStartCells_le {T : CellTabs} (hT : SmallTabs T) {ks : List ℕ}
    (hks : ∀ x ∈ ks, x < 256) : xmssStartCells.c0.price T ks ≤ 1793417 := by
  have := rangeLoop_le' (n := 116) (by omega) []
  have hm : ∀ f : ℕ → ℕ, List.map.c0.price f
      (fun q ↦ xmssStartCells.c0.lam0.price T ks q + capture 2) (List.range 116) ≤
        116 * (14580 + Ext.step) + (case + body) := fun f ↦ by
    simpa using map_le_mem f (fun q ↦ xmssStartCells.c0.lam0.price T ks q + capture 2)
      (c := 14580) (List.range 116) fun q hq ↦ by
        have := startCell_le hT hks (List.mem_range.1 hq)
        link_norm
        omega
  rw [xmssStartCells.c0.price_eq]
  bound_by [hm]
  link_norm
  omega

/-! ## A layer -/

/-- A layer's signature (`xmssSigR`'s second closure): its randomizer, `58` chains' starts, `16`
siblings. -/
theorem xmssLayer_le (c0 c1 c2 : Array E) (lay : LeanXmss.Layer) :
    xmssSigRC.lam1.price c0 c1 c2 lay ≤ 46688 := by
  have hl := lay.isLt
  have h2 : LeanXmss.layerCount = 2 := rfl
  have e58 : LeanXmss.chainCount = 58 := rfl
  have e16 : LeanXmss.layerHeight = 16 := rfl
  have := cellNat_le (c1.getD lay.val 0)
  have h58 : ∀ {α : Type} (f : Fin LeanXmss.chainCount → α),
      LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ xmssSigRC.lam1.lam0.price c0 lay i + capture 2) 0 ≤
          LeanXmss.chainCount * (157 + Ext.step) + last := fun f ↦
    ofFnFrom_le_const (by decide) f _ fun i ↦ by
      have := i.isLt
      have := cellNat_le (c0.getD (58 * lay.val + i.val) 0)
      rw [xmssSigRC.lam1.lam0.price_eq]
      bound_ops
      link_norm
      omega
  have h16 : ∀ {α : Type} (f : Fin LeanXmss.layerHeight → α),
      LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.ofFnFrom.c0.price f
        (fun l ↦ xmssSigRC.lam1.lam1.price c2 lay l + capture 2) 0 ≤
          LeanXmss.layerHeight * (157 + Ext.step) + last := fun f ↦
    ofFnFrom_le_const (by decide) f _ fun l ↦ by
      have := l.isLt
      have := cellNat_le (c2.getD (16 * lay.val + l.val) 0)
      rw [xmssSigRC.lam1.lam1.price_eq]
      bound_ops
      link_norm
      omega
  rw [xmssSigRC.lam1.price_eq, length_ofFnFrom', length_ofFnFrom']
  bound_by [h58, h16]
  link_norm
  omega

/-! ## The signature -/

theorem mem_xmssStartCells_lt {T : CellTabs} {ks : List ℕ} {c : ℕ}
    (h : c ∈ xmssStartCells T ks) : c < 2 ^ 16 := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
  exact siteAt_lt _ _

@[simp] theorem length_xmssStartCells (T : CellTabs) (ks : List ℕ) :
    (xmssStartCells T ks).length = 116 := by
  simp [xmssStartCells]

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- **leanXMSS's signature off its frame**: `184` cells read, `34` logarithms by search among
the lanes. -/
theorem xmssSig_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : SmallTabs T) {lanes : List ℕ}
    (hl : ∀ x ∈ lanes, x < 2 ^ 64) (L : MemoryImage κ) (fo : Option K) :
    xmssSigRC.price T lanes d L fo ≤ 6915102 := by
  have e2 : LeanXmss.layerCount = 2 := rfl
  have hlog : ∀ l : List E, List.map.c0.price (fun x ↦ LeanVM.Guest.Fast.logGTWith lanes x 256)
      (fun x ↦ xmssSigRC.lam0.price lanes x + capture 1) l ≤
        l.length * (78346 + Ext.step) + (case + body) := fun l ↦
    map_le' _ _ (fun x ↦ by
      have := logGTWith_le hl x (m := 256) (by omega)
      rw [xmssSigRC.lam0.price_eq]
      link_norm
      omega) l
  have hsite : ∀ (a : Array ℕ), Small a → ∀ n, n < 2 ^ 64 →
      List.map.c0.price (siteAt a) (fun k ↦ vsPiRC.lam0.price a k + capture 1) (List.range n) ≤
        n * 518 + 54 := fun a ha n hn ↦ siteMap_le ha hn
  have hlay : ∀ {α : Type} (f : Fin LeanXmss.layerCount → α) (c0 c1 c2 : Array E),
      LeanVM.Ram.Auto.LeanVM.Cost.Rewrite.ofFnFrom.c0.price f
        (fun lay ↦ xmssSigRC.lam1.price c0 c1 c2 lay + capture 3) 0 ≤
          LeanXmss.layerCount * (46555 + Ext.step) + last := fun f c0 c1 c2 ↦
    ofFnFrom_le_const (by decide) f _ fun lay ↦ by
      have := xmssLayer_le c0 c1 c2 lay
      link_norm
      omega
  have hkw : ∀ x ∈ (fwList d L fo (siteList T.xmssWins 4)).map
      (LeanVM.Guest.Fast.logGTWith lanes · 256), x < 256 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact logGTWith_lt _ y (by omega)
  have hks : ∀ x ∈ (fwList d L fo (siteList T.xmssDigits 30)).map
      (LeanVM.Guest.Fast.logGTWith lanes · 256), x < 256 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact logGTWith_lt _ y (by omega)
  have := lxLeafOf_le hkw
  have := xmssStartCells_le hT hks
  have := fwList_le h L fo _ fun c hc ↦ mem_siteList_lt (a := T.xmssWins) (n := 4) hc
  have := fwList_le h L fo _ fun c hc ↦ mem_siteList_lt (a := T.xmssRhos) (n := 2) hc
  have := fwList_le h L fo _ fun c hc ↦ mem_siteList_lt (a := T.xmssDigits) (n := 30) hc
  have := fwList_le h L fo _ fun c hc ↦ mem_siteList_lt (a := T.xmssSibs) (n := 32) hc
  have := fwList_le h L fo _ fun c hc ↦ mem_xmssStartCells_lt (T := T)
    (ks := (fwList d L fo (siteList T.xmssDigits 30)).map
      (LeanVM.Guest.Fast.logGTWith lanes · 256)) hc
  rw [xmssSigRC.price_eq, length_ofFnFrom']
  bound_by [rangeLoop_le', hlog, hlay]
  have := hsite _ hT.xmssWins 4 (by omega)
  have := hsite _ hT.xmssRhos 2 (by omega)
  have := hsite _ hT.xmssDigits 30 (by omega)
  have := hsite _ hT.xmssSibs 32 (by omega)
  simp only [length_fwList, length_siteList, length_xmssStartCells] at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
