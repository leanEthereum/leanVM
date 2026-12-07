module

public import LeanVM.Ram.Price.Decoder.LinkRead
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: leanXMSS's signature off its frame

`xmssSigR` (`Guest/DecodeR/Main.lean`) reads `117` cells of `main_loop2`'s frame and the
exponents of `20` of them off the lane table: **`xmssSig_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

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

/-- `lxTabIdx p`, a digit's group `p < 16`. -/
theorem lxTabIdx_le {p : ℕ} (hp : p < 16) : LeanVM.Guest.Sites.lxTabIdx.c0.price p ≤ 7400 := by
  have := beq_le p 0 (by omega) (by omega)
  rw [LeanVM.Guest.Sites.lxTabIdx.c0.price_eq]
  link_norm
  cases p.beq 0 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-! ## Digits below a bound -/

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
  have := Closed.getD_le kw (i := 0) (by omega) 0
  have := Closed.getD_le kw (i := 1) (by omega) 0
  have := Closed.getD_le kw (i := 2) (by omega) 0
  have := Closed.getD_le kw (i := 3) (by omega) 0
  rw [LeanVM.Ram.Auto.LeanVM.Guest.Fast.lxLeafOf.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- One chain's start cell (`xmssStartCells`' closure), the digits below `256`. -/
theorem startCell_le {T : CellTabs} (hT : TabsSmall T) {ks : List ℕ} (hks : ∀ x ∈ ks, x < 256)
    {q : ℕ} (hq : q < 64) : xmssStartCells.c0.lam0.price T ks q ≤ 14730 := by
  have hp : q / 4 < 16 := by omega
  have := lxTabIdx_le hp
  have hi : LeanVM.Guest.Sites.lxTabIdx (q / 4) < 2 := by
    unfold LeanVM.Guest.Sites.lxTabIdx
    cases (q / 4).beq 0 <;> decide
  have := Closed.getD_le ks (i := q / 4) (by omega) 0
  have hk := getD_lt (by omega) hks (q / 4)
  have := siteAt_le hT.xmssStartsIds (k := 256 * (4 * LeanVM.Guest.Sites.lxTabIdx (q / 4) +
    q % 4) + ks.getD (q / 4) 0) (by omega)
  have hs := siteAt_lt T.xmssStartsIds (256 * (4 * LeanVM.Guest.Sites.lxTabIdx (q / 4) +
    q % 4) + ks.getD (q / 4) 0)
  have := siteAt_le hT.xmssStartsCls (k := 9 * (q / 4) +
    siteAt T.xmssStartsIds (256 * (4 * LeanVM.Guest.Sites.lxTabIdx (q / 4) +
    q % 4) + ks.getD (q / 4) 0)) (by omega)
  rw [xmssStartCells.c0.lam0.price_eq]
  bound_ops
  link_norm
  omega

/-- **The chains' starts' cells**, `64` of them. -/
theorem xmssStartCells_le {T : CellTabs} (hT : TabsSmall T) {ks : List ℕ}
    (hks : ∀ x ∈ ks, x < 256) : xmssStartCells.c0.price T ks ≤ 990000 := by
  have := Sharp.rangeLoop_le (n := 64) (by omega) []
  have hm : ∀ f : ℕ → ℕ, List.map.c0.price f
      (fun q ↦ xmssStartCells.c0.lam0.price T ks q + capture 2) (List.range 64) ≤
        64 * (14580 + Ext.step) + (case + body) := fun f ↦ by
    simpa using Sharp.map_le f (fun q ↦ xmssStartCells.c0.lam0.price T ks q + capture 2)
      (c := 14580) (List.range 64) fun q hq ↦ by
        have := startCell_le hT hks (List.mem_range.1 hq)
        link_norm
        omega
  rw [xmssStartCells.c0.price_eq]
  bound_by [hm]
  link_norm
  omega

/-! ## The signature -/

theorem mem_xmssStartCells_lt {T : CellTabs} (hT : TabsSmall T) {ks : List ℕ} {c : ℕ}
    (h : c ∈ xmssStartCells T ks) : c < 2 ^ 14 := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
  exact siteAt_lt14 hT.xmssStartsCls _

@[simp] theorem length_xmssStartCells (T : CellTabs) (ks : List ℕ) :
    (xmssStartCells T ks).length = 64 := by
  simp [xmssStartCells]

variable {d : Dict} {κ : ℕ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {Dl : ℕ}

/-- **leanXMSS's signature off its frame**: `117` cells read, the exponents of `20` of them off
the lane table. -/
theorem xmssSig_le (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T) (L : MemoryImage κ)
    (fo : Option K) : xmssSigRC.price T d L fo ≤ 1500000 := by
  have e64 : LeanXmss.chainCount = 64 := rfl
  have e32 : LeanXmss.logLifetime = 32 := rfl
  have hsite : ∀ (a : Array ℕ), Small a → ∀ n, n < 2 ^ 64 →
      List.map.c0.price (siteAt a) (fun k ↦ vsPiRC.lam0.price a k + capture 1) (List.range n) ≤
        n * 518 + 54 := fun a ha n hn ↦ siteMap_le ha hn
  have h64 : ∀ {α : Type} (f : Fin LeanXmss.chainCount → α) (c0 : Array E),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ xmssSigRC.lam0.price c0 i + capture 1) 0 ≤
          LeanXmss.chainCount * (157 + Ext.step) + last := fun f c0 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun i ↦ by
      have := i.isLt
      have := cellNat_le (c0.getD i.val 0)
      rw [xmssSigRC.lam0.price_eq]
      link_norm
      omega
  have h32 : ∀ {α : Type} (f : Fin LeanXmss.logLifetime → α) (c2 : Array E),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun l ↦ xmssSigRC.lam1.price c2 l + capture 1) 0 ≤
          LeanXmss.logLifetime * (157 + Ext.step) + last := fun f c2 ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun l ↦ by
      have := l.isLt
      have := cellNat_le (c2.getD l.val 0)
      rw [xmssSigRC.lam1.price_eq]
      link_norm
      omega
  have hlt : ∀ l : List E, ∀ x ∈ logGTList d 256 l, x < 256 := fun l x hx ↦ by
    rw [logGTList_eq] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact logGTR_lt d y (by omega)
  have := lxLeafOf_le (hlt (fwList d L fo (siteList T.xmssWins 4)))
  have := xmssStartCells_le hT (hlt (fwList d L fo (siteList T.xmssDigits 16)))
  have := logGTList_le (h L) (b := 256) (by omega) (fwList d L fo (siteList T.xmssWins 4))
  have := logGTList_le (h L) (b := 256) (by omega) (fwList d L fo (siteList T.xmssDigits 16))
  have := fwList_le (h L) fo _ fun c hc ↦ mem_siteList_lt hT.xmssWins (n := 4) hc
  have := fwList_le (h L) fo _ fun c hc ↦ mem_siteList_lt hT.xmssRhos (n := 1) hc
  have := fwList_le (h L) fo _ fun c hc ↦ mem_siteList_lt hT.xmssDigits (n := 16) hc
  have := fwList_le (h L) fo _ fun c hc ↦ mem_siteList_lt hT.xmssSibs (n := 32) hc
  have := fwList_le (h L) fo _ fun c hc ↦ mem_xmssStartCells_lt hT
    (ks := logGTList d 256 (fwList d L fo (siteList T.xmssDigits 16))) hc
  have := cellNat_le (((fwList d L fo (siteList T.xmssRhos 1)).toArray).getD 0 0)
  rw [xmssSigRC.price_eq, length_ofFnFrom, length_ofFnFrom]
  bound_by [Sharp.rangeLoop_le, h64, h32]
  have := hsite _ hT.xmssWins 4 (by omega)
  have := hsite _ hT.xmssRhos 1 (by omega)
  have := hsite _ hT.xmssDigits 16 (by omega)
  have := hsite _ hT.xmssSibs 32 (by omega)
  simp only [length_fwList, length_siteList, length_xmssStartCells] at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
