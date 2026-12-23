module

public import LeanVM.Ram.Price.Decoder.LinkSigsXmss
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Decoder.LinkSplit
import LeanVM.Ram.Price.Decoder.LinkSigsKids
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Extractor.LinkAsmWords

/-!
# Compiled prices: a raw leanSPHINCS check off its frames

`sphincsCheckR` (`Guest/DecodeR/Sphincs.lean`) reads the claim's five cells at `main_loop4`'s
pointer and writes the signature's bytes once each before the rest: a value's `20` off two or three
cells (`value_le`), the FORS trees' `17 · 11`, and for each of the three layers its call's eight
words (`layerArgsR_le`), its `sp_layer` frame's lookup (`layerFrR_le`), its counter's `4` bytes,
its `40` chains (the last two chains' grid cells include the grid's last, `slStR_le_three`) and
its siblings (`heightsSum`: a layer's own height): **`sphincsCheck_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.B1.Sig
open LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## A value, a name -/

/-- **A value's cost**: its window's number and its `20` bytes written out. -/
theorem value_le {c : ℕ} (hc : c < 8) (a b e : E) (tl : List UInt8) :
    windowNumR.c0.price c a b e +
        Auto.LeanVM.Ram.Decoder.digest20Onto.c0.price (windowNumR c a b e) tl ≤ 2600 := by
  have e1 := windowNumR_le hc a b e
  have e2 := digest20Onto_le (windowNumR_lt c a b e) tl
  omega

/-- The names the reader reads off `main_loop4`'s frame, their indices in range. -/
def SpRead : SphName → Prop
  | .h i => i < 13
  | .rnd j => j < 2
  | .edge j => 2 ≤ j ∧ j < 8
  | .hx j => j < 14
  | .signed l j => l < 3 ∧ j < 2
  | .bb => True
  | .leaf l j => l < 3 ∧ j < 2
  | .fsec ch j => ch < 17 ∧ j < 2
  | .fsib ch k => ch < 17 ∧ k < 20
  | .sib l k => l < 3 ∧ k < 40
  | _ => False

theorem layerHeight_le {l : ℕ} (hl : l < 3) : Sphincs.layerHeights.getD l 0 ≤ 20 := by
  obtain _ | _ | _ | l := l <;> simp [Sphincs.layerHeights]

/-- The `l`-th layer's height's price. -/
theorem layerHeight_price {l : ℕ} (hl : l < 3) :
    Auto.Sphincs.layerHeights.c0.price + List.getD.c0.price Sphincs.layerHeights l 0 ≤ 2600 := by
  have e5 : Auto.Sphincs.layerHeights.c0.price ≤ 1000 := by
    rw [Auto.Sphincs.layerHeights.c0.price_eq]
    link_norm
    omega
  have e4 := Ext.getD_le Sphincs.layerHeights (i := l) (by omega) 0
  rw [nth, loop_eq] at e4
  omega

/-- A read name's entry (`Fast.spNameIdx`), off a layer's siblings: the height's lookup. -/
theorem spNameIdx_sib_le {l k : ℕ} (hl : l < 3) (hk : k < 40) :
    Auto.LeanVM.Guest.Fast.spNameIdx.c0.price (.sib l k) ≤ 3000 := by
  rw [Auto.LeanVM.Guest.Fast.spNameIdx.c0.price_eq]
  have hh := layerHeight_le hl
  have e1 := layerHeight_price hl
  have e2 := Ext.op_le_word (o := .multiply) (a := 2) (b := Sphincs.layerHeights.getD l 0)
    (by norm_num) (by omega)
  have e3 := Ext.op_le_word (o := .lessThan) (a := k) (b := 2 * Sphincs.layerHeights.getD l 0)
    (by omega) (by omega)
  simp only []
  bound_ops
  link_norm
  split_ifs <;> omega

/-- A read name's entry (`Fast.spNameIdx`), off any other name. -/
theorem spNameIdx_le {x : SphName} (hx : SpRead x) (hs : ∀ l k, x ≠ .sib l k) :
    Auto.LeanVM.Guest.Fast.spNameIdx.c0.price x ≤ 400 := by
  rw [Auto.LeanVM.Guest.Fast.spNameIdx.c0.price_eq]
  cases x
  case sib l k => exact absurd rfl (hs l k)
  all_goals simp only [SpRead] at hx
  all_goals simp only []
  all_goals bound_ops
  all_goals link_norm
  all_goals (try split_ifs)
  all_goals omega

/-- **A read name's word** (`snR`): its entry, the site's cell, the frame's word. -/
theorem snR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {x : SphName} {c : ℕ} (hc : Auto.LeanVM.Guest.Fast.spNameIdx.c0.price x ≤ c) :
    snR.c0.price T d L fo x ≤ cW + c + 1700 := by
  rw [snR.c0.price_eq]
  cases hj : Guest.Fast.spNameIdx x with
  | none => simp only []; link_norm; omega
  | some j =>
    have hj' := (Guest.Fast.spNameIdx_spec hj).1
    have e1 := siteAt_le hT (k := j) (by unfold Guest.Fast.spWordsSize at hj'; omega)
    have e2 := fwR_le h fo (siteAt_lt14 hT j)
    simp only []
    link_norm
    omega

theorem snR_le' (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {x : SphName} (hx : SpRead x) (hs : ∀ l k, x ≠ .sib l k) :
    snR.c0.price T d L fo x ≤ cW + 2100 :=
  (snR_le h hT fo (spNameIdx_le hx hs)).trans (by omega)

theorem snR_sib_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l k : ℕ} (hl : l < 3) (hk : k < 40) :
    snR.c0.price T d L fo (.sib l k) ≤ cW + 4700 :=
  (snR_le h hT fo (x := .sib l k) (spNameIdx_sib_le hl hk)).trans (by omega)

/-! ## A layer's call -/

/-- The constructs' values these prices read beyond `kit_atoms`. -/
theorem sp_atoms : Price.field = 18 ∧ Price.kMul = 144 ∧ Price.call 0 = 21 ∧ Price.call 4 = 69 ∧
    Price.call 5 = 81 ∧ Price.call 6 = 93 ∧ Price.call 7 = 105 ∧ Price.call 8 = 117 ∧
        Price.call 9 = 129 ∧
    Price.ctor 3 = 49 := by
  and_intros <;> rfl

theorem spC0LoR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : spC0LoR.c0.price T d L fo ≤ 2 * cW + 13100 := by
  have e0 := snR_le' h hT fo (x := .h 0) (by simp [SpRead]) (by simp)
  have e1 := snR_le' h hT fo (x := .h 1) (by simp [SpRead]) (by simp)
  rw [spC0LoR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem spC0HiR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : spC0HiR.c0.price T d L fo ≤ 2 * cW + 32800 := by
  have e0 := snR_le' h hT fo (x := .h 2) (by simp [SpRead]) (by simp)
  have e1 := snR_le' h hT fo (x := .h 3) (by simp [SpRead]) (by simp)
  rw [spC0HiR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem spC0R_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : spC0R.c0.price T d L fo ≤ 4 * cW + 46400 := by
  have e0 := spC0LoR_le h hT fo
  have e1 := spC0HiR_le h hT fo
  rw [spC0R.c0.price_eq]
  kit_omega [sp_atoms]

theorem spSumR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : spSumR.c0.price T d L fo l ≤ 3 * cW + 7700 := by
  have e0 := snR_le' h hT fo (x := .hx (l + 2)) (by simp [SpRead]; omega) (by simp)
  have e1 := snR_le' h hT fo (x := .hx (l + 6)) (by simp [SpRead]; omega) (by simp)
  have e2 := snR_le' h hT fo (x := .hx (l + 10)) (by simp [SpRead]; omega) (by simp)
  rw [spSumR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem spTc0HiR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : spTc0HiR.c0.price T d L fo ≤ 4 * cW + 38400 := by
  have e0 := spSumR_le h hT fo (l := 0) (by norm_num)
  have e1 := snR_le' h hT fo (x := .hx 1) (by simp [SpRead]) (by simp)
  rw [spTc0HiR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem spTcUpR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {c : ℕ} (hc : c < 2 ^ 64) {l : ℕ} (hl : l < 3) :
    spTcUpR.c0.price T d L fo c l ≤ 4 * cW + 20100 := by
  have e0 := spSumR_le h hT fo hl
  have e1 := snR_le' h hT fo (x := .h 4) (by simp [SpRead]) (by simp)
  rw [spTcUpR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem spKpR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : spKpR.c0.price T d L fo l ≤ 3 * cW + 7800 := by
  have e0 := snR_le' h hT fo (x := .hx 0) (by simp [SpRead]) (by simp)
  have e1 := snR_le' h hT fo (x := .hx 1) (by simp [SpRead]) (by simp)
  have e2 := snR_le' h hT fo (x := .hx 5) (by simp [SpRead]) (by simp)
  have e3 := snR_le' h hT fo (x := .hx 9) (by simp [SpRead]) (by simp)
  have e4 := snR_le' h hT fo (x := .hx 13) (by simp [SpRead]) (by simp)
  rw [spKpR.c0.price_eq]
  bound_ops
  split_ifs <;> kit_omega [sp_atoms]

/-! ## A layer's bytes -/

/-- The names a layer's reader reads off its call's frame, their indices in range. -/
def LRead : LName → Prop
  | .dig i => i < 40
  | .ctr j => j < 4
  | .lo => True
  | .lw => True
  | .vals j => j < 4
  | .st k => k < 2 ^ 32
  | .start k => k < 80
  | _ => False

/-- A layer's grid's name's entry (`Fast.slNameIdx`). -/
theorem slNameIdx_le {x : LName} (hx : LRead x) :
    Auto.LeanVM.Guest.Fast.slNameIdx.c0.price x ≤ 400 := by
  rw [Auto.LeanVM.Guest.Fast.slNameIdx.c0.price_eq]
  cases x
  all_goals simp only [LRead] at hx
  all_goals simp only []
  all_goals bound_ops
  all_goals link_norm
  all_goals (try split_ifs)
  all_goals omega

/-- **A layer's grid's name's word** (`slnR`). -/
theorem slnR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {x : LName} {c : ℕ} (hc : Auto.LeanVM.Guest.Fast.slNameIdx.c0.price x ≤ c) :
    slnR.c0.price T d L fol x ≤ cW + c + 1700 := by
  rw [slnR.c0.price_eq]
  cases hj : Guest.Fast.slNameIdx x with
  | none => simp only []; link_norm; omega
  | some j =>
    have hj' := (Guest.Fast.slNameIdx_spec hj).1
    have e1 := siteAt_le hT (k := j) (by unfold Guest.Fast.slWordsSize at hj'; omega)
    have e2 := fwR_le h fol (siteAt_lt14 hT j)
    simp only []
    link_norm
    omega

theorem slnR_le' (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {x : LName} (hx : LRead x) : slnR.c0.price T d L fol x ≤ cW + 2100 :=
  (slnR_le h hT fol (slNameIdx_le hx)).trans (by omega)

theorem spTcR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : spTcR.c0.price T d L fo l ≤ 5 * cW + 41100 := by
  have e0 := spTc0HiR_le h hT fo
  have e1 := snR_le' h hT fo (x := .h 4) (by simp [SpRead]) (by simp)
  have e2 := spTcUpR_le h hT fo (c := 2 ^ 32) (by norm_num) (l := 1) (by norm_num)
  have e3 := spTcUpR_le h hT fo (c := 2 ^ 33) (by norm_num) (l := 2) (by norm_num)
  have e4 := Ext.op_le_word (o := .equal) (a := l) (b := 0) (by omega) (by norm_num)
  have e5 := Ext.op_le_word (o := .equal) (a := l) (b := 1) (by omega) (by norm_num)
  rw [spTcR.c0.price_eq]
  bound_ops
  split_ifs <;> kit_omega [sp_atoms]

/-- **Layer `l`'s call's eight words.** -/
theorem layerArgsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : layerArgsR.c0.price T d L fo l ≤ 17 * cW + 108700 := by
  have e0 := spC0R_le h hT fo
  have e1 := spTcR_le h hT fo hl
  have e2 := spKpR_le h hT fo hl
  have e3 := snR_le' h hT fo (x := .signed l 0) (by simp [SpRead, hl]) (by simp)
  have e4 := snR_le' h hT fo (x := .signed l 1) (by simp [SpRead, hl]) (by simp)
  have e5 := snR_le' h hT fo (x := .bb) (by simp [SpRead]) (by simp)
  have e6 := snR_le' h hT fo (x := .edge (2 * l + 2)) (by simp [SpRead]; omega) (by simp)
  have e7 := snR_le' h hT fo (x := .edge (2 * l + 3)) (by simp [SpRead]; omega) (by simp)
  rw [layerArgsR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem length_layerArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    (layerArgsR T d L fo l).length = 8 := rfl

/-- **Layer `l`'s `sp_layer` frame**: its call's eight words, its two returns' words, the frame's
lookup. -/
theorem layerFrR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : layerFrR.c0.price T d L fo l ≤ 19 * cW + 160500 := by
  have e0 := layerArgsR_le h hT fo hl
  have e1 := snR_le' h hT fo (x := .leaf l 0) (by simp [SpRead, hl]) (by simp)
  have e2 := snR_le' h hT fo (x := .leaf l 1) (by simp [SpRead, hl]) (by simp)
  have e3 := fr_le h (fn_idx% sp_layer) (layerArgsR T d L fo l)
    [snR T d L fo (.leaf l 0), snR T d L fo (.leaf l 1)] (w := 10)
    (by rw [length_layerArgsR]; rfl) (by norm_num)
  rw [layerFrR.c0.price_eq]
  link_norm
  omega

/-- **A layer's grid cell `k`'s word** (`slStR`) at a cell but the last: a name's word. -/
theorem slStR_le_ne (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {k : ℕ} (hk : k < 2 ^ 32) (h48 : k ≠ 48) :
    slStR.c0.price T d L fol k ≤ cW + 2400 := by
  have e2 := slnR_le' h hT fol (x := .st k) (by exact hk)
  have e3 := Ext.op_le_word (o := .equal) (a := k) (b := 48) (by omega) (by norm_num)
  have e4 := Ext.op_le_word (o := .equal) (a := k) (b := 0) (by omega) (by norm_num)
  rw [slStR.c0.price_eq]
  bound_ops
  rw [ite_eq_right_of_eq_false _ _ (eq_false h48)]
  split_ifs <;> kit_omega [sp_atoms]

/-- **The last grid cell's word** (`slStR` at `48`): two names' words and a product. -/
theorem slStR_le_48 (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) : slStR.c0.price T d L fol 48 ≤ 2 * cW + 18600 := by
  have e0 := slnR_le' h hT fol (x := .lo) (by simp [LRead])
  have e1 := slnR_le' h hT fol (x := .lw) (by simp [LRead])
  rw [slStR.c0.price_eq]
  bound_ops
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by norm_num : (48 : ℕ) ≠ 0)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  kit_omega [sp_atoms]

/-- **Three consecutive grid cells' words**: at most one is the last. -/
theorem slStR_le_three (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {k : ℕ} (hk : k + 2 < 2 ^ 32) :
    slStR.c0.price T d L fol k + slStR.c0.price T d L fol (k + 1) +
      slStR.c0.price T d L fol (k + 2) ≤ 4 * cW + 23400 := by
  have n0 := fun h48 ↦ slStR_le_ne h hT fol (k := k) (by omega) h48
  have n1 := fun h48 ↦ slStR_le_ne h hT fol (k := k + 1) (by omega) h48
  have n2 := fun h48 ↦ slStR_le_ne h hT fol (k := k + 2) (by omega) h48
  have e := slStR_le_48 h hT fol
  by_cases a : k = 48
  · subst a
    have := n1 (by omega)
    have := n2 (by omega)
    omega
  by_cases b : k + 1 = 48
  · have := n0 a
    have := n2 (by omega)
    rw [b]
    omega
  by_cases c : k + 2 = 48
  · have := n0 a
    have := n1 b
    rw [c]
    omega
  have := n0 a
  have := n1 b
  have := n2 c
  omega

/-- A chain's value's number is below `2^192`. -/
theorem slChainNumR_lt (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (i : ℕ) :
    slChainNumR T d L fol i < 2 ^ 192 := by
  unfold slChainNumR
  split_ifs <;> exact windowNumR_lt _ _ _ _

/-- **Chain `i`'s value's number**: its digit, then two key words, or three grid cells', or its
two hinted start words', a window. -/
theorem slChainNumR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {i : ℕ} (hi : i < 40) :
    slChainNumR.c0.price T d L fol i ≤ 5 * cW + 28000 := by
  have s0 := slnR_le' h hT fol (x := .dig i) (by simp [LRead, hi])
  have g0 := logGTR_le h (slnR T d L fol (.dig i)) (b := 16) (by norm_num)
  have hv := logGTR_lt d (slnR T d L fol (.dig i)) (b := 16) (by norm_num)
  have q0 := Ext.op_le_word (o := .equal) (a := logGTR d (slnR T d L fol (.dig i)) 16) (b := 15)
    (by omega) (by norm_num)
  rw [slChainNumR.c0.price_eq]
  split_ifs with h15 hi2
  · have v0 := slnR_le' h hT fol (x := .vals (2 * i)) (by simp [LRead]; omega)
    have v1 := slnR_le' h hT fol (x := .vals (2 * i + 1)) (by simp [LRead]; omega)
    have w0 := windowNumR_le (c := 0) (by norm_num) (slnR T d L fol (.vals (2 * i)))
      (slnR T d L fol (.vals (2 * i + 1))) 0
    bound_ops
    kit_omega [sp_atoms]
  · have g := slStR_le_three h hT fol (k := (42 + 20 * i) / 16 - 4) (by omega)
    have w2 := windowNumR_le (c := (42 + 20 * i) % 16 / 2) (by omega)
      (slStR T d L fol ((42 + 20 * i) / 16 - 4)) (slStR T d L fol ((42 + 20 * i) / 16 - 4 + 1))
      (slStR T d L fol ((42 + 20 * i) / 16 - 4 + 2))
    bound_ops
    kit_omega [sp_atoms]
  · have t0 := slnR_le' h hT fol (x := .start (2 * i)) (by simp [LRead]; omega)
    have t1 := slnR_le' h hT fol (x := .start (2 * i + 1)) (by simp [LRead]; omega)
    have w1 := windowNumR_le (c := 0) (by norm_num) (slnR T d L fol (.start (2 * i)))
      (slnR T d L fol (.start (2 * i + 1))) 0
    bound_ops
    kit_omega [sp_atoms]

/-- **Chain `i`'s value's number**, at a chain whose grid cells are not the last: three plain
cells. -/
theorem slChainNumR_le_lo (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {i : ℕ} (hi : i < 38) :
    slChainNumR.c0.price T d L fol i ≤ 4 * cW + 11900 := by
  have s0 := slnR_le' h hT fol (x := .dig i) (by simp [LRead]; omega)
  have g0 := logGTR_le h (slnR T d L fol (.dig i)) (b := 16) (by norm_num)
  have hv := logGTR_lt d (slnR T d L fol (.dig i)) (b := 16) (by norm_num)
  have q0 := Ext.op_le_word (o := .equal) (a := logGTR d (slnR T d L fol (.dig i)) 16) (b := 15)
    (by omega) (by norm_num)
  rw [slChainNumR.c0.price_eq]
  split_ifs with h15 hi2
  · have v0 := slnR_le' h hT fol (x := .vals (2 * i)) (by simp [LRead]; omega)
    have v1 := slnR_le' h hT fol (x := .vals (2 * i + 1)) (by simp [LRead]; omega)
    have w0 := windowNumR_le (c := 0) (by norm_num) (slnR T d L fol (.vals (2 * i)))
      (slnR T d L fol (.vals (2 * i + 1))) 0
    bound_ops
    kit_omega [sp_atoms]
  · have g0 := slStR_le_ne h hT fol (k := (42 + 20 * i) / 16 - 4) (by omega) (by omega)
    have g1 := slStR_le_ne h hT fol (k := (42 + 20 * i) / 16 - 4 + 1) (by omega) (by omega)
    have g2 := slStR_le_ne h hT fol (k := (42 + 20 * i) / 16 - 4 + 2) (by omega) (by omega)
    have w2 := windowNumR_le (c := (42 + 20 * i) % 16 / 2) (by omega)
      (slStR T d L fol ((42 + 20 * i) / 16 - 4)) (slStR T d L fol ((42 + 20 * i) / 16 - 4 + 1))
      (slStR T d L fol ((42 + 20 * i) / 16 - 4 + 2))
    bound_ops
    kit_omega [sp_atoms]
  · have t0 := slnR_le' h hT fol (x := .start (2 * i)) (by simp [LRead]; omega)
    have t1 := slnR_le' h hT fol (x := .start (2 * i + 1)) (by simp [LRead]; omega)
    have w1 := windowNumR_le (c := 0) (by norm_num) (slnR T d L fol (.start (2 * i)))
      (slnR T d L fol (.start (2 * i + 1))) 0
    bound_ops
    kit_omega [sp_atoms]

/-- **Chains `i, …`' bytes**, `n` of them, each at the most a chain's. -/
theorem slChainsOnto_tail (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) : ∀ n i (tl : List UInt8), i + n ≤ 40 →
      slChainsOnto.c0.price T d L fol n i tl ≤ n * (5 * cW + 30200) + 100
  | 0, i, tl, _ => by
    rw [slChainsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, tl, hn => by
    have ih := slChainsOnto_tail h hT fol n (i + 1) tl (by omega)
    have c := slChainNumR_le h hT fol (i := i) (by omega)
    have b := digest20Onto_le (slChainNumR_lt T d L fol i) (slChainsOnto T d L fol n (i + 1) tl)
    rw [slChainsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **A layer's `40` chains' bytes**: the first `38` cost a plain chain's, the last two the most. -/
theorem slChainsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) : ∀ k i (tl : List UInt8), i + (k + 2) = 40 →
      slChainsOnto.c0.price T d L fol (k + 2) i tl ≤ k * (4 * cW + 14100) + 2 *
          (5 * cW + 30200) + 100
  | 0, i, tl, hn => by
    have := slChainsOnto_tail h hT fol 2 i tl (by omega)
    simpa only [Nat.zero_mul, Nat.zero_add] using this
  | k + 1, i, tl, hn => by
    have ih := slChainsOnto_le h hT fol k (i + 1) tl (by omega)
    have c := slChainNumR_le_lo h hT fol (i := i) (by omega)
    have b :=
        digest20Onto_le (slChainNumR_lt T d L fol i) (slChainsOnto T d L fol (k + 2) (i + 1) tl)
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, slChainsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **The counter's bytes `j, …`**, `n` of them: a word's logarithm each. -/
theorem slCtrOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) : ∀ n j (tl : List UInt8), j + n ≤ 4 →
      slCtrOnto.c0.price T d L fol n j tl ≤ n * (cW + 3200) + 100
  | 0, j, tl, _ => by
    rw [slCtrOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, j, tl, hn => by
    have ih := slCtrOnto_le h hT fol n (j + 1) tl (by omega)
    have s0 := slnR_le' h hT fol (x := .ctr j) (by simp [LRead]; omega)
    have g0 := logGTR_le h (slnR T d L fol (.ctr j)) (b := 256) (by norm_num)
    have hv := logGTR_lt d (slnR T d L fol (.ctr j)) (b := 256) (by norm_num)
    rw [slCtrOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **Layer `l`'s siblings' bytes at heights `z, …`**, `n` of them. -/
theorem spSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : ∀ n z (tl : List UInt8), z + n ≤ 20 →
      spSibsOnto.c0.price T d L fo l n z tl ≤ n * (2 * cW + 12800) + 100
  | 0, z, tl, _ => by
    rw [spSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := spSibsOnto_le h hT fo hl n (z + 1) tl (by omega)
    have e0 := snR_sib_le h hT fo (l := l) (k := 2 * z) hl (by omega)
    have e1 := snR_sib_le h hT fo (l := l) (k := 2 * z + 1) hl (by omega)
    have v := value_le (c := 0) (by norm_num) (snR T d L fo (.sib l (2 * z)))
      (snR T d L fo (.sib l (2 * z + 1))) 0 (spSibsOnto T d L fo l n (z + 1) tl)
    rw [spSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    generalize 2 * z = z2 at *
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **FORS tree `ch`'s siblings' bytes at heights `z, …`**, `n` of them. -/
theorem forsSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {ch : ℕ} (hch : ch < 17) : ∀ n z (tl : List UInt8), z + n ≤ 10 →
      forsSibsOnto.c0.price T d L fo ch n z tl ≤ n * (2 * cW + 7600) + 100
  | 0, z, tl, _ => by
    rw [forsSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := forsSibsOnto_le h hT fo hch n (z + 1) tl (by omega)
    have e0 := snR_le' h hT fo (x := .fsib ch (2 * z)) (by simp [SpRead]; omega) (by simp)
    have e1 := snR_le' h hT fo (x := .fsib ch (2 * z + 1)) (by simp [SpRead]; omega) (by simp)
    have v := value_le (c := 0) (by norm_num) (snR T d L fo (.fsib ch (2 * z)))
      (snR T d L fo (.fsib ch (2 * z + 1))) 0 (forsSibsOnto T d L fo ch n (z + 1) tl)
    rw [forsSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    generalize 2 * z = z2 at *
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **FORS trees `ch, …`' bytes**, `n` of them: each one's secret and ten siblings'. -/
theorem forsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : ∀ n ch (tl : List UInt8), ch + n ≤ 17 →
      forsOnto.c0.price T d L fo n ch tl ≤ n * (22 * cW + 83800) + 100
  | 0, ch, tl, _ => by
    rw [forsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, ch, tl, hn => by
    have ih := forsOnto_le h hT fo n (ch + 1) tl (by omega)
    have e1 := forsSibsOnto_le h hT fo (ch := ch) (by omega) Sphincs.forsTreeHeight 0
      (forsOnto T d L fo n (ch + 1) tl) (by decide)
    have e2 := snR_le' h hT fo (x := .fsec ch 0) (by simp [SpRead]; omega) (by simp)
    have e3 := snR_le' h hT fo (x := .fsec ch 1) (by simp [SpRead]; omega) (by simp)
    have v :=
        value_le (c := 0) (by norm_num) (snR T d L fo (.fsec ch 0)) (snR T d L fo (.fsec ch 1)) 0
      (forsSibsOnto T d L fo ch Sphincs.forsTreeHeight 0 (forsOnto T d L fo n (ch + 1) tl))
    have h10 : Sphincs.forsTreeHeight = 10 := rfl
    rw [forsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    simp only [h10] at *
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- The heights of layers `l, …`, `n` of them. -/
def heightsSum (l n : ℕ) : ℕ := ((List.range' l n).map fun l ↦ Sphincs.layerHeights.getD l 0).sum

theorem heightsSum_succ (l n : ℕ) :
    heightsSum l (n + 1) = Sphincs.layerHeights.getD l 0 + heightsSum (l + 1) n := by
  simp [heightsSum, List.range'_succ]

theorem heightsSum_all : heightsSum 0 3 = 30 := by decide

/-- **A layer's `40` chains' bytes**, the chain count. -/
theorem slChainsOnto_le40 (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) (tl : List UInt8) :
    slChainsOnto.c0.price T d L fol Sphincs.chainCount 0 tl ≤
      38 * (4 * cW + 14100) + 2 * (5 * cW + 30200) + 100 :=
  slChainsOnto_le h hT fol 38 0 tl (by decide)

/-- **Layer `l`'s bytes**: its frame, its counter's, its chains', its siblings'. -/
theorem layerOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fo : Option K) {l : ℕ} (hl : l < 3) (tl : List UInt8) :
    layerOnto.c0.price T d L fo l tl ≤
      185 * cW + 773000 + Sphincs.layerHeights.getD l 0 * (2 * cW + 12800) := by
  have e0 := layerFrR_le h hT.sphincsFrame fo hl
  have hh := layerHeight_le hl
  have e1 := spSibsOnto_le h hT.sphincsFrame fo hl (Sphincs.layerHeights.getD l 0) 0 tl (by omega)
  have e2 := slChainsOnto_le40 h hT.layerFrame (layerFrR T d L fo l)
    (spSibsOnto T d L fo l (Sphincs.layerHeights.getD l 0) 0 tl)
  have e3 := slCtrOnto_le h hT.layerFrame (layerFrR T d L fo l) 4 0
    (slChainsOnto T d L (layerFrR T d L fo l) Sphincs.chainCount 0
      (spSibsOnto T d L fo l (Sphincs.layerHeights.getD l 0) 0 tl)) (by norm_num)
  have e4 := layerHeight_price hl
  rw [layerOnto.c0.price_eq]
  link_norm
  omega

/-- **Layers `l, …`' bytes**, `n` of them. -/
theorem layersOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fo : Option K) :
    ∀ n l (tl : List UInt8), l + n ≤ 3 →
      layersOnto.c0.price T d L fo n l tl ≤
        n * (185 * cW + 773400) + heightsSum l n * (2 * cW + 12800) + 100
  | 0, l, tl, _ => by
    rw [layersOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    simp [heightsSum]
    omega
  | n + 1, l, tl, hn => by
    have ih := layersOnto_le h hT fo n (l + 1) tl (by omega)
    have e1 := layerOnto_le h hT fo (l := l) (by omega) (layersOnto T d L fo n (l + 1) tl)
    rw [layersOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul, heightsSum_succ, Nat.add_mul]
    omega

/-- **The signature's bytes**: `R`'s, the FORS trees', the layers'. -/
theorem sphincsBytesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T)
    (fo : Option K) :
    sphincsBytesR.c0.price T d L fo ≤ 991 * cW + 4140300 := by
  have hF := hT.sphincsFrame
  have r0 := snR_le' h hF fo (x := .rnd 0) (by simp [SpRead]) (by simp)
  have r1 := snR_le' h hF fo (x := .rnd 1) (by simp [SpRead]) (by simp)
  have e1 := layersOnto_le h hT fo 3 0 [] (by norm_num)
  have e2 := forsOnto_le h hF fo Sphincs.forsTreeCount 0 (layersOnto T d L fo 3 0 []) (by decide)
  have e3 := cellNat_le (snR T d L fo (.rnd 0))
  have e4 := bytesOnto_le 16 (cellNat (snR T d L fo (.rnd 0)))
    (bytesOnto 4 (kToNat ((snR T d L fo (.rnd 1)).limb 0))
      (forsOnto T d L fo Sphincs.forsTreeCount 0 (layersOnto T d L fo 3 0 [])))
    ((cellNat_lt _).trans (by norm_num)) (by norm_num)
  have e5 := bytesOnto_kToNat_le 4 ((snR T d L fo (.rnd 1)).limb 0) (by norm_num)
    (forsOnto T d L fo Sphincs.forsTreeCount 0 (layersOnto T d L fo 3 0 []))
  have h17 : Sphincs.forsTreeCount = 17 := rfl
  rw [sphincsBytesR.c0.price_eq]
  simp only [h17, heightsSum_all] at *
  link_norm
  omega

/-- **A raw leanSPHINCS check off its frame**: the claim's five cells, their claim, the signature's
bytes, their array. -/
theorem sphincsCheck_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : sphincsCheckRC.price T d L fo ≤ 5747000 := by
  have e0 := siteAt_le hT.sphincsFrame (k := Guest.Fast.spSignerIdx) (by decide)
  have e1 := fwR_le (h L) fo (siteAt_lt14 hT.sphincsFrame Guest.Fast.spSignerIdx)
  have e2 := claimFromR_le (h L) ((swR T d L fo Guest.Fast.spSignerIdx).limb 0)
  have e3 := sphincsBytesR_le (h L) hT fo
  have e4 := sphincsOfClaimR_le (claimFromR d L ((swR T d L fo Guest.Fast.spSignerIdx).limb 0))
  have hl := length_sphincsBytesR T d L fo
  have hn : Sphincs.signatureByteCount = 6772 := by decide
  rw [sphincsCheckRC.price_eq, hl, hn, arrOfList_eq]
  unfold claimParse at e4
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
