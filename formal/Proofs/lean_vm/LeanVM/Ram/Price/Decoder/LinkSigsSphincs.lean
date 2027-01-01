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
pointer and writes the signature's bytes once each before the rest: a value's `20` off its word
(`value_le`), the FORS trees' `17 · 11`, and for each of the three layers its call's four words
(`layerArgsR_le`), its `sp_layer` frame's lookup (`layerFrR_le`), its counter's `4` bytes, its `40`
chains off the key's stream or the hinted starts (`slChainNumR_le`) and its siblings
(`heightsSum`: a layer's own height): **`sphincsCheck_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.B1.Sig
open LeanVM.Protocol.Verifier
open LeanVM.Ram.Lang (PrimitiveOperation)

-- a value's number, before its bytes are cut, goes up to `2^384`
set_option exponentiation.threshold 512

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## A value, a name -/

/-- **A value's cost**: its word's number and its `20` bytes written out. -/
theorem value_le (w : E) (tl : List UInt8) :
    wordNat.c0.price w + Auto.LeanVM.Ram.Decoder.digest20Onto.c0.price (wordNat w) tl ≤ 2100 := by
  have e1 := wordNat_le w
  have e2 := digest20Onto_le ((wordNat_lt w).trans (by norm_num)) tl
  omega

/-- The names the reader reads off `main_loop4`'s frame, their indices in range. -/
def SpRead : SphName → Prop
  | .h i => i < 13
  | .rnd j => j < 2
  | .hx j => j < 14
  | .signed l => l < 3
  | .ctr l => l < 3
  | .leaf l => l < 3
  | .fsec ch => ch < 17
  | .fsib ch z => ch < 17 ∧ z < 10
  | .sib l z => l < 3 ∧ z < 20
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
theorem spNameIdx_sib_le {l z : ℕ} (hl : l < 3) (hz : z < 20) :
    Auto.LeanVM.Guest.Fast.spNameIdx.c0.price (.sib l z) ≤ 3000 := by
  rw [Auto.LeanVM.Guest.Fast.spNameIdx.c0.price_eq]
  have hh := layerHeight_le hl
  have e1 := layerHeight_price hl
  have e2 := Ext.op_le_word (o := .lessThan) (a := z) (b := Sphincs.layerHeights.getD l 0)
    (by omega) (by omega)
  simp only []
  bound_ops
  link_norm
  split_ifs <;> omega

/-- A read name's entry (`Fast.spNameIdx`), off any other name. -/
theorem spNameIdx_le {x : SphName} (hx : SpRead x) (hs : ∀ l z, x ≠ .sib l z) :
    Auto.LeanVM.Guest.Fast.spNameIdx.c0.price x ≤ 400 := by
  rw [Auto.LeanVM.Guest.Fast.spNameIdx.c0.price_eq]
  cases x
  case sib l z => exact absurd rfl (hs l z)
  all_goals simp only [SpRead] at hx
  all_goals simp only []
  all_goals bound_ops
  all_goals link_norm
  all_goals split_ifs
  all_goals omega

/-- **A read name's word** (`snR`): its entry, the site's cell, the frame's word. -/
theorem snR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame) (fo : Option K)
    {x : SphName} {c : ℕ} (hc : Auto.LeanVM.Guest.Fast.spNameIdx.c0.price x ≤ c) :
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

theorem snR_le' (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame) (fo : Option K)
    {x : SphName} (hx : SpRead x) (hs : ∀ l z, x ≠ .sib l z) :
    snR.c0.price T d L fo x ≤ cW + 2100 :=
  (snR_le h hT fo (spNameIdx_le hx hs)).trans (by omega)

theorem snR_sib_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l z : ℕ} (hl : l < 3) (hz : z < 20) :
    snR.c0.price T d L fo (.sib l z) ≤ cW + 4700 :=
  (snR_le h hT fo (x := .sib l z) (spNameIdx_sib_le hl hz)).trans (by omega)

/-! ## A layer's call -/

/-- The constructs' values these prices read beyond `kit_atoms`. -/
theorem sp_atoms : Price.field = 18 ∧ Price.kMul = 144 ∧ Price.call 0 = 21 ∧ Price.call 4 = 69 ∧
    Price.call 5 = 81 ∧ Price.call 6 = 93 ∧ Price.call 7 = 105 ∧ Price.call 8 = 117 ∧ Price.call 9 = 129 ∧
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

/-! ## A layer's bytes -/

/-- The names a layer's reader reads off its call's frame, their indices in range. -/
def LRead : LName → Prop
  | .dig i => i < 40
  | .st k => k < 2 ^ 32
  | .start i => i < 40
  | _ => False

/-- The words of a layer's key's stream. -/
theorem streamWords_40 : streamWords 40 = 46 := by decide

theorem streamWords_le : Auto.LeanVM.Guest.B1.Sig.streamWords.c0.price 40 ≤ 200 := by
  rw [Auto.LeanVM.Guest.B1.Sig.streamWords.c0.price_eq]
  bound_ops
  link_norm
  omega

/-- A layer's name's entry (`Fast.slNameIdx`). -/
theorem slNameIdx_le {x : LName} (hx : LRead x) :
    Auto.LeanVM.Guest.Fast.slNameIdx.c0.price x ≤ 900 := by
  have hw := streamWords_le
  have h46 := streamWords_40
  rw [Auto.LeanVM.Guest.Fast.slNameIdx.c0.price_eq]
  cases x
  all_goals simp only [LRead] at hx
  all_goals simp only []
  all_goals bound_ops
  all_goals link_norm
  all_goals split_ifs
  all_goals omega

/-- **A layer's name's word** (`slnR`). -/
theorem slnR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame) (fol : Option K)
    {x : LName} {c : ℕ} (hc : Auto.LeanVM.Guest.Fast.slNameIdx.c0.price x ≤ c) :
    slnR.c0.price T d L fol x ≤ cW + c + 1700 := by
  rw [slnR.c0.price_eq]
  cases hj : Guest.Fast.slNameIdx x with
  | none => simp only []; link_norm; omega
  | some j =>
    have hj' := (Guest.Fast.slNameIdx_spec hj).1
    have h46 := streamWords_40
    have e1 := siteAt_le hT (k := j) (by unfold Guest.Fast.slWordsSize at hj'; omega)
    have e2 := fwR_le h fol (siteAt_lt14 hT j)
    simp only []
    link_norm
    omega

theorem slnR_le' (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame) (fol : Option K)
    {x : LName} (hx : LRead x) : slnR.c0.price T d L fol x ≤ cW + 2600 :=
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

/-- **Layer `l`'s hashes' word `1` with its key pair**: `spTcR`'s, then a product. -/
theorem spTkR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : spTkR.c0.price T d L fo l ≤ 8 * cW + 65000 := by
  have e0 := spTcR_le h hT fo hl
  have e1 := spTcR_le h hT fo (l := 2) (by norm_num)
  have e2 := fun hl2 : l < 2 ↦ snR_le' h hT fo (x := .hx l) (by simp [SpRead]; omega) (by simp)
  have e3 := snR_le' h hT fo (x := .hx 5) (by simp [SpRead]) (by simp)
  have e4 := snR_le' h hT fo (x := .hx 9) (by simp [SpRead]) (by simp)
  have e5 := snR_le' h hT fo (x := .hx 13) (by simp [SpRead]) (by simp)
  rw [spTkR.c0.price_eq]
  bound_ops
  by_cases hl2 : l < 2
  · have := e2 hl2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hl2)]
    kit_omega [sp_atoms]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl2)]
    kit_omega [sp_atoms]

/-- **Layer `l`'s call's four words.** -/
theorem layerArgsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : layerArgsR.c0.price T d L fo l ≤ 14 * cW + 117000 := by
  have e0 := spC0R_le h hT fo
  have e1 := spTkR_le h hT fo hl
  have e2 := snR_le' h hT fo (x := .signed l) (by simp [SpRead, hl]) (by simp)
  have e3 := snR_le' h hT fo (x := .ctr l) (by simp [SpRead, hl]) (by simp)
  rw [layerArgsR.c0.price_eq]
  kit_omega [sp_atoms]

theorem length_layerArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    (layerArgsR T d L fo l).length = 4 := rfl

/-- **Layer `l`'s `sp_layer` frame**: its call's four words, its return's word, the frame's lookup.
-/
theorem layerFrR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : layerFrR.c0.price T d L fo l ≤ 15 * cW + 147000 := by
  have e0 := layerArgsR_le h hT fo hl
  have e1 := snR_le' h hT fo (x := .leaf l) (by simp [SpRead, hl]) (by simp)
  have e2 := fr_le h (fn_idx% sp_layer) (layerArgsR T d L fo l) [snR T d L fo (.leaf l)] (w := 5)
    (by rw [length_layerArgsR]; rfl) (by norm_num)
  rw [layerFrR.c0.price_eq]
  link_norm
  omega

/-- A chain's value's number is below `2^384`. -/
theorem slChainNumR_lt (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (i : ℕ) :
    slChainNumR T d L fol i < 2 ^ 384 := by
  unfold slChainNumR
  split_ifs
  · exact cutNat_lt (streamCut_le i) _ _
  · exact (wordNat_lt _).trans (by norm_num)

/-- **Chain `i`'s value's number**: its digit, then two of the key's stream's words and their
number, or its start's. -/
theorem slChainNumR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {i : ℕ} (hi : i < 40) :
    slChainNumR.c0.price T d L fol i ≤ 3 * cW + 12500 := by
  have s0 := slnR_le' h hT fol (x := .dig i) (by simp [LRead, hi])
  have g0 := logGTR_le h (slnR T d L fol (.dig i)) (b := 16) (by norm_num)
  have hv := logGTR_lt d (slnR T d L fol (.dig i)) (b := 16) (by norm_num)
  have q0 := Ext.op_le_word (o := .equal) (a := logGTR d (slnR T d L fol (.dig i)) 16) (b := 15)
    (by omega) (by norm_num)
  have at_ := streamAt_le (i := i) (by omega)
  have atl := streamAt_lt (i := i) (by omega)
  have ct := streamCut_price_le (i := i) (by omega)
  have w0 := slnR_le' h hT fol (x := .st (streamAt i)) (by simp [LRead]; omega)
  have w1 := slnR_le' h hT fol (x := .st (streamAt i + 1)) (by simp [LRead]; omega)
  have n := cutNat_le (streamCut_le i) (slnR T d L fol (.st (streamAt i)))
    (slnR T d L fol (.st (streamAt i + 1)))
  have t0 := slnR_le' h hT fol (x := .start i) (by simp [LRead, hi])
  have tn := wordNat_le (slnR T d L fol (.start i))
  rw [slChainNumR.c0.price_eq]
  split_ifs <;> (bound_ops; kit_omega [sp_atoms])

/-- **Chains `i, …`' bytes**, `n` of them. -/
theorem slChainsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) : ∀ n i (tl : List UInt8), i + n ≤ 40 →
      slChainsOnto.c0.price T d L fol n i tl ≤ n * (3 * cW + 15000) + 100
  | 0, i, tl, _ => by
    rw [slChainsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, tl, hn => by
    have ih := slChainsOnto_le h hT fol n (i + 1) tl (by omega)
    have c := slChainNumR_le h hT fol (i := i) (by omega)
    have b := digest20Onto_le (slChainNumR_lt T d L fol i) (slChainsOnto T d L fol n (i + 1) tl)
    rw [slChainsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **Layer `l`'s siblings' bytes at heights `z, …`**, `n` of them. -/
theorem spSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : ∀ n z (tl : List UInt8), z + n ≤ 20 →
      spSibsOnto.c0.price T d L fo l n z tl ≤ n * (cW + 7400) + 100
  | 0, z, tl, _ => by
    rw [spSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := spSibsOnto_le h hT fo hl n (z + 1) tl (by omega)
    have e := snR_sib_le h hT fo (l := l) (z := z) hl (by omega)
    have v := value_le (snR T d L fo (.sib l z)) (spSibsOnto T d L fo l n (z + 1) tl)
    rw [spSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **FORS tree `ch`'s siblings' bytes at heights `z, …`**, `n` of them. -/
theorem forsSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {ch : ℕ} (hch : ch < 17) : ∀ n z (tl : List UInt8), z + n ≤ 10 →
      forsSibsOnto.c0.price T d L fo ch n z tl ≤ n * (cW + 4800) + 100
  | 0, z, tl, _ => by
    rw [forsSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := forsSibsOnto_le h hT fo hch n (z + 1) tl (by omega)
    have e := snR_le' h hT fo (x := .fsib ch z) (by simp [SpRead]; omega) (by simp)
    have v := value_le (snR T d L fo (.fsib ch z)) (forsSibsOnto T d L fo ch n (z + 1) tl)
    rw [forsSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **FORS trees `ch, …`' bytes**, `n` of them: each one's secret and ten siblings'. -/
theorem forsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : ∀ n ch (tl : List UInt8), ch + n ≤ 17 →
      forsOnto.c0.price T d L fo n ch tl ≤ n * (11 * cW + 53500) + 100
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
    have e2 := snR_le' h hT fo (x := .fsec ch) (by simp [SpRead]; omega) (by simp)
    have v := value_le (snR T d L fo (.fsec ch))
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

/-- **Layer `l`'s bytes**: its frame, its counter's, its chains', its siblings'. -/
theorem layerOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (fo : Option K)
    {l : ℕ} (hl : l < 3) (tl : List UInt8) :
    layerOnto.c0.price T d L fo l tl ≤
      136 * cW + 760000 + Sphincs.layerHeights.getD l 0 * (cW + 7400) := by
  have e0 := layerFrR_le h hT.sphincsFrame fo hl
  have hh := layerHeight_le hl
  have e1 := spSibsOnto_le h hT.sphincsFrame fo hl (Sphincs.layerHeights.getD l 0) 0 tl (by omega)
  have e2 := slChainsOnto_le h hT.layerFrame (layerFrR T d L fo l) Sphincs.chainCount 0
    (spSibsOnto T d L fo l (Sphincs.layerHeights.getD l 0) 0 tl) (by decide)
  have e3 := snR_le' h hT.sphincsFrame fo (x := .ctr l) (by simp [SpRead, hl]) (by simp)
  have e4 := wordNat_le (snR T d L fo (.ctr l))
  have e5 := bytesOnto_le 4 (wordNat (snR T d L fo (.ctr l)))
    (slChainsOnto T d L (layerFrR T d L fo l) Sphincs.chainCount 0
      (spSibsOnto T d L fo l (Sphincs.layerHeights.getD l 0) 0 tl)) (wordNat_lt _) (by norm_num)
  have e6 := layerHeight_price hl
  have h40 : Sphincs.chainCount = 40 := rfl
  rw [layerOnto.c0.price_eq]
  simp only [h40] at *
  link_norm
  omega

/-- **Layers `l, …`' bytes**, `n` of them. -/
theorem layersOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (fo : Option K) :
    ∀ n l (tl : List UInt8), l + n ≤ 3 →
      layersOnto.c0.price T d L fo n l tl ≤
        n * (136 * cW + 760400) + heightsSum l n * (cW + 7400) + 100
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
theorem sphincsBytesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (fo : Option K) :
    sphincsBytesR.c0.price T d L fo ≤ 627 * cW + 3440000 := by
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
    (L : MemoryImage κ) (fo : Option K) : sphincsCheckRC.price T d L fo ≤ 4660000 := by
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
