module

public import Guest.Cost.Price.Decoder.LinkSigsXmss
import Guest.Cost.Price.Decoder.LinkKit
import Guest.Cost.Price.Decoder.LinkBytes
import Zkvm.Cost.Price.Extractor.LinkKit
import Zkvm.Cost.Price.Extractor.LinkAsmWords

/-!
# Compiled prices: a raw leanSPHINCS check off its frames

`sphincsCheckR` (`Guest/DecodeR/Sphincs.lean`) reads `main_loop3`'s claim cells and writes the
signature's bytes once each before the rest: a value's `18` off two words (`valueOnto_le`), the
FORS trees' `16 · 11`, and for each of the three layers its `sp_layer` frame's lookup (`layerFrR_le`),
its counter's `4` bytes, its `36` chains and its siblings: **`sphincsCheck_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram Cost.Ram.Price

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder
open Cost.Ram.Auto Cost.Ram.Auto.LeanVM.Guest.DecodeR
open _root_.LeanVM.Parameters _root_.Common.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR _root_.LeanVM.Protocol.Verifier
  Cost.Ram.Auto.LeanVM.Protocol.Verifier Common.Parameters
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open LeanVM.Guest.Functions.Sig

@[expose] public section

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-! ## A value, a name -/

/-- **A value's `18` bytes before a tail**: its window's number, its bytes written out. -/
theorem valueOnto_le {c : ℕ} (hc : c < 8) (a b : E) (tl : List UInt8) :
    valueOnto.c0.price c a b tl ≤ 2300 := by
  have e1 := windowDigR_le hc a b
  have e2 := digest18Onto_le (n := (windowDigR c a b).toNat)
    ((windowDigR c a b).isLt.trans (by norm_num)) tl
  rw [valueOnto.c0.price_eq]
  link_norm
  omega

/-- The names the reader reads off `main_loop3`'s frame, their indices in range. -/
def SpRead : SphName → Prop
  | .c i => i < 8
  | .hx j => j < 5
  | .g j => j < 3
  | .signed l j => l < 3 ∧ j < 2
  | .bb => True
  | .leaf l j => l < 3 ∧ j < 2
  | _ => False

/-- A read name's entry (`Fast.spNameIdx`). -/
theorem spNameIdx_le {x : SphName} (hx : SpRead x) :
    Auto.LeanVM.Guest.Fast.spNameIdx.c0.price x ≤ 300 := by
  rw [Auto.LeanVM.Guest.Fast.spNameIdx.c0.price_eq]
  cases x <;> simp only [SpRead] at hx <;> simp only [] <;> bound_ops <;> link_norm <;>
    (try split_ifs) <;> omega

/-- **A read name's word** (`snR`): its entry, the site's cell, the frame's word. -/
theorem snR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame) (fo : Option K)
    {x : SphName} (hx : SpRead x) : snR.c0.price T d L fo x ≤ cW + 2000 := by
  have e0 := spNameIdx_le hx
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

/-- Names' words (`snsR`). -/
theorem snsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame) (fo : Option K) :
    ∀ xs : List SphName, (∀ x ∈ xs, SpRead x) → snsR.c0.price T d L fo xs ≤ xs.length * (cW + 2500) + 100
  | [], _ => by
    rw [snsR.c0.price_eq]
    link_norm
    omega
  | x :: xs, hx => by
    have ih := snsR_le h hT fo xs fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)
    have e := snR_le h hT fo (hx x List.mem_cons_self)
    rw [snsR.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    link_norm
    rw [Nat.succ_mul]
    omega

/-! ## A layer's call -/

/-- The constructs' values these prices read beyond `kit_atoms`. -/
theorem sp_atoms : Price.field = 18 ∧ Price.kMul = 144 ∧ Price.call 0 = 21 ∧ Price.call 4 = 69 ∧
    Price.call 5 = 81 ∧ Price.call 6 = 93 ∧ Price.call 7 = 105 ∧ Price.call 8 = 117 ∧ Price.call 9 = 129 := by
  and_intros <;> rfl

theorem spTopR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame) (fo : Option K) :
    spTopR.c0.price T d L fo ≤ 3 * cW + 7500 := by
  have e0 := snR_le h hT fo (x := .g 0) (by simp [SpRead])
  have e1 := snR_le h hT fo (x := .g 1) (by simp [SpRead])
  have e2 := snR_le h hT fo (x := .g 2) (by simp [SpRead])
  rw [spTopR.c0.price_eq]
  link_norm
  omega

theorem spTree0LoR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : spTree0LoR.c0.price T d L fo ≤ 2 * cW + 25000 := by
  have e0 := snR_le h hT fo (x := .hx 4) (by simp [SpRead])
  have e1 := snR_le h hT fo (x := .hx 3) (by simp [SpRead])
  rw [spTree0LoR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem spTree0HiR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : spTree0HiR.c0.price T d L fo ≤ 3 * cW + 55000 := by
  have e0 := snR_le h hT fo (x := .hx 1) (by simp [SpRead])
  have e1 := snR_le h hT fo (x := .hx 2) (by simp [SpRead])
  have e2 := snR_le h hT fo (x := .hx 3) (by simp [SpRead])
  rw [spTree0HiR.c0.price_eq]
  bound_ops
  kit_omega [sp_atoms]

theorem spKeyR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame) (fo : Option K)
    {l : ℕ} (hl : l < 2 ^ 32) : spKeyR.c0.price T d L fo l ≤ 6 * cW + 100000 := by
  have e0 := spTopR_le h hT fo
  have e1 := spTree0LoR_le h hT fo
  have e2 := spTree0HiR_le h hT fo
  have e3 := snR_le h hT fo (x := .hx 0) (by simp [SpRead])
  have e4 := snR_le h hT fo (x := .hx 1) (by simp [SpRead])
  have e5 : spTree0R.c0.price T d L fo ≤ 5 * cW + 85000 := by
    rw [spTree0R.c0.price_eq]
    link_norm
    omega
  rw [spKeyR.c0.price_eq]
  bound_ops
  split_ifs <;> (link_norm; omega)

theorem spEpR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame) (fo : Option K)
    {l : ℕ} (hl : l < 3) : spEpR.c0.price T d L fo l ≤ cW + 3000 := by
  have e0 := snR_le h hT fo (x := .c 1) (by simp [SpRead])
  rw [spEpR.c0.price_eq]
  bound_ops
  split_ifs <;> (link_norm; omega)

/-- **Layer `l`'s call's six words**: its key, its `ep`, four names'. -/
theorem layerArgsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : layerArgsR.c0.price T d L fo l ≤ 11 * cW + 115000 := by
  have e0 := snR_le h hT fo (x := .c 0) (by simp [SpRead])
  have e1 := snR_le h hT fo (x := .signed l 0) (by simp [SpRead, hl])
  have e2 := snR_le h hT fo (x := .signed l 1) (by simp [SpRead, hl])
  have e3 := snR_le h hT fo (x := .bb) (by simp [SpRead])
  have e4 := spEpR_le h hT fo hl
  have e5 := spKeyR_le h hT fo (l := l) (by omega)
  rw [layerArgsR.c0.price_eq]
  link_norm
  omega

theorem length_layerArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    (layerArgsR T d L fo l).length = 6 := rfl

/-- **Layer `l`'s `sp_layer` frame**: its call's eight words, the frame's lookup. -/
theorem layerFrR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : layerFrR.c0.price T d L fo l ≤ 13 * cW + 160000 := by
  have e0 := layerArgsR_le h hT fo hl
  have e1 : snsR.c0.price T d L fo (spLayerRetNames l) ≤ 2 * (cW + 2500) + 100 :=
    (snsR_le h hT fo (spLayerRetNames l) fun x hx ↦ by
      simp only [spLayerRetNames, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [SpRead, hl]).trans le_rfl
  have e2 : Auto.LeanVM.Guest.Functions.Sig.spLayerRetNames.c0.price l ≤ 200 := by
    rw [Auto.LeanVM.Guest.Functions.Sig.spLayerRetNames.c0.price_eq]
    link_norm
    omega
  have e3 := fr_le h 22 (layerArgsR T d L fo l) (snsR T d L fo (spLayerRetNames l)) (w := 8)
    (by rw [length_layerArgsR, snsR_eq, List.length_map]; rfl) (by norm_num)
  rw [layerFrR.c0.price_eq]
  link_norm
  omega

/-! ## A layer's bytes -/

/-- A layer's grid's name's entry (`Fast.slNameIdx`). -/
theorem slNameIdx_le {x : LName} (hx : ∀ k, x = .st k → k < 2 ^ 32) :
    Auto.LeanVM.Guest.Fast.slNameIdx.c0.price x ≤ 300 := by
  rw [Auto.LeanVM.Guest.Fast.slNameIdx.c0.price_eq]
  cases x with
  | st k =>
    have := hx k rfl
    simp only []
    bound_ops
    link_norm
    split_ifs <;> omega
  | _ => link_norm; omega

/-- **A layer's grid's name's word** (`slnR`). -/
theorem slnR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame) (fol : Option K)
    {x : LName} (hx : ∀ k, x = .st k → k < 2 ^ 32) : slnR.c0.price T d L fol x ≤ cW + 2000 := by
  have e0 := slNameIdx_le hx
  rw [slnR.c0.price_eq]
  cases hj : Guest.Fast.slNameIdx x with
  | none => simp only []; link_norm; omega
  | some j =>
    have hj' := (Guest.Fast.slNameIdx_spec hj).1
    have e1 := siteAt_le hT (k := j) (by unfold Guest.Fast.slWordsSize Guest.Fast.slCvIdx at hj'; omega)
    have e2 := fwR_le h fol (siteAt_lt14 hT j)
    simp only []
    link_norm
    omega

/-- **A layer's grid cell `k`'s word** (`slStR`): a name's word, at `0` a product with a constant. -/
theorem slStR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame) (fol : Option K)
    {k : ℕ} (hk : k < 2 ^ 32) : slStR.c0.price T d L fol k ≤ cW + 4000 := by
  have e0 := slnR_le h hT fol (x := .lane) fun _ h ↦ by cases h
  have e1 := slnR_le h hT fol (x := .st k) fun _ h ↦ by cases h; exact hk
  rw [slStR.c0.price_eq]
  bound_ops
  split_ifs <;> (link_norm; omega)

/-- **Chain `i`'s bytes**: its digit, then the grid's two cells or the arm's two words, a value's
bytes. -/
theorem slChainOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) {i : ℕ} (hi : i < 36) (tl : List UInt8) :
    slChainOnto.c0.price T d L fol i tl ≤ 3 * cW + 14000 := by
  have s0 := siteAt_le hT (k := i) (by omega)
  have f0 := fwR_le h fol (siteAt_lt14 hT i)
  have g0 := logGTR_le h (lwR T d L fol i) (b := 16) (by norm_num)
  have hv := logGTR_lt d (lwR T d L fol i) (b := 16) (by norm_num)
  rw [slChainOnto.c0.price_eq]
  generalize logGTR d (lwR T d L fol i) 16 = v at *
  have g1 := slStR_le h hT fol (k := (8 + 18 * i) / 16) (by omega)
  have g2 := slStR_le h hT fol (k := (8 + 18 * i) / 16 + 1) (by omega)
  have hc : Guest.Fast.slCvIdx i v 0 < 2 ^ 64 ∧ Guest.Fast.slCvIdx i v 1 < 2 ^ 64 := by
    unfold Guest.Fast.slCvIdx; omega
  have c0 : Auto.LeanVM.Guest.Fast.slCvIdx.c0.price i v 0 ≤ 150 := by
    rw [Auto.LeanVM.Guest.Fast.slCvIdx.c0.price_eq]; bound_ops; dl_omega
  have c1 : Auto.LeanVM.Guest.Fast.slCvIdx.c0.price i v 1 ≤ 150 := by
    rw [Auto.LeanVM.Guest.Fast.slCvIdx.c0.price_eq]; bound_ops; dl_omega
  have s1 := siteAt_le hT hc.1
  have s2 := siteAt_le hT hc.2
  have f1 := fwR_le h fol (siteAt_lt14 hT (Guest.Fast.slCvIdx i v 0))
  have f2 := fwR_le h fol (siteAt_lt14 hT (Guest.Fast.slCvIdx i v 1))
  have d0 := valueOnto_le (c := (4 + i) % 8) (Nat.mod_lt _ (by omega))
    (slStR T d L fol ((8 + 18 * i) / 16)) (slStR T d L fol ((8 + 18 * i) / 16 + 1)) tl
  have d1 := valueOnto_le (c := 0) (by omega) (lwR T d L fol (Guest.Fast.slCvIdx i v 0))
    (lwR T d L fol (Guest.Fast.slCvIdx i v 1)) tl
  bound_ops
  split_ifs <;> (link_norm; omega)

/-- **Chains `i, …`' bytes**, `n` of them. -/
theorem slChainsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) : ∀ n i (tl : List UInt8), i + n ≤ 36 →
      slChainsOnto.c0.price T d L fol n i tl ≤ n * (3 * cW + 14500) + 100
  | 0, i, tl, _ => by
    rw [slChainsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, tl, hn => by
    have ih := slChainsOnto_le h hT fol n (i + 1) tl (by omega)
    have e1 := slChainOnto_le h hT fol (i := i) (by omega) (slChainsOnto T d L fol n (i + 1) tl)
    rw [slChainsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **The counter's bytes `j, …`**, `n` of them: a word's logarithm each. -/
theorem slCtrOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.layerFrame)
    (fol : Option K) : ∀ n j (tl : List UInt8), j + n ≤ 4 →
      slCtrOnto.c0.price T d L fol n j tl ≤ n * (cW + 2500) + 100
  | 0, j, tl, _ => by
    rw [slCtrOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, j, tl, hn => by
    have ih := slCtrOnto_le h hT fol n (j + 1) tl (by omega)
    have s0 := siteAt_le hT (k := 36 + j) (by omega)
    have f0 := fwR_le h fol (siteAt_lt14 hT (36 + j))
    have g0 := logGTR_le h (lwR T d L fol (36 + j)) (b := 256) (by norm_num)
    have hv := logGTR_lt d (lwR T d L fol (36 + j)) (b := 256) (by norm_num)
    rw [slCtrOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- Two words of `main_loop3`'s, a value's bytes. -/
theorem pairOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {j0 j1 : ℕ} (hj0 : j0 < 2 ^ 64) (hj1 : j1 < 2 ^ 64) (tl : List UInt8) :
    siteAt.c0.price T.sphincsFrame j0 + fwRC.price d L fo (siteAt T.sphincsFrame j0) +
      siteAt.c0.price T.sphincsFrame j1 + fwRC.price d L fo (siteAt T.sphincsFrame j1) +
      valueOnto.c0.price 0 (swR T d L fo j0) (swR T d L fo j1) tl ≤ 2 * cW + 4700 := by
  have s0 := siteAt_le hT hj0
  have s1 := siteAt_le hT hj1
  have f0 := fwR_le h fo (siteAt_lt14 hT j0)
  have f1 := fwR_le h fo (siteAt_lt14 hT j1)
  have v := valueOnto_le (c := 0) (by omega) (swR T d L fo j0) (swR T d L fo j1) tl
  omega

/-- **Layer `l`'s siblings' bytes at heights `z, …`**, `n` of them. -/
theorem spSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {l : ℕ} (hl : l < 3) : ∀ n z (tl : List UInt8), z + n ≤ 18 →
      spSibsOnto.c0.price T d L fo l n z tl ≤ n * (2 * cW + 6000) + 100
  | 0, z, tl, _ => by
    rw [spSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := spSibsOnto_le h hT fo hl n (z + 1) tl (by omega)
    have e := pairOnto_le h hT fo (j0 := Guest.Fast.spSibIdx l (2 * z))
      (j1 := Guest.Fast.spSibIdx l (2 * z + 1)) (by unfold Guest.Fast.spSibIdx; omega)
      (by unfold Guest.Fast.spSibIdx; omega) (spSibsOnto T d L fo l n (z + 1) tl)
    have c0 : Auto.LeanVM.Guest.Fast.spSibIdx.c0.price l (2 * z) ≤ 150 := by
      rw [Auto.LeanVM.Guest.Fast.spSibIdx.c0.price_eq]; bound_ops; dl_omega
    have c1 : Auto.LeanVM.Guest.Fast.spSibIdx.c0.price l (2 * z + 1) ≤ 150 := by
      rw [Auto.LeanVM.Guest.Fast.spSibIdx.c0.price_eq]; bound_ops; dl_omega
    rw [spSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    generalize 2 * z = z2 at *
    link_norm
    rw [Nat.succ_mul]
    omega

theorem layerHeight_le {l : ℕ} (hl : l < 3) : Sphincs.layerHeights.getD l 0 ≤ 18 := by
  obtain _ | _ | _ | l := l <;> simp [Sphincs.layerHeights]

/-- **Layer `l`'s bytes**: its frame, its counter's, its chains', its siblings'. -/
theorem layerOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (fo : Option K)
    {l : ℕ} (hl : l < 3) (tl : List UInt8) :
    layerOnto.c0.price T d L fo l tl ≤ 161 * cW + 810000 := by
  have e0 := layerFrR_le h hT.sphincsFrame fo hl
  have hh := layerHeight_le hl
  have e1 := spSibsOnto_le h hT.sphincsFrame fo hl (Sphincs.layerHeights.getD l 0) 0 tl (by omega)
  have e2 := slChainsOnto_le h hT.layerFrame (layerFrR T d L fo l) Sphincs.chainCount 0
    (spSibsOnto T d L fo l (Sphincs.layerHeights.getD l 0) 0 tl) (by decide)
  have e3 := slCtrOnto_le h hT.layerFrame (layerFrR T d L fo l) 4 0
    (slChainsOnto T d L (layerFrR T d L fo l) Sphincs.chainCount 0
      (spSibsOnto T d L fo l (Sphincs.layerHeights.getD l 0) 0 tl)) (by norm_num)
  have e4 := Ext.getD_le Sphincs.layerHeights (i := l) (by omega) 0
  simp only [nth] at e4
  have e6 := Nat.mul_le_mul_right (2 * cW + 6000) hh
  have e5 : Auto.Sphincs.layerHeights.c0.price ≤ 1000 := by
    rw [Auto.Sphincs.layerHeights.c0.price_eq]
    link_norm
    omega
  have hc : Sphincs.chainCount = 36 := rfl
  rw [layerOnto.c0.price_eq]
  simp only [hc] at *
  generalize Sphincs.layerHeights.getD l 0 = hgt at *
  link_norm
  omega

/-- **Layers `l, …`' bytes**, `n` of them. -/
theorem layersOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (fo : Option K) :
    ∀ n l (tl : List UInt8), l + n ≤ 3 →
      layersOnto.c0.price T d L fo n l tl ≤ n * (161 * cW + 810500) + 100
  | 0, l, tl, _ => by
    rw [layersOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, l, tl, hn => by
    have ih := layersOnto_le h hT fo n (l + 1) tl (by omega)
    have e1 := layerOnto_le h hT fo (l := l) (by omega) (layersOnto T d L fo n (l + 1) tl)
    rw [layersOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-! ## The FORS trees' bytes -/

/-- **FORS tree `ch`'s siblings' bytes at heights `z, …`**, `n` of them. -/
theorem forsSibsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) {ch : ℕ} (hch : ch < 16) : ∀ n z (tl : List UInt8), z + n ≤ 10 →
      forsSibsOnto.c0.price T d L fo ch n z tl ≤ n * (2 * cW + 6000) + 100
  | 0, z, tl, _ => by
    rw [forsSibsOnto.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, tl, hn => by
    have ih := forsSibsOnto_le h hT fo hch n (z + 1) tl (by omega)
    have e := pairOnto_le h hT fo (j0 := Guest.Fast.spFsibIdx ch (2 * z))
      (j1 := Guest.Fast.spFsibIdx ch (2 * z + 1)) (by unfold Guest.Fast.spFsibIdx; omega)
      (by unfold Guest.Fast.spFsibIdx; omega) (forsSibsOnto T d L fo ch n (z + 1) tl)
    have c0 : Auto.LeanVM.Guest.Fast.spFsibIdx.c0.price ch (2 * z) ≤ 150 := by
      rw [Auto.LeanVM.Guest.Fast.spFsibIdx.c0.price_eq]; bound_ops; dl_omega
    have c1 : Auto.LeanVM.Guest.Fast.spFsibIdx.c0.price ch (2 * z + 1) ≤ 150 := by
      rw [Auto.LeanVM.Guest.Fast.spFsibIdx.c0.price_eq]; bound_ops; dl_omega
    rw [forsSibsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    generalize 2 * z = z2 at *
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **FORS trees `ch, …`' bytes**, `n` of them: each one's secret and ten siblings. -/
theorem forsOnto_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : Small T.sphincsFrame)
    (fo : Option K) : ∀ n ch (tl : List UInt8), ch + n ≤ 16 →
      forsOnto.c0.price T d L fo n ch tl ≤ n * (22 * cW + 67000) + 100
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
    have e2 := pairOnto_le h hT fo (j0 := Guest.Fast.spFsecIdx ch 0) (j1 := Guest.Fast.spFsecIdx ch 1)
      (by unfold Guest.Fast.spFsecIdx; omega) (by unfold Guest.Fast.spFsecIdx; omega)
      (forsSibsOnto T d L fo ch Sphincs.forsTreeHeight 0 (forsOnto T d L fo n (ch + 1) tl))
    have c0 : Auto.LeanVM.Guest.Fast.spFsecIdx.c0.price ch 0 ≤ 150 := by
      rw [Auto.LeanVM.Guest.Fast.spFsecIdx.c0.price_eq]; bound_ops; dl_omega
    have c1 : Auto.LeanVM.Guest.Fast.spFsecIdx.c0.price ch 1 ≤ 150 := by
      rw [Auto.LeanVM.Guest.Fast.spFsecIdx.c0.price_eq]; bound_ops; dl_omega
    have h10 : Sphincs.forsTreeHeight = 10 := rfl
    rw [forsOnto.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    simp only [h10] at *
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-! ## The check -/

/-- **The signature's bytes**: `R`'s, the FORS trees', the layers'. -/
theorem sphincsBytesR_le (h : ReadOK d L dl₀ pdl₀ cW cL) {T : CellTabs} (hT : TabsSmall T) (fo : Option K) :
    sphincsBytesR.c0.price T d L fo ≤ 838 * cW + 3520000 := by
  have hF := hT.sphincsFrame
  have s0 := siteAt_le hF (k := 8) (by norm_num)
  have s1 := siteAt_le hF (k := 9) (by norm_num)
  have s2 := siteAt_le hF (k := 10) (by norm_num)
  have f0 := fwR_le h fo (siteAt_lt14 hF 8)
  have f1 := fwR_le h fo (siteAt_lt14 hF 9)
  have f2 := fwR_le h fo (siteAt_lt14 hF 10)
  have g1 := logGTR_le h (swR T d L fo 9) (b := 256) (by norm_num)
  have g2 := logGTR_le h (swR T d L fo 10) (b := 256) (by norm_num)
  have hg1 := logGTR_lt d (swR T d L fo 9) (b := 256) (by norm_num)
  have hg2 := logGTR_lt d (swR T d L fo 10) (b := 256) (by norm_num)
  have e1 := layersOnto_le h hT fo 3 0 [] (by norm_num)
  have e2 := forsOnto_le h hF fo Sphincs.forsTreeCount 0 (layersOnto T d L fo 3 0 []) (by decide)
  have e3 := cellNat_le (swR T d L fo 8)
  have e4 := bytesOnto_le 16 (cellNat (swR T d L fo 8))
    ((logGTR d (swR T d L fo 9) 256).toUInt8 :: (logGTR d (swR T d L fo 10) 256).toUInt8 ::
      forsOnto T d L fo Sphincs.forsTreeCount 0 (layersOnto T d L fo 3 0 []))
    ((cellNat_lt _).trans (by norm_num)) (by norm_num)
  have h16 : Sphincs.forsTreeCount = 16 := rfl
  rw [sphincsBytesR.c0.price_eq]
  simp only [h16] at *
  bound_ops
  link_norm
  omega

/-- **A raw leanSPHINCS check off its frame**: the claim's eight cells, the third plus a word, the
signature's bytes, their array. -/
theorem sphincsCheck_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (fo : Option K) : sphincsCheckRC.price T d L fo ≤ 4600000 := by
  have e0 := siteWordsR_le (h L) hT.sphincsFrame fo 8 0 (by norm_num)
  have e5 := siteAt_le hT.sphincsFrame (k := 440) (by norm_num)
  have e6 := fwR_le (h L) fo (siteAt_lt14 hT.sphincsFrame 440)
  have e7 := addThird_le (siteWordsR d L fo T.sphincsFrame 8 0) (swR T d L fo 440)
  have e1 := sphincsBytesR_le (h L) hT fo
  have hl := length_sphincsBytesR T d L fo
  have hn : Sphincs.signatureByteCount = 5646 := by decide
  rw [sphincsCheckRC.price_eq, hl, hn, arrOfList_eq]
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
