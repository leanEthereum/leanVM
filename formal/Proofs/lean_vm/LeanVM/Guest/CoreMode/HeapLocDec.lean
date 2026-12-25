/-
  LeanVM.Guest.CoreMode.HeapLocDec

  The lean heap check's packed data decoded: the monomial a cell names, a product row's equation, a signature cell
  interned at the slots.
-/

module

public import LeanVM.Guest.CoreMode.HeapLoc
public import LeanVM.Guest.CoreMode.HeapFact
import LeanVM.Parameters.Generator
import LeanVM.Parameters.Field
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The lean heap check's cells, decoded

A cell of `HLoc` (`HeapLoc.lean`) is `id * 2^32 + off`, its bases the entries of `BE` that the lane `id` of `B` names.
Here the decoding (`dec`) and what each packed test says of it:

* `dec_plus` (`plus`: the same bases, the offset plus `k`), `dec_const` (a cell below `2^32` is a constant, given
  `B0`: id `0` interns no base), `dec_inRun` (`inRun`: a cell of the run at constant bounds);
* `valW_isM`: a product row, its merge walk passing (`prodsOk`), is an equation of words (`mergeGo_sound`);
* `dec_isBase` (`isBase`), `dec_cellIs` (`cellIs`: a signature cell at the slots `slotV`), `valW_cellIs` and
  `valW_idxIs` (its word, at the parameters' and ghosts' words);
* the entry rows: `preOk_spec`, `preROk_spec`, the entry pointer runs' offset ranges (`qrng_preRow`);
* a needed pointer run's offsets (`qNeed_spec`, `offsK`), a run against a residual's (`runC_valW`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Exec (natSeq natSeq_eq)

@[expose] public noncomputable section

/-! ## Arithmetic as written -/

theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl

theorem kif_t {b x y : Bool} (h : kif b x y = true) : (b = true ∧ x = true) ∨ (b = false ∧ y = true) := by
  cases b <;> simp_all

theorem beq_t {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
theorem beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (beq_t e) h

theorem blt_t {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_t {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

/-! ## Cells -/

/-- A bases entry `value * 2048 + exp` as a base. -/
def entB (x : ℕ) : ℕ × ℕ := (x / 2048, x % 2048)

/-- The bases a `B` lane `start * 256 + count` names: the `count` entries of `BE` from `start`. -/
def basesL (T : Tabs) (b : ℕ) : List (ℕ × ℕ) := (List.range (b % 256)).map fun j ↦ entB (lane T.BE (b / 256 + j))

/-- **The monomial a cell names**: the bases its id interns, its offset. -/
def dec (T : Tabs) (c : ℕ) : CCell := ⟨basesL T (lane T.B (c / 4294967296)), c % 4294967296⟩

/-- Id `0` interns no base: a cell below `2^32` is a constant. -/
def B0 (T : Tabs) : Prop := lane T.B 0 % 256 = 0

variable {T : Tabs}

theorem dec_const (h0 : B0 T) {c : ℕ} (hc : c < 4294967296) : dec T c = ⟨[], c⟩ := by
  have h1 : c / 4294967296 = 0 := Nat.div_eq_of_lt hc
  have h0' : lane T.B 0 % 256 = 0 := h0
  simp only [dec, basesL, h1, h0', List.range_zero, List.map_nil, Nat.mod_eq_of_lt hc]

theorem plus_spec {a k c : ℕ} (h : plus a k c = true) : a + k = c ∧ k ≤ c % 4294967296 := by
  simp only [plus, Bool.and_eq_true] at h
  exact ⟨beq_t h.1, ble_t h.2⟩

/-- **A cell plus an offset, without carry**: the same bases, the offset added. -/
theorem dec_plus {a k c : ℕ} (h : plus a k c = true) : dec T c = (dec T a).shift k := by
  obtain ⟨h1, h2⟩ := plus_spec h
  have e1 : c / 4294967296 = a / 4294967296 := by omega
  have e2 : c % 4294967296 = a % 4294967296 + k := by omega
  simp only [dec, CCell.shift, e1, e2]

/-- **A cell of a run at constant bounds** (`inRun`). -/
theorem dec_inRun {c rb S lo hi : ℕ} (h : inRun c rb S lo hi = true) :
    0 < S ∧ ∃ j, lo ≤ j ∧ j < hi ∧ dec T c = (dec T rb).shift (S * j) := by
  simp only [inRun, natSeq_eq, Bool.and_eq_true, nmod, ndiv, nsub] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h1 := beq_t h1; have h2 := ble_t h2; have h3 := blt_t h3; have h4 := beq_t h4
  have h5 := ble_t h5; have h6 := blt_t h6
  refine ⟨h3, (c % 4294967296 - rb % 4294967296) / S, h5, h6, ?_⟩
  have e : S * ((c % 4294967296 - rb % 4294967296) / S) = c % 4294967296 - rb % 4294967296 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)
  simp only [dec, CCell.shift, h1, e]
  congr 1
  omega

/-- **A cell interning one base** (`isBase`). -/
theorem dec_isBase {c v off : ℕ} (h : isBase T c v off = true) : dec T c = ⟨[(v, 1)], off⟩ := by
  simp only [isBase, natSeq_eq, Bool.and_eq_true, nmod, ndiv, nadd, nmul] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := beq_t h1; have h2 := beq_t h2; have h3 := beq_t h3
  simp only [dec, basesL, h1, h3, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, h2, entB]
  congr 3 <;> omega

/-! ## Product rows -/

/-- The entries of the bases `b` from `i`. -/
def tl (T : Tabs) (b i : ℕ) : List (ℕ × ℕ) := (List.range (b % 256 - i)).map fun j ↦ entB (lane T.BE (b / 256 + (i +
    j)))

theorem tl_zero (b : ℕ) : tl T b 0 = basesL T b := by simp [tl, basesL]

theorem tl_end {b i : ℕ} (h : b % 256 ≤ i) : tl T b i = [] := by simp [tl, Nat.sub_eq_zero_of_le h]

theorem tl_succ {b i : ℕ} (h : i < b % 256) : tl T b i = entB (entry T b i) :: tl T b (i + 1) := by
  have e : b % 256 - i = (b % 256 - (i + 1)) + 1 := by omega
  have he : entry T b i = lane T.BE (b / 256 + i) := by
    simp only [entry, nmod, ndiv, nadd, show Nat.blt i (b % 256) = true from Nat.ble_eq ▸ h]
  rw [tl, e, List.range_succ_eq_map, List.map_cons, List.map_map, tl, he, Nat.add_zero]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_apply]
  congr 3
  omega

theorem mergeGo_zero (a b c S ic ia ib : ℕ) :
    mergeGo T a b c S 0 ic ia ib = (Nat.beq ia (a % 256) && Nat.beq ib (b % 256)) := rfl

theorem mergeGo_step (a b c S n ic ia ib : ℕ) : mergeGo T a b c S (n + 1) ic ia ib =
    kif (Nat.beq (entry T a ia / 2048) (entry T c ic / 2048))
      (kif (Nat.beq (entry T b ib / 2048) (entry T c ic / 2048))
        (Nat.beq (entry T c ic % 2048) (entry T a ia % 2048 + S * (entry T b ib % 2048)) &&
          mergeGo T a b c S n (ic + 1) (ia + 1) (ib + 1))
        (Nat.blt (entry T c ic / 2048) (entry T b ib / 2048) && Nat.beq (entry T c ic) (entry T a ia) &&
          mergeGo T a b c S n (ic + 1) (ia + 1) ib))
      (Nat.beq (entry T b ib / 2048) (entry T c ic / 2048) && Nat.blt (entry T c ic / 2048) (entry T a ia / 2048) &&
        Nat.beq (entry T c ic % 2048) (S * (entry T b ib % 2048)) && mergeGo T a b c S n (ic + 1) ia (ib + 1)) := by
  simp only [mergeGo, natSeq_eq, kif_eq]; rfl

theorem mergeGo_le {a b c S : ℕ} : ∀ (n ic ia ib : ℕ), mergeGo T a b c S n ic ia ib = true →
    ia ≤ a % 256 ∧ ib ≤ b % 256
  | 0, ic, ia, ib, h => by
    rw [mergeGo_zero] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨(beq_t h.1).le, (beq_t h.2).le⟩
  | n + 1, ic, ia, ib, h => by
    rw [mergeGo_step] at h
    rcases kif_t h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases kif_t h with ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [Bool.and_eq_true] at h
      · have := mergeGo_le n _ _ _ h.2; omega
      · have := mergeGo_le n _ _ _ h.2; omega
    · simp only [Bool.and_eq_true] at h
      have := mergeGo_le n _ _ _ h.2; omega

/-- **The merge walk's equation**: the entries of `C` from `ic` are those of `A` times those of `B` to the `S`. -/
theorem mergeGo_sound (w : ℕ → E) {a b c S : ℕ} : ∀ (n ic ia ib : ℕ), mergeGo T a b c S n ic ia ib = true →
    ic + n = c % 256 → prodW w (tl T c ic) = prodW w (tl T a ia) * prodW w (tl T b ib) ^ S
  | 0, ic, ia, ib, h, hn => by
    rw [mergeGo_zero] at h
    simp only [Bool.and_eq_true] at h
    rw [tl_end (by omega), tl_end (beq_t h.1).ge, tl_end (beq_t h.2).ge]
    simp [prodW]
  | n + 1, ic, ia, ib, h, hn => by
    have hc := tl_succ (T := T) (b := c) (i := ic) (by omega)
    rw [mergeGo_step] at h
    rcases kif_t h with ⟨hA, h⟩ | ⟨-, h⟩
    · have hA := beq_t hA
      rcases kif_t h with ⟨hB, h⟩ | ⟨-, h⟩
      · have hB := beq_t hB
        simp only [Bool.and_eq_true] at h
        obtain ⟨hE, hr⟩ := h
        have hE := beq_t hE
        have hl := mergeGo_le n _ _ _ hr
        rw [hc, tl_succ (b := a) (by omega), tl_succ (b := b) (by omega), prodW, prodW, prodW,
          mergeGo_sound w n _ _ _ hr (by omega), entB, entB, entB]
        simp only
        rw [hA, hB, hE, pow_add, pow_mul]
        ring
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨-, hE⟩, hr⟩ := h
        have hE := beq_t hE
        have hl := mergeGo_le n _ _ _ hr
        rw [hc, tl_succ (b := a) (by omega), prodW, prodW, mergeGo_sound w n _ _ _ hr (by omega), entB, entB, hE]
        ring
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hB, -⟩, hE⟩, hr⟩ := h
      have hB := beq_t hB; have hE := beq_t hE
      have hl := mergeGo_le n _ _ _ hr
      rw [hc, tl_succ (b := b) (by omega), prodW, prodW, mergeGo_sound w n _ _ _ hr (by omega), entB, entB]
      simp only
      rw [hB, hE, pow_mul]
      ring

/-- **A product row**: its merge walk gives the bases' equation. -/
theorem mergeOk_sound (w : ℕ → E) {m : ℕ} (h : mergeOk T m = true) :
    prodW w (basesL T (lane T.B (lane T.M (4 * m)))) =
      prodW w (basesL T (lane T.B (lane T.M (4 * m + 1)))) *
        prodW w (basesL T (lane T.B (lane T.M (4 * m + 2)))) ^ lane T.M (4 * m + 3) := by
  simp only [mergeOk, natSeq_eq, nmod] at h
  have := mergeGo_sound w _ 0 0 0 h (by omega)
  rwa [tl_zero, tl_zero, tl_zero] at this

theorem prodW_cat (w : ℕ → E) : ∀ (l l' : List (ℕ × ℕ)), prodW w (l ++ l') = prodW w l * prodW w l'
  | [], l' => by simp [prodW]
  | (b, e) :: l, l' => by simp only [List.cons_append, prodW, prodW_cat w l l', mul_assoc]

/-- **A product row extending `A` by one base** (`appRow`) gives the bases' equation. -/
theorem appRow_sound (w : ℕ → E) {C A B S : ℕ} (h : appRow T C A B S = true) :
    prodW w (basesL T (lane T.B C)) = prodW w (basesL T (lane T.B A)) * prodW w (basesL T (lane T.B B)) ^ S := by
  simp only [appRow, appEnd, natSeq_eq, kif_eq, Bool.cond_false_right, Bool.and_eq_true, nmod, ndiv, nadd, nmul] at h
  obtain ⟨⟨hs, hn⟩, ⟨⟨hb, hd⟩, he⟩⟩ := h
  have hs := beq_t hs; have hn := beq_t hn; have hb := beq_t hb; have hd := beq_t hd; have he := beq_t he
  have hc : basesL T (lane T.B C) = basesL T (lane T.B A) ++ [entB (lane T.BE (lane T.B C / 256 + lane T.B A % 256))] := by
    rw [basesL, hn, List.range_succ, List.map_append, basesL, hs]
    rfl
  have hB : basesL T (lane T.B B) = [entB (lane T.BE (lane T.B B / 256))] := by
    rw [basesL, hb]
    rfl
  rw [hc, hB, prodW_cat, entB, entB, hd, he]
  simp only [prodW, mul_one]
  rw [mul_comm S, pow_mul]

/-- **A product row** (`rowOk`): its bases' equation, by `appRow` or by its merge walk. -/
theorem rowOk_sound (w : ℕ → E) {m : ℕ} (h : rowOk T m = true) :
    prodW w (basesL T (lane T.B (lane T.M (4 * m)))) =
      prodW w (basesL T (lane T.B (lane T.M (4 * m + 1)))) *
        prodW w (basesL T (lane T.B (lane T.M (4 * m + 2)))) ^ lane T.M (4 * m + 3) := by
  simp only [rowOk, prodRow, Bool.or_eq_true] at h
  rcases h with h | h
  · exact appRow_sound w h
  · exact mergeOk_sound w (by rw [mergeOk_row]; exact h)

theorem isM_spec {m c a b S : ℕ} (h : isM T m c a b S = true) :
    m < T.nM ∧ lane T.M (4 * m) = c / 4294967296 ∧ lane T.M (4 * m + 1) = a / 4294967296 ∧
      lane T.M (4 * m + 2) = b / 4294967296 ∧ lane T.M (4 * m + 3) = S := by
  simp only [isM, Bool.and_eq_true, ndiv] at h
  exact ⟨blt_t h.1.1.1.1, beq_t h.1.1.1.2, beq_t h.1.1.2, beq_t h.1.2, beq_t h.2⟩

theorem valW_dec (w : ℕ → E) (c : ℕ) :
    (dec T c).valW w = prodW w (basesL T (lane T.B (c / 4294967296))) * ofK (addressOfIndex (c % 4294967296)) := rfl

/-- **A product row as words**: `C = A · B^S`, its offset `A`'s plus `S` times `B`'s. -/
theorem valW_isM (hp : prodsOk T = true) {m c a b S : ℕ} (h : isM T m c a b S = true)
    (ho : c % 4294967296 = a % 4294967296 + S * (b % 4294967296)) (w : ℕ → E) :
    (dec T c).valW w = (dec T a).valW w * (dec T b).valW w ^ S := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := isM_spec h
  have := rowOk_sound w (prodsOk_rowOk hp hm)
  rw [h1, h2, h3, h4] at this
  have e : ofK (addressOfIndex (a % 4294967296 + S * (b % 4294967296))) =
      ofK (addressOfIndex (a % 4294967296)) * ofK (addressOfIndex (b % 4294967296)) ^ S := by
    rw [addressOfIndex, addressOfIndex, addressOfIndex, pow_add, ← ofK_pow, ← pow_mul, mul_comm (b % 4294967296) S,
      ofK_mul]
  rw [valW_dec, valW_dec, valW_dec, this, ho, e]
  ring

/-- **A product row as words, the cell shifted by `d`**: `C·g^d = A · B^S`, `C`'s offset plus `d` `A`'s plus `S`
times `B`'s. -/
theorem valW_isM_back (hp : prodsOk T = true) {m c a b S d : ℕ} (h : isM T m c a b S = true)
    (ho : c % 4294967296 + d = a % 4294967296 + S * (b % 4294967296)) (w : ℕ → E) :
    (dec T c).valW w * ofK (addressOfIndex d) = (dec T a).valW w * (dec T b).valW w ^ S := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := isM_spec h
  have := rowOk_sound w (prodsOk_rowOk hp hm)
  rw [h1, h2, h3, h4] at this
  have e : ofK (addressOfIndex (c % 4294967296)) * ofK (addressOfIndex d) =
      ofK (addressOfIndex (a % 4294967296)) * ofK (addressOfIndex (b % 4294967296)) ^ S := by
    rw [← ofK_mul, addressOfIndex, addressOfIndex, ← pow_add, ho, addressOfIndex, pow_add, ← ofK_pow, ← pow_mul,
      mul_comm (b % 4294967296) S, ofK_mul]
  rw [valW_dec, valW_dec, valW_dec, this, mul_assoc, e]
  ring

/-- A power of `g` cancels. -/
theorem gpow_cancel {a b : E} {n : ℕ} (h : a * ofK (addressOfIndex n) = b * ofK (addressOfIndex n)) : a = b :=
  mul_right_cancel₀ (fun h0 ↦ gpow_ne_zero n (ofK_injective (h0.trans ofK_zero.symm))) h

/-- **A product row with a shifted factor**: `C = A · (B·g^X)^S`, its offset `A`'s plus `S` times `B`'s and `X`. -/
theorem valW_isM_off (hp : prodsOk T = true) {m c a b S X : ℕ} (h : isM T m c a b S = true)
    (ho : c % 4294967296 = a % 4294967296 + S * (b % 4294967296 + X)) (w : ℕ → E) :
    (dec T c).valW w = (dec T a).valW w * ((dec T b).valW w * ofK (addressOfIndex X)) ^ S := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := isM_spec h
  have := rowOk_sound w (prodsOk_rowOk hp hm)
  rw [h1, h2, h3, h4] at this
  have e : ofK (addressOfIndex (a % 4294967296 + S * (b % 4294967296 + X))) =
      ofK (addressOfIndex (a % 4294967296)) * (ofK (addressOfIndex (b % 4294967296)) * ofK (addressOfIndex X)) ^ S := by
    rw [mul_comm S, addressOfIndex, addressOfIndex, addressOfIndex, addressOfIndex, pow_add, pow_mul, pow_add]
    simp only [ofK_mul, ofK_pow]
  rw [valW_dec, valW_dec, valW_dec, this, ho, e]
  ring

/-! ## Signature cells at the slots -/

theorem basesIs_spec {m gh : ℕ} : ∀ (l : List (ℕ × ℕ)) (j : ℕ), basesIs T m gh l j = true →
    (List.range l.length).map (fun i ↦ entB (lane T.BE (j + i))) = l.map (fun be ↦ (slotV m be.1, be.2)) ∧
      ∀ be ∈ l, be.1 < m + gh
  | [], _, _ => ⟨rfl, fun _ h ↦ by cases h⟩
  | be :: l, j, h => by
    simp only [basesIs, Bool.and_eq_true, nadd, nmul] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h1 := blt_t h1; have h3 : be.2 < 2048 := blt_t h3; have h4 := beq_t h4
    obtain ⟨ih1, ih2⟩ := basesIs_spec l (j + 1) h5
    have he : entB (lane T.BE (j + 0)) = (slotV m be.1, be.2) := by
      rw [Nat.add_zero, h4, entB]
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, he, ← ih1]
      congr 1
      · refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply]; rw [show j + (i + 1) = j + 1 + i by omega]
    · rcases List.mem_cons.mp hx with rfl | hx
      exacts [h1, ih2 x hx]

/-- **A cell interning a signature cell at the slots** (`cellIs`): its bases the signature's, slot `b` the value
`slotV m b`. -/
theorem dec_cellIs {m gh c : ℕ} {cc : CCell} (h : cellIs T m gh c cc = true) :
    dec T c = ⟨cc.bases.map (fun be ↦ (slotV m be.1, be.2)), cc.off⟩ ∧ cc.off < 4294967296 ∧
      ∀ be ∈ cc.bases, be.1 < m + gh := by
  simp only [cellIs, natSeq_eq, basesIsC_eq, Bool.and_eq_true, nmod, ndiv] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := beq_t h1; have h2 := blt_t h2; have h3 := beq_t h3
  obtain ⟨hb, hl⟩ := basesIs_spec cc.bases _ h4
  refine ⟨?_, h2, hl⟩
  simp only [dec, basesL, h3, h1, hb]

theorem prodW_slotV (w : ℕ → E) (m : ℕ) : ∀ l : List (ℕ × ℕ),
    prodW w (l.map (fun be ↦ (slotV m be.1, be.2))) = prodW (fun b ↦ w (slotV m b)) l
  | [] => rfl
  | (b, e) :: l => by simp only [List.map_cons, prodW, prodW_slotV w m l]

/-- The parameters' and ghosts' words as slots: slot `b` is the value `slotV m b`. -/
theorem slotW_slotV (σ : Val) (m : ℕ) (G : HSig) {b : ℕ} (hb : b < m + G.ghosts) :
    slotW ((List.range m).map (vw σ) ++ ownG G σ) b = vw σ (slotV m b) := by
  simp only [slotW, slotV, ownG, nadd, nsub, List.getD_eq_getElem?_getD]
  by_cases h : b < m
  · have h' : Nat.blt b m = true := Nat.ble_eq ▸ h
    rw [h', List.getElem?_append_left (by simpa using h)]
    simp [h]
  · have h' : Nat.blt b m = false := by
      cases hb' : Nat.blt b m
      · rfl
      · exact absurd (blt_t hb') h
    rw [h', List.getElem?_append_right (by simpa using h)]
    simp only [List.length_map, List.length_range]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp

/-- **A signature cell's word at the slots**: the word of the cell interning it. -/
theorem valW_cellIs {m gh c : ℕ} {cc : CCell} (h : cellIs T m gh c cc = true) (σ : Val) (G : HSig)
    (hg : gh ≤ G.ghosts) : (dec T c).valW (vw σ) = cc.valW (slotW ((List.range m).map (vw σ) ++ ownG G σ)) := by
  obtain ⟨hd, -, hl⟩ := dec_cellIs h
  rw [hd, CCell.valW, CCell.valW, prodW_slotV]
  simp only
  rw [prodW_congr (w := fun b ↦ vw σ (slotV m b)) fun be hbe ↦ (slotW_slotV σ m G (by have := hl be hbe; omega)).symm]

/-- **A monomial over values** (`cellV`): the cell's word is the monomial's at the values' words. -/
theorem valW_cellV {c : ℕ} {cc : CCell} (h : cellV T c cc = true) (σ : Val) :
    (dec T c).valW (vw σ) = cc.valW (vw σ) := by
  obtain ⟨hd, -, hl⟩ := dec_cellIs h
  rw [hd, CCell.valW, CCell.valW, prodW_slotV]
  congr 1
  refine prodW_congr fun be hbe ↦ ?_
  have := hl be hbe
  simp only [slotV, show Nat.blt be.1 2097152 = true from Nat.blt_eq.mpr (by omega)]

/-- **A signature index's word at the slots** (`idxIs`). -/
theorem valW_idxIs (h0 : B0 T) {m gh c : ℕ} {i : CIdx} (h : idxIs T m gh c i = true) (σ : Val) (G : HSig)
    (hg : gh ≤ G.ghosts) : (dec T c).valW (vw σ) = (idxC i).valW (slotW ((List.range m).map (vw σ) ++ ownG G σ)) := by
  cases i with
  | num n =>
    simp only [idxIs, Bool.and_eq_true] at h
    have h1 := blt_t h.1; have h2 := beq_t h.2
    rw [h2, dec_const h0 h1]; rfl
  | val v => exact valW_cellIs h σ G hg
  | mono cc => exact valW_cellIs h σ G hg

/-! ## Entry rows -/

theorem preOk_rec {m : ℕ} : ∀ (pre : List CCell) (k : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun cc _ r k ↦ cellIs T m 0 (lane T.P k) cc && r (k + 1))
      pre k = true → ∀ i c, pre[i]? = some c → cellIs T m 0 (lane T.P (k + i)) c = true
  | [], _, _, _, _, hc => by cases hc
  | cc :: pre, k, h, i, c, hc => by
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => cases hc; exact h.1
    | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact preOk_rec pre (k + 1) h.2 i c hc

/-- **The preconditions' rows**: `P[k]` interns `pre[k]` at the parameters. -/
theorem preOk_spec {m : ℕ} {pre : List CCell} (h : preOk T m pre = true) :
    T.nP = pre.length ∧ ∀ k c, pre[k]? = some c → cellIs T m 0 (lane T.P k) c = true := by
  simp only [preOk, Bool.and_eq_true] at h
  refine ⟨beq_t h.1, fun k c hc ↦ ?_⟩
  have := preOk_rec pre 0 h.2 k c hc
  rwa [Nat.zero_add] at this

/-- The fields of entry run `R[k]`, `preR[k]` at the slots. -/
def RunIs (T : Tabs) (m gh k : ℕ) (q : CRun) : Prop :=
  cellIs T m gh (lane T.R (5 * k)) q.base = true ∧ lane T.R (5 * k + 1) = q.stride ∧
    idxIs T m gh (lane T.R (5 * k + 2)) q.lo = true ∧ idxIs T m gh (lane T.R (5 * k + 3)) q.hi = true ∧
    lane T.R (5 * k + 4) = FULL

theorem preROk_rec {m gh : ℕ} : ∀ (preR : List CRun) (k : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun q _ r k ↦ cellIs T m gh (lane T.R (5 * k)) q.base && Nat.beq (lane T.R (5 * k + 1)) q.stride &&
        idxIs T m gh (lane T.R (5 * k + 2)) q.lo && idxIs T m gh (lane T.R (5 * k + 3)) q.hi &&
        Nat.beq (lane T.R (5 * k + 4)) FULL && r (k + 1)) preR k = true →
    ∀ i q, preR[i]? = some q → RunIs T m gh (k + i) q
  | [], _, _, _, _, hc => by cases hc
  | q :: preR, k, h, i, c, hc => by
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases hc
      exact ⟨h.1.1.1.1.1, beq_t h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, beq_t h.1.2⟩
    | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact preROk_rec preR (k + 1) h.2 i c hc

/-- **The entry runs' rows**: `R[k]` interns `preR[k]` at the parameters and ghosts, live everywhere. -/
theorem preROk_spec {m gh : ℕ} {preR : List CRun} (h : preROk T m gh preR = true) {k : ℕ} {q : CRun}
    (hq : preR[k]? = some q) : RunIs T m gh k q := by
  have := preROk_rec preR 0 h k q hq
  rwa [Nat.zero_add] at this

/-- The words of the parameters `0, …, m - 1` and the ghosts: the slots of the own signature. -/
def slotsOf (σ : Val) (m : ℕ) (G : HSig) : List E := (List.range m).map (vw σ) ++ ownG G σ

/-- **A precondition row is written** where the own preconditions are. -/
theorem HFact.w_preRow {m : ℕ} {G : HSig} (h : preOk T m G.pre = true) {k : ℕ} (hk : k < T.nP) {rd : Reader}
    {σ : Val} {W : K → Prop} (hW : ∀ x, PreSet rd G (slotsOf σ m G) x → W x) :
    (HFact.w (dec T (lane T.P k))).Holds rd W σ := by
  obtain ⟨hn, hc⟩ := preOk_spec h
  obtain ⟨c, hkc⟩ : ∃ c, G.pre[k]? = some c := ⟨G.pre[k], List.getElem?_eq_getElem (by omega)⟩
  show W ((dec T (lane T.P k)).addr σ)
  rw [addr_eq, CCell.addrW, valW_cellIs (hc k c hkc) σ G (Nat.zero_le _)]
  exact hW _ (.inl (.inl ⟨c, List.mem_of_getElem? hkc, rfl⟩))

/-- The run an `R` row names. -/
def runOf (T : Tabs) (r : ℕ) : PRun :=
  ⟨dec T (lane T.R (5 * r)), lane T.R (5 * r + 1), dec T (lane T.R (5 * r + 2)), dec T (lane T.R (5 * r + 3))⟩

/-- **An entry run row is written** where the own preconditions are. -/
theorem HFact.run_preRow (h0 : B0 T) {m : ℕ} {G : HSig} (h : preROk T m G.ghosts G.preR = true) {k : ℕ}
    (hk : k < G.preR.length) {rd : Reader} {σ : Val} {W : K → Prop}
    (hW : ∀ x, PreSet rd G (slotsOf σ m G) x → W x) :
    (HFact.run (runOf T k)).Holds rd W σ ∧ lane T.R (5 * k + 4) = FULL := by
  obtain ⟨q, hkq⟩ : ∃ q, G.preR[k]? = some q := ⟨G.preR[k], List.getElem?_eq_getElem hk⟩
  obtain ⟨hb, hs, hl, hh, hf⟩ := preROk_spec h hkq
  refine ⟨fun x hx ↦ hW x (.inl (.inr ⟨q, List.mem_of_getElem? hkq, ?_⟩)), hf⟩
  have := (runSet_congr (valW_cellIs hb σ G le_rfl) (valW_idxIs h0 hl σ G le_rfl) (valW_idxIs h0 hh σ G le_rfl)
    (S := lane T.R (5 * k + 1))).mp hx
  rw [hs] at this
  exact this

/-! ## Pointer rows -/

theorem isRange_spec : ∀ {l : List ℕ} {i : ℕ}, isRange l i = true → l = List.range' i l.length
  | [], _, _ => rfl
  | o :: l, i, h => by
    have h' : (Nat.beq o i && isRange l (i + 1)) = true := h
    simp only [Bool.and_eq_true] at h'
    rw [beq_t h'.1]
    conv_lhs => rw [isRange_spec h'.2]
    rfl

/-- **A guaranteed list's range** (`rngGot`): each of its offsets in the list. -/
theorem rngGot_mem {l : List ℕ} {o : ℕ} (h : o < rngGot l) : o ∈ l := by
  unfold rngGot at h
  cases hr : isRange l 0
  · rw [hr] at h; dsimp only at h; cases h
  · rw [hr] at h; dsimp only at h
    have hl := isRange_spec hr
    exact hl ▸ List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩

/-- **A run bound against a residual's index** (`idxV`): the same word. -/
theorem idxV_valW (h0 : B0 T) {f : ℕ} {i : CIdx} (h : idxV T f i = true) (σ : Val) :
    (dec T f).valW (vw σ) = (idxC i).valW (vw σ) := by
  cases i with
  | num n =>
    simp only [idxV, Bool.and_eq_true] at h
    rw [beq_t h.2, dec_const h0 (blt_t h.1)]
    rfl
  | val w => exact valW_cellV h σ
  | mono cc => exact valW_cellV h σ

/-- **A run against a residual's run** (`runC`): the same base word, stride and bound words. -/
theorem runC_valW (h0 : B0 T) {c S lo hi : ℕ} {r : CRun} (h : runC T c S lo hi r = true) (σ : Val) :
    (dec T c).valW (vw σ) = r.base.valW (vw σ) ∧ S = r.stride ∧
      (dec T lo).valW (vw σ) = (idxC r.lo).valW (vw σ) ∧ (dec T hi).valW (vw σ) = (idxC r.hi).valW (vw σ) := by
  simp only [runC, Bool.and_eq_true] at h
  exact ⟨valW_cellV h.1.1.1 σ, beq_t h.1.1.2, idxV_valW h0 h.1.2 σ, idxV_valW h0 h.2 σ⟩

/-- **A needed list's range** (`rngOf`), below `2^20`: its offsets those below it. -/
theorem rngOf_lt {l : List ℕ} {Z : ℕ} (h : rngOf l = Z) (hZ : Z < 1048576) {o : ℕ} (ho : o ∈ l) : o < Z := by
  unfold rngOf at h
  cases hr : isRange l 0
  · rw [hr] at h; dsimp only at h; omega
  · rw [hr] at h; dsimp only at h
    have hl := isRange_spec hr
    have := (List.mem_range'_1.mp (show o ∈ List.range' 0 l.length from hl ▸ ho)).2
    omega

/-- The offsets `[k / 2^20, k % 2^20)` a pointer run's coverage `k` names (`qNeed`, kind 26's `Vl * 2^20 + Z`). -/
def offsK (k : ℕ) : List ℕ := List.range' (k / 1048576) (k % 1048576 - k / 1048576)

theorem offsK_of_lt {k : ℕ} (h : k < 1048576) : offsK k = List.range k := by
  rw [offsK, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.sub_zero, List.range_eq_range']

theorem offsK_pk {a b : ℕ} (hb : b < 1048576) : offsK (a * 1048576 + b) = List.range' a (b - a) := by
  rw [offsK, show (a * 1048576 + b) / 1048576 = a by omega, show (a * 1048576 + b) % 1048576 = b by omega]

/-- **A needed pointer run's offsets** (`qNeed`), unless the sentinel `2^52`: the offsets its value names. -/
theorem qNeed_spec {l : List ℕ} (h : qNeed l < 4503599627370496) : l = offsK (qNeed l) := by
  unfold qNeed at h ⊢
  revert h
  cases h0 : (isRange l 0 && Nat.blt l.length 1048576)
  · dsimp only
    cases l with
    | nil => intro h; simp only at h; omega
    | cons a t =>
      cases ha : (isRange (a :: t) a && Nat.blt (a + (a :: t).length) 1048576)
      · intro h; simp only [ha] at h; omega
      · intro _
        simp only [ha]
        simp only [Bool.and_eq_true] at ha
        rw [offsK_pk (blt_t ha.2), Nat.add_sub_cancel_left]
        exact isRange_spec ha.1
  · intro _
    dsimp only
    simp only [Bool.and_eq_true] at h0
    rw [offsK_of_lt (blt_t h0.2), List.range_eq_range']
    exact isRange_spec h0.1

/-- **A list's range** (`rngAB`): each offset of `[a, b)` in the list. -/
theorem rngAB_mem {l : List ℕ} {o : ℕ} (h : o ∈ List.range' (rngAB l).1 ((rngAB l).2 - (rngAB l).1)) : o ∈ l := by
  unfold rngAB at h
  match l, h with
  | a :: t, h =>
    cases ha : isRange (a :: t) a
    · simp only [ha, List.range'_zero, Nat.sub_self] at h; cases h
    · simp only [ha, Nat.add_sub_cancel_left] at h
      rw [isRange_spec ha]
      exact h
  | [], h => simp at h

theorem ptrSet_mono {rd : Reader} {a x : K} {l l' : List ℕ} (h : ∀ o ∈ l, o ∈ l') (hx : PtrSet rd a l x) :
    PtrSet rd a l' x := by
  obtain ⟨w, hw, o, ho, rfl⟩ := hx
  exact ⟨w, hw, o, h o ho, rfl⟩

/-- The pointer fact a `PF` row names: the cells at the offsets `[0, k)` past the word at its cell written. -/
def pfOf (T : Tabs) (r : ℕ) : HFact := .ptr (dec T (lane T.PF (3 * r))) (List.range (lane T.PF (3 * r + 1)))

/-- The run of a `Q` row. -/
def qrOf (T : Tabs) (r : ℕ) : PRun :=
  ⟨dec T (lane T.Q (6 * r)), lane T.Q (6 * r + 1), dec T (lane T.Q (6 * r + 2)), dec T (lane T.Q (6 * r + 3))⟩

/-- The pointer run a `Q` row names: at each cell of its run, the cells at the offsets `[0, k)` past its word. -/
def qOf (T : Tabs) (r : ℕ) : HFact := .ptrRun (qrOf T r) (List.range (lane T.Q (6 * r + 4)))

/-- The offsets `[a, b)` of the `QR` row `r`. -/
def qrOffs (T : Tabs) (r : ℕ) : List ℕ := List.range' (lane T.QR (2 * r)) (lane T.QR (2 * r + 1) - lane T.QR (2 * r))

/-- An entry pointer run's offset range (`QR` row `r`): at each cell of `Q[r]`'s run, the cells at the offsets
`[a, b)` past its word written. -/
def qrngOf (T : Tabs) (r : ℕ) : HFact := .ptrRun (qrOf T r) (qrOffs T r)

theorem prePOk_rec {m gh : ℕ} : ∀ (preP : List (CCell × List ℕ)) (k : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun p _ r k ↦ cellIs T m gh (lane T.PF (3 * k)) p.1 && Nat.beq (lane T.PF (3 * k + 1)) (rngGot p.2) &&
        Nat.beq (lane T.PF (3 * k + 2)) FULL && r (k + 1)) preP k = true →
    ∀ i p, preP[i]? = some p → cellIs T m gh (lane T.PF (3 * (k + i))) p.1 = true ∧
      lane T.PF (3 * (k + i) + 1) = rngGot p.2 ∧ lane T.PF (3 * (k + i) + 2) = FULL
  | [], _, _, _, _, hc => by cases hc
  | q :: preP, k, h, i, c, hc => by
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => cases hc; exact ⟨h.1.1.1, beq_t h.1.1.2, beq_t h.1.2⟩
    | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact prePOk_rec preP (k + 1) h.2 i c hc

theorem preQOk_rec {m gh : ℕ} : ∀ (prePR : List (CRun × List ℕ)) (k : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun p _ r k ↦ cellIs T m gh (lane T.Q (6 * k)) p.1.base && Nat.beq (lane T.Q (6 * k + 1)) p.1.stride &&
        idxIs T m gh (lane T.Q (6 * k + 2)) p.1.lo && idxIs T m gh (lane T.Q (6 * k + 3)) p.1.hi &&
        Nat.beq (lane T.Q (6 * k + 4)) (rngGot p.2) && Nat.beq (lane T.Q (6 * k + 5)) FULL && r (k + 1)) prePR k =
      true →
    ∀ i p, prePR[i]? = some p → cellIs T m gh (lane T.Q (6 * (k + i))) p.1.base = true ∧
      lane T.Q (6 * (k + i) + 1) = p.1.stride ∧ idxIs T m gh (lane T.Q (6 * (k + i) + 2)) p.1.lo = true ∧
      idxIs T m gh (lane T.Q (6 * (k + i) + 3)) p.1.hi = true ∧ lane T.Q (6 * (k + i) + 4) = rngGot p.2 ∧
      lane T.Q (6 * (k + i) + 5) = FULL
  | [], _, _, _, _, hc => by cases hc
  | q :: prePR, k, h, i, c, hc => by
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases hc
      exact ⟨h.1.1.1.1.1.1, beq_t h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, beq_t h.1.1.2, beq_t h.1.2⟩
    | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact preQOk_rec prePR (k + 1) h.2 i c hc

/-- **An entry pointer fact row holds** where the own preconditions are written, and is live everywhere. -/
theorem HFact.ptr_preRow {m : ℕ} {G : HSig} (h : prePOk T m G.ghosts G.preP = true) {k : ℕ}
    (hk : k < G.preP.length) {rd : Reader} {σ : Val} {W : K → Prop}
    (hW : ∀ x, PreSet rd G (slotsOf σ m G) x → W x) :
    (pfOf T k).Holds rd W σ ∧ lane T.PF (3 * k + 2) = FULL := by
  obtain ⟨p, hkp⟩ : ∃ p, G.preP[k]? = some p := ⟨G.preP[k], List.getElem?_eq_getElem hk⟩
  have := prePOk_rec G.preP 0 h k p hkp
  rw [Nat.zero_add] at this
  obtain ⟨hc, hn, hf⟩ := this
  refine ⟨fun x hx ↦ hW x (.inr (.inl ⟨p, List.mem_of_getElem? hkp, ?_⟩)), hf⟩
  rw [addr_eq, CCell.addrW, valW_cellIs hc σ G le_rfl, ← CCell.addrW] at hx
  exact ptrSet_mono (fun o ho ↦ rngGot_mem (hn ▸ List.mem_range.mp ho)) hx

/-- **An entry pointer run row holds** where the own preconditions are written, and is live everywhere. -/
theorem HFact.ptrRun_preRow (h0 : B0 T) {m : ℕ} {G : HSig} (h : preQOk T m G.ghosts G.prePR = true) {k : ℕ}
    (hk : k < G.prePR.length) {rd : Reader} {σ : Val} {W : K → Prop}
    (hW : ∀ x, PreSet rd G (slotsOf σ m G) x → W x) :
    (qOf T k).Holds rd W σ ∧ lane T.Q (6 * k + 5) = FULL := by
  obtain ⟨p, hkp⟩ : ∃ p, G.prePR[k]? = some p := ⟨G.prePR[k], List.getElem?_eq_getElem hk⟩
  have := preQOk_rec G.prePR 0 h k p hkp
  rw [Nat.zero_add] at this
  obtain ⟨hb, hs, hl, hh, hn, hf⟩ := this
  refine ⟨fun a ha x hx ↦ hW x (.inr (.inr ⟨p, List.mem_of_getElem? hkp, a, ?_, ?_⟩)), hf⟩
  · have := (runSet_congr (valW_cellIs hb σ G le_rfl) (valW_idxIs h0 hl σ G le_rfl) (valW_idxIs h0 hh σ G le_rfl)
      (S := lane T.Q (6 * k + 1))).mp ha
    rw [hs] at this
    exact this
  · exact ptrSet_mono (fun o ho ↦ rngGot_mem (hn ▸ List.mem_range.mp ho)) hx

theorem preQROk_rec : ∀ (prePR : List (CRun × List ℕ)) (k : ℕ),
    List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun p _ r k ↦ Nat.beq (lane T.QR (2 * k)) (rngAB p.2).1 && Nat.beq (lane T.QR (2 * k + 1)) (rngAB p.2).2 &&
        r (k + 1)) prePR k = true →
    ∀ i p, prePR[i]? = some p → lane T.QR (2 * (k + i)) = (rngAB p.2).1 ∧ lane T.QR (2 * (k + i) + 1) = (rngAB p.2).2
  | [], _, _, _, _, hc => by cases hc
  | q :: prePR, k, h, i, c, hc => by
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => cases hc; exact ⟨beq_t h.1.1, beq_t h.1.2⟩
    | succ i => rw [show k + (i + 1) = k + 1 + i by omega]; exact preQROk_rec prePR (k + 1) h.2 i c hc

/-- **An entry pointer run's offset range holds** (`preQROk`) where the own preconditions are written. -/
theorem HFact.qrng_preRow (h0 : B0 T) {m : ℕ} {G : HSig} (h : preQOk T m G.ghosts G.prePR = true)
    (hr : preQROk T G.prePR = true) {k : ℕ} (hk : k < T.nQR) {rd : Reader} {σ : Val} {W : K → Prop}
    (hW : ∀ x, PreSet rd G (slotsOf σ m G) x → W x) : (qrngOf T k).Holds rd W σ := by
  simp only [preQROk, Bool.and_eq_true] at hr
  have hk' : k < G.prePR.length := by have := beq_t hr.1; omega
  obtain ⟨p, hkp⟩ : ∃ p, G.prePR[k]? = some p := ⟨G.prePR[k], List.getElem?_eq_getElem hk'⟩
  have := preQOk_rec G.prePR 0 h k p hkp
  rw [Nat.zero_add] at this
  obtain ⟨hb, hs, hl, hh, -, -⟩ := this
  have hab := preQROk_rec G.prePR 0 hr.2 k p hkp
  rw [Nat.zero_add] at hab
  refine fun a ha x hx ↦ hW x (.inr (.inr ⟨p, List.mem_of_getElem? hkp, a, ?_, ?_⟩))
  · have := (runSet_congr (valW_cellIs hb σ G le_rfl) (valW_idxIs h0 hl σ G le_rfl) (valW_idxIs h0 hh σ G le_rfl)
      (S := lane T.Q (6 * k + 1))).mp ha
    rw [hs] at this
    exact this
  · refine ptrSet_mono (fun o ho ↦ rngAB_mem ?_) hx
    rw [← hab.1, ← hab.2]
    exact ho

/-! ## Scopes -/

/-- A scope's first live position, its end, and its block's start. -/
def sLo (s : ℕ) : ℕ := s % 1048576
def sHi (s : ℕ) : ℕ := s / 1048576 % 1048576
def sBlk (s : ℕ) : ℕ := s / 1099511627776

theorem live_iff {s p : ℕ} : live s p = true ↔ sLo s ≤ p ∧ p < sHi s := by
  simp only [live, Bool.and_eq_true, nmod, ndiv, sLo, sHi]
  exact ⟨fun h ↦ ⟨ble_t h.1, blt_t h.2⟩, fun h ↦ ⟨Nat.ble_eq ▸ h.1, Nat.ble_eq ▸ h.2⟩⟩

/-- The scope `lo + hi·2^20 + b·2^40`, its lanes in range. -/
theorem scope_lanes {lo hi b : ℕ} (hl : lo < 1048576) (hh : hi < 1048576) :
    sLo (lo + hi * 1048576 + b * 1099511627776) = lo ∧ sHi (lo + hi * 1048576 + b * 1099511627776) = hi ∧
      sBlk (lo + hi * 1048576 + b * 1099511627776) = b := by
  simp only [sLo, sHi, sBlk]
  refine ⟨by omega, by omega, by omega⟩

theorem full_lanes : sLo FULL = 0 ∧ sHi FULL = 1048575 ∧ sBlk FULL = 0 := by
  simp only [FULL, sLo, sHi, sBlk]; decide

/-- A source's scope (`src`, kind 17): its end and block. -/
theorem src_lanes {s e a : ℕ} (h : s / 1048576 = e + a * 1048576) (he : e < 1048576) : sHi s = e ∧ sBlk s = a := by
  simp only [sHi, sBlk]
  refine ⟨by omega, by omega⟩

end

end LeanVM.Guest.CoreMode.HLoc
