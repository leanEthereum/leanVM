module

public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Extractor.CompiledShared

/-!
# Compiled prices within the models: the address tables

What the run (`LinkAsmRunner.lean`) and the decoder share: the dictionary's keys of a table
(`tagKey`), tables of small values (`TableBelow`; from an empty table, `powTableD` writes
indices), an address table's entries (**`powTableD_price_le`**: `tableEntryC` each), and powers
in `K` by squaring (**`powSq_price_le`**).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor LeanVM.Ram
open LeanVM.Extraction.AS.Direct LeanVM.Extraction.Fast LeanVM.Semantics LeanVM.Parameters
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-! ## Generic -/

/-- The constants the run's prices read, beyond `kit_atoms`. -/
theorem run_atoms : call 4 = 69 ∧ call 5 = 81 ∧ call 6 = 93 ∧ call 7 = 105 ∧ call 9 = 129 ∧
    call 0 = 21 ∧ closure 0 = 20 ∧ closure 1 = 32 ∧ closure 2 = 44 ∧ closure 3 = 56 ∧
    closure 4 = 68 ∧ closure 5 = 80 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧ field = 18 ∧ arrGet = 41 ∧
    kMul = 144 ∧ fields 3 = 36 ∧ fields 4 = 48 ∧ fields 8 = 96 ∧ capture 1 = 17 ∧ capture 2 = 34 ∧
    capture 3 = 51 ∧ capture 4 = 68 ∧ capture 5 = 85 ∧ capture 0 = 0 ∧ dget = 103 ∧ dset = 109 ∧
    num = 24 ∧ opt = 53 := by
  and_intros <;> rfl

/-- A shift whose result is below `2^128`. -/
theorem op_shiftLeft_le_num {a b : ℕ} (h : a <<< b < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .shiftLeft a b ≤ num := by
  have ha : a < 2 ^ 128 := lt_of_le_of_lt (le_shiftLeft a b) h
  have := limbs_le_two h
  have := limbs_le_two ha
  have := limbs_le_two hb
  simp only [op, opBody, Op.price, Op.eval, num]
  omega

/-- An `or` of numbers below `2^128`. -/
theorem op_or_le_num {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .bitwiseOr a b ≤ num := by
  have hx : a ^^^ b < 2 ^ 128 := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ 128 := lt_of_le_of_lt Nat.and_le_left ha
  have := limbs_le_two ha
  have := limbs_le_two hb
  have := limbs_le_two hx
  have := limbs_le_two hn
  have := limbs_le_two (Nat.xor_lt_two_pow hx hn)
  simp only [op, opBody, Op.price, Op.eval, num]
  omega

/-- `x ↦ x &&& (2^64 - 1)` on `2`, the constant `g`'s lane. -/
theorem op_g_le : op .bitwiseAnd 2 18446744073709551615 ≤ word :=
  op_le_word (by decide) (by decide)

/-! ## Keys and tables -/

theorem tagKey_lt {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) : tagKey t k < 2 ^ 72 := by
  rw [tagKey_eq ht]
  omega

/-- A key of table `t` at a word. -/
theorem tagKey_price_le_word {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    tagKey.c0.price t k ≤ 2 * num + body := by
  have h8 : k <<< 8 < 2 ^ 72 := by rw [Nat.shiftLeft_eq]; omega
  have := op_shiftLeft_le_num (a := k) (b := 8) (by omega) (by omega)
  have := op_or_le_num (a := k <<< 8) (b := t) (by omega) (by omega)
  rw [tagKey.c0.price_eq]
  omega

theorem dictGet_tagKey_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    dictGet (tagKey t k) ≤ dget :=
  dictGet_le (by have := tagKey_lt ht hk; unfold keyLimbs; omega)

theorem dictSet_tagKey_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    dictSet (tagKey t k) ≤ dset :=
  dictSet_le (by have := tagKey_lt ht hk; unfold keyLimbs; omega)

/-- Table `t` of `d` holds values at most `B`. -/
def TableBelow (d : Dict) (t B : ℕ) : Prop := ∀ k, d.get (tagKey t k) ≤ B

theorem TableBelow.of_fresh {d : Dict} {t : ℕ} (h : Fresh d t) : TableBelow d t 0 :=
  fun k ↦ (h k).le

theorem TableBelow.mono {d : Dict} {t B B' : ℕ} (h : TableBelow d t B) (hB : B ≤ B') :
    TableBelow d t B' := fun k ↦ (h k).trans hB

theorem TableBelow.of_keeps {ts : List ℕ} {d d' : Dict}
    (h : LeanVM.Ram.KeepsTags ts d d') {t B : ℕ}
    (ht : t < 256) (hn : t ∉ ts) (hb : TableBelow d t B) : TableBelow d' t B := fun k ↦
  (h t ht hn k).symm ▸ hb k

/-- `powTableD` writes indices up to `i + n`. -/
theorem TableBelow.powTable {t : ℕ} (ht : t < 256) :
    ∀ (n : ℕ) (d : Dict) (i : ℕ) (x : K) (B : ℕ), TableBelow d t B →
      TableBelow (LeanVM.Ram.powTableD t d n i x) t (max B (i + n))
  | 0, d, i, x, B, h => h.mono (le_max_left _ _)
  | n + 1, d, i, x, B, h => by
    rw [LeanVM.Ram.powTableD]
    refine (TableBelow.powTable ht n _ (i + 1) _ (max B (i + 1)) fun k ↦ ?_).mono (by omega)
    rw [get_set_tagKey d ht ht]
    split
    · omega
    · exact (h k).trans (le_max_left _ _)

/-- An address table's entry. -/
def tableEntryC : ℕ := 698

/-- `n` entries of an address table, from index `i`. -/
theorem powTableD_price_le {t : ℕ} (ht : t < 256) :
    ∀ (n : ℕ) (d : Dict) (i : ℕ) (x : K), i + n < 2 ^ 64 →
      powTableDC.price t d n i x ≤ n * tableEntryC + 76
  | 0, d, i, x, _ => by
    rw [powTableDC.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero]
    kit_omega [run_atoms]
  | n + 1, d, i, x, hn => by
    have ih := powTableD_price_le ht n (d.set (tagKey t x.lane.toNat) (i + 1)) (i + 1) (x * g)
      (by omega)
    have hk := x.lane.toNat_lt
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    have := tagKey_price_le_word ht hk
    have := dictSet_tagKey_le ht hk
    have := op_g_le
    rw [powTableDC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, tableEntryC] at *
    rw [Nat.succ_mul]
    kit_omega [run_atoms]

/-! ## Powers of `g` -/

/-- `a ^ n` by squaring, `n < 2^k`: at most `k` rounds. -/
theorem powSq_price_le (a : K) : ∀ (k n : ℕ), n < 2 ^ k → k ≤ 64 →
    LeanVM.Ram.Lang.Rewrite.powSq.c0.price a n ≤ k * 656 + 76
  | 0, n, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Ram.Lang.Rewrite.powSq.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [↓reduceIte]
    kit_omega [run_atoms]
  | k + 1, n, hn, hk => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Lang.Rewrite.powSq.c0.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have := op_eq0_le_word (a := 0) (by decide)
      simp only [↓reduceIte]
      kit_omega [run_atoms]
    · have ih := powSq_price_le (a * a) k (n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      have := op_eq0_le_word hn64
      have := op_le_word (o := .divide) hn64 (b := 2) (by decide)
      have := op_le_word (o := .modulo) hn64 (b := 2) (by decide)
      have := op_le_word (o := .equal) (a := n % 2) (b := 1) (by omega) (by decide)
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      split <;> kit_omega [run_atoms]

end

end LeanVM.Ram.Price.Ext
