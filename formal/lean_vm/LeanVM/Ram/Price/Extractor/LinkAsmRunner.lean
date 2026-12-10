module

public import LeanVM.Ram.Price.Extractor.AsmRunner
public import LeanVM.Facts.LayoutBound
import LeanVM.Protocol.EndToEnd.Front.LayoutInstance
public import LeanVM.Ram.Extractor.CompiledRunner
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Extractor.LinkAsmKeccak
import LeanVM.Ram.Price.Extractor.LinkKeys
import LeanVM.Ram.Price.Extractor.LinkAsmBytes
import LeanVM.Ram.Price.Extractor.LinkTransforms

/-!
# Compiled prices within the models: the candidate run

The compiled run (`candidateDC`, `Ram/Extractor/CompiledRunner.lean`) within the model's closed
form (`candidateM_le`, `AsmRunner.lean`): `runStepM` per step, `memPerM` per memory word,
`codePerM` per instruction, `rowPerM + fileRowM` per `KECCAK` row, `candBaseM`
(**`candidateD_price_le`**), hence `2707000·2^μ` with the layout's bounds (`RunShape`, from the
sizes' check: **`runShape_of_decSizesL`**).

A `KECCAK` step is the dearest (**`execD_price_le`**): its thirteen cells read and kept as an
array, its hinted value unpacked from the index, its input's stages (a valid combination runs at
most one value source's, `stages_le`), Keccak-f (`keccakFD_price_le_rounds`) and its output's
cells checked.

A table read's price depends on the value it reads (`gLogD` decrements it), so the address
tables hold small values (`TableBelow`): from an empty table, `powTableD` writes indices; the
hinted values' index holds packed values below `2^192` (`FreeBelow`).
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
    (h : LeanVM.Extraction.AS.Direct.Keeps ts d d') {t B : ℕ}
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

/-! ## Table reads -/

/-- `addressIndex?` from a table of values below `2^64`. -/
theorem gLogD_price_le {d : Dict} {t κ B : ℕ} (ht : t < 256) (hB : B < 2 ^ 64)
    (hd : TableBelow d t B) (hκ : κ < 64) (a : K) : gLogD.c0.price d t κ a ≤ 451 := by
  have hk := a.lane.toNat_lt
  have hv := hd a.lane.toNat
  have := tagKey_price_le_word ht hk
  have := dictGet_tagKey_le ht hk
  have := op_le_word (o := .lessThan) (a := 0) (b := d.get (tagKey t a.lane.toNat)) (by omega)
    (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := d.get (tagKey t a.lane.toNat)) (b := 1)
    (by omega) (by omega)
  have := op_shl_one_le_word hκ
  have := op_le_word (o := .lessThan) (a := d.get (tagKey t a.lane.toNat) - 1) (b := 2 ^ κ)
    (by omega) (Nat.pow_lt_pow_right (by omega) hκ)
  rw [gLogD.c0.price_eq]
  split <;> split <;> kit_omega [run_atoms]

/-- A memory read. -/
theorem readD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (a : K) : readD.c0.price d κ mem a ≤ 756 := by
  have := gLogD_price_le (by decide) hB hd hκ a
  have := op_shl_one_le_word hκ
  rw [readD.c0.price_eq]
  cases gLogD d tagMem κ a with
  | none => simp only []; kit_omega [run_atoms]
  | some i =>
    simp only [Vector.get.c0.price_eq]
    kit_omega [run_atoms]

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

/-! ## The step -/


/-- A lane set in a state: the array's list, the walk to the lane, the array. -/
theorem vectorSet_price_le (s : KeccakState) (i : ℕ) (x : UInt64) (h : i < 25) :
    Vector.set.c0.price s i x h ≤ 13000 := by
  have := set_le x s.toList i (by omega)
  rw [Vector.set.c0.price_eq s i x h,
    Array.set.c0.price_eq s.toArray i x (by simpa using h)]
  simp only [Vector.size_toArray, List.length_set, Vector.toList_toArray, Vector.length_toList,
    loop] at *
  price_omega

/-- **A hinted value's window**: `z` zeros, the value from byte `s`, one walk of eight bytes. -/
theorem valueWindowD_price_le (v : List UInt8) {s z : ℕ} (hs : s ≤ 16) (hz : z ≤ 2) :
    valueWindowD.c0.price v s z ≤ 15000 := by
  have := replicate_le_closed (0 : UInt8) (n := z) (by omega)
  have := drop_le s v (by omega)
  have := append_le (List.drop s v) (List.replicate z 0)
  have := drop_le (8 * 0) (List.replicate z 0 ++ List.drop s v) (by norm_num)
  have := leWordGo_price_le 8 (List.drop (8 * 0) (List.replicate z 0 ++ List.drop s v)) 0 0
    (by norm_num)
  have := op_le_word (o := .multiply) (a := 8) (b := 0) (by norm_num) (by norm_num)
  have := loop_mono (n := s) (n' := 16) (c := 0) (c' := 0) hs le_rfl
  have := loop_mono (n := z) (n' := 2) (c := 0) (c' := 0) hz le_rfl
  rw [valueWindowD.c0.price_eq]
  simp only [List.length_replicate, loop] at *
  kit_omega [run_atoms]

/-- An `or` of numbers below `2^192`. -/
theorem op_or_le_three {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) :
    op .bitwiseOr a b ≤ 2 * fetch + 9 + put := by
  have hx : a ^^^ b < 2 ^ 192 := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ 192 := lt_of_le_of_lt Nat.and_le_left ha
  have := limbs_le (m := 3) (by omega) ha
  have := limbs_le (m := 3) (by omega) hb
  have := limbs_le (m := 3) (by omega) hx
  have := limbs_le (m := 3) (by omega) hn
  have := limbs_le (m := 3) (by omega) (Nat.xor_lt_two_pow hx hn)
  simp only [op, opBody, Op.price, Op.eval]
  omega

/-- A key of table `t` at a number below `2^128`. -/
theorem tagKey_price_le_wide {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 128) :
    tagKey.c0.price t k ≤ 4 * fetch + 12 + 2 * put + body := by
  have h8 : k <<< 8 < 2 ^ 192 := by rw [Nat.shiftLeft_eq]; omega
  have := op_le_lin (o := .shiftLeft) (a := k) (b := 8) (k := 3) (by omega) (by omega)
    (by omega) (.inr (.inl ⟨rfl, h8⟩))
  have := op_or_le_three (a := k <<< 8) (b := t) h8 (by omega)
  rw [tagKey.c0.price_eq]
  omega

theorem freeKey_lt (r : Registers K) : r.pc.lane.toNat + 2 ^ 64 * r.fp.lane.toNat < 2 ^ 128 := by
  have := r.pc.lane.toNat_lt
  have := r.fp.lane.toNat_lt
  omega

/-- The hinted values' key of the registers: two lanes, a product, a sum, the tag. -/
theorem freeKey_price_le (r : Registers K) : freeKey.c0.price r ≤ 600 := by
  have h1 := r.pc.lane.toNat_lt
  have h2 := r.fp.lane.toNat_lt
  have hk := freeKey_lt r
  have := tagKey_price_le_wide (t := tagFree) (by decide) hk
  have := op_le_lin (o := .shiftLeft) (a := 1) (b := 64) (k := 2) (by omega) (by omega)
    (by omega) (.inr (.inl ⟨rfl, by decide⟩))
  have := op_mul_le_limbs (a := 2 ^ 64) (b := r.fp.lane.toNat) (ka := 2) (kb := 1) (kr := 2)
    (limbs_le (m := 2) (by omega) (by norm_num)) (limbs_le (m := 1) le_rfl (by simpa using h2))
    (limbs_le (m := 2) (by omega) (by norm_num; omega))
  have := op_le_lin (o := .add) (a := r.pc.lane.toNat) (b := 2 ^ 64 * r.fp.lane.toNat) (k := 2)
    (by omega) (by omega) (by omega) (.inl ⟨rfl, hk⟩)
  rw [freeKey.c0.price_eq]
  price_omega

/-- `c % 256` and `c / 256` on a number below `2^192`. -/
theorem op_byte_le {c : ℕ} (hc : c < 2 ^ 192) :
    op .modulo c 256 ≤ 2 * fetch + 9 + put ∧ op .divide c 256 ≤ 2 * fetch + 3 + put := by
  have h1 := limbs_le (m := 3) (by omega) hc
  have h2 := limbs_le (m := 1) le_rfl (show 256 < 2 ^ (64 * 1) by norm_num)
  have h3 := limbs_le (m := 3) (by omega) (show c / 256 < 2 ^ (64 * 3) by omega)
  have h4 := limbs_le (m := 3) (by omega) (show 256 * (c / 256) < 2 ^ (64 * 3) by omega)
  have h5 := limbs_le (m := 3) (by omega) (show c - 256 * (c / 256) < 2 ^ (64 * 3) by omega)
  have h6 := limbs_le (m := 1) le_rfl (show c % 256 < 2 ^ (64 * 1) by omega)
  have h7 := limbs_le (m := 3) (by omega) (show 256 * (c / 256) < 2 ^ (64 * 3) by omega)
  simp only [op, opBody, Op.price, Op.eval]
  constructor
  · have : limbs c * limbs 256 ≤ 3 := by nlinarith
    have : limbs 256 * limbs (c / 256) ≤ 3 := by nlinarith
    omega
  · have : limbs c * limbs 256 ≤ 3 := by nlinarith
    omega

/-- `n` bytes of a number below `2^192`, the lowest first. -/
theorem unpackFree_price_le : ∀ (n c : ℕ), n < 2 ^ 64 → c < 2 ^ 192 →
    unpackFree.c0.price n c ≤ n * 500 + 100
  | 0, c, _, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [unpackFree.c0.price_eq]
    simp only [Nat.rec_zero]
    price_omega
  | n + 1, c, hn, hc => by
    have ih := unpackFree_price_le n (c / 256) (by omega) (by omega)
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    obtain ⟨h1, h2⟩ := op_byte_le hc
    have := op_le_word (o := .bitwiseAnd) (a := c % 256) (b := 255) (by omega) (by decide)
    rw [unpackFree.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    price_omega

/-- The hinted values' table holds packed values below `2^192`. -/
def FreeBelow (d : Dict) : Prop := ∀ r, d.get (freeKey r) < 2 ^ 192

/-- **A hinted value read**: its key, the read, eighteen bytes unpacked (or zeros). -/
theorem freeD_price_le {d : Dict} (hd : FreeBelow d) (r : Registers K) :
    freeD.c0.price d r ≤ 13000 := by
  have := freeKey_price_le r
  have := hd r
  have hk : freeKey r + 1 < 2 ^ (64 * keyLimbs) := by
    have := freeKey_lt r
    unfold freeKey keyLimbs
    rw [tagKey_eq (by decide), show tagFree = 9 from rfl]
    omega
  have := dictGet_le hk
  have := op_eq_le (a := d.get (freeKey r)) (b := 0) (k := 3) (by omega) (by omega) (by omega)
  have := unpackFree_price_le 18 (d.get (freeKey r)) (by norm_num) (by omega)
  have := replicate_le_closed (0 : UInt8) (n := 18) (by norm_num)
  have : dget = 103 := rfl
  rw [freeD.c0.price_eq]
  split_ifs <;> price_omega

/-! ### The cells -/

/-- Cell `c`'s offset (`keccakCellOffset`): an operand, or a power of `g` times one. -/
theorem cellOffset_price_le (om : Vector K 6) (orun ob8 ocap : K) (c : Fin 13) :
    keccakCellOffset.c0.price om orun ob8 ocap c ≤ 3500 := by
  have hc := c.isLt
  have h1 := powSq_price_le g 4 (c.val - 6) (by omega) (by omega)
  have h2 := powSq_price_le g 4 (c.val - 9) (by omega) (by omega)
  have := op_g_le
  have := op_lt_le_word (a := c.val) (b := 6) (by decide)
  have := op_lt_le_word (a := c.val) (b := 8) (by decide)
  have := op_le_word (o := .equal) (a := c.val) (b := 8) (by omega) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := c.val) (b := 6) (by omega) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := c.val) (b := 9) (by omega) (by decide)
  rw [keccakCellOffset.c0.price_eq]
  split_ifs <;> kit_omega [run_atoms]

/-- Whether cell `c` is unread. -/
theorem unread_price_le (f : KeccakFlagBits) (c : Fin 13) :
    KeccakFlagBits.unread.c0.price f c ≤ 300 := by
  have hc := c.isLt
  have := op_le_word (o := .equal) (a := c.val) (b := 0) (by omega) (by decide)
  have := op_le_word (o := .equal) (a := c.val) (b := 3) (by omega) (by decide)
  rw [KeccakFlagBits.unread.c0.price_eq]
  split_ifs <;> kit_omega [run_atoms]

/-- Cell `c` of a `KECCAK` step: the test, the offset, a memory read. -/
theorem readCellD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 13 → K)
    {poffset : Fin 13 → ℕ} {P : ℕ} (hp : ∀ c, poffset c ≤ P) (unread : Fin 13 → Bool)
    {punread : Fin 13 → ℕ} {U : ℕ} (hu : ∀ c, punread c ≤ U) (c : Fin 13) :
    readCellD.c0.price d κ mem fp offset poffset unread punread c ≤ P + U + 1300 := by
  have := hp c
  have := hu c
  have := readD_price_le hB hd hκ mem (fp * offset c)
  rw [readCellD.c0.price_eq]
  split_ifs <;> kit_omega [run_atoms]

/-- **A `KECCAK` step's cells** over `cs`: each read, the cells rebuilt as an array. -/
theorem readCellsD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 13 → K)
    {poffset : Fin 13 → ℕ} {P : ℕ} (hp : ∀ c, poffset c ≤ P) (unread : Fin 13 → Bool)
    {punread : Fin 13 → ℕ} {U : ℕ} (hu : ∀ c, punread c ≤ U) :
    ∀ cs : List (Fin 13), readCellsD.c0.price d κ mem fp offset poffset unread punread cs ≤
      cs.length * (P + U + 11000) + 8000
  | [] => by
    rw [readCellsD.c0.price_eq, length_ofFnFrom]
    simp only [readCellsD.c0.lam0.price_eq]
    grw [ofFnFrom_zero_le (c := 62) _ _ (by decide) fun _ ↦ by kit_omega [run_atoms]]
    simp only [List.length_nil, loop, arrOfList, A]
    kit_omega [run_atoms]
  | c :: cs => by
    have ih := readCellsD_price_le hB hd hκ mem fp offset hp unread hu cs
    have := readCellD_price_le hB hd hκ mem fp offset hp unread hu c
    rw [readCellsD.c0.price_eq]
    simp only [List.length_cons, length_ofFnFrom, Nat.succ_mul, Nat.lt_add_one, ↓reduceIte]
    cases_opts
    all_goals try grw [ofFnFrom_zero_le (c := 200) _ _ (by decide) fun c' ↦ add_capture_le (by
      rw [readCellsD.c0.lam1.price_eq]; bound_ops; split_ifs <;> kit_omega [run_atoms])]
    all_goals try simp only [loop, arrOfList, A]
    all_goals kit_omega [run_atoms]

/-! ### The input -/

/-- The cell and the limb holding lane `l`. -/
theorem laneCellLimbD_price_le (odd : Bool) (l : Fin 25) :
    laneCellD.c0.price odd l ≤ 200 ∧ laneLimbD.c0.price odd l ≤ 200 := by
  have hl := l.isLt
  have := op_lt_le_word (a := 16) (b := l.val) (by omega)
  have := op_le_word (o := .add) (a := l.val) (b := 1) (by omega) (by decide)
  have := op_le_word (o := .divide) (a := l.val + 1) (b := 2) (by omega) (by decide)
  have := op_le_word (o := .divide) (a := l.val) (b := 2) (by omega) (by decide)
  have := op_le_word (o := .modulo) (a := l.val + 1) (b := 2) (by omega) (by decide)
  have := op_le_word (o := .modulo) (a := l.val) (b := 2) (by omega) (by decide)
  rw [laneCellD.c0.price_eq, laneLimbD.c0.price_eq]
  constructor <;> split_ifs <;> kit_omega [run_atoms]

/-- A lane of `stateOfCellsD`: its cell read twice, its limb. -/
theorem stateOfCellsLam0_price_le (cells : Fin 13 → E) {pcells : Fin 13 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) (odd : Bool) (l : Fin 25) :
    stateOfCellsD.c0.lam0.price cells pcells odd l ≤ 2 * P + 2500 := by
  have := laneCellLimbD_price_le odd l
  have := hp (laneCellD odd l)
  have hb := (laneLimbD odd l).isLt
  have := (getD_le [(cells (laneCellD odd l)).limb 0, (cells (laneCellD odd l)).limb 1]
    (i := laneLimbD odd l) (by omega) 0).trans
    (nth_mono (show (laneLimbD odd l : ℕ) ≤ 1 by omega))
  rw [stateOfCellsD.c0.lam0.price_eq]
  simp only [nth_eq] at *
  kit_omega [run_atoms]

/-- **The cells' state**: twenty-five lanes, each its cell's limb. -/
theorem stateOfCells_price_le (cells : Fin 13 → E) {pcells : Fin 13 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) (odd : Bool) :
    stateOfCellsD.c0.price cells pcells odd ≤ 25 * (2 * P + 3000) + 2000 := by
  rw [stateOfCellsD.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le (c := 2 * P + 2500) _ _ (by decide) fun l ↦
    add_capture_le (stateOfCellsLam0_price_le cells hp odd l)]
  simp only [loop, arrOfList, A]
  kit_omega [run_atoms]

/-- A cell with the immediate added to cell `2`'s high limb. -/
theorem withImmediate_price_le (cells : Fin 13 → E) {pcells : Fin 13 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) (imm : K) (c : Fin 13) :
    withImmediate.c0.price cells pcells imm c ≤ 2 * P + 500 := by
  have := hp c
  have := op_le_word (o := .equal) (a := c.val) (b := 2) (by omega) (by decide)
  rw [withImmediate.c0.price_eq]
  split_ifs <;> kit_omega [run_atoms]

/-- A word read big endian: its bytes, reversed, a word. -/
theorem byteSwapParts_le (w : UInt64) :
    LeanVM.Protocol.KeccakHash.wordBytes.c0.price w +
        List.reverseAux.c0.price (LeanVM.Protocol.KeccakHash.wordBytes w) [] +
        List.drop.c0.price (8 * 0) (LeanVM.Protocol.KeccakHash.wordBytes w).reverse +
        leWordGo.c0.price 8 (List.drop (8 * 0) (LeanVM.Protocol.KeccakHash.wordBytes w).reverse) 0 0
      ≤ 16000 := by
  have := wordBytes_price_le w
  have := reverseAux_le (LeanVM.Protocol.KeccakHash.wordBytes w) []
  have := drop_le (8 * 0) (LeanVM.Protocol.KeccakHash.wordBytes w).reverse (by norm_num)
  have := leWordGo_price_le 8 (List.drop (8 * 0) (LeanVM.Protocol.KeccakHash.wordBytes w).reverse)
    0 0 (by norm_num)
  have : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  simp only [this, loop] at *
  kit_omega [run_atoms]

theorem finOfNat13_price_le {a : ℕ} (ha : a < 13) : Fin.ofNat.c1.price a ≤ 100 := by
  have := op_le_word (o := .modulo) (a := a) (b := 13) (by omega) (by decide)
  rw [Fin.ofNat.c1.price_eq]
  kit_omega [run_atoms]

/-- Under `kp`, lane `3` the key pair word. -/
theorem keccakInKp_price_le (f : KeccakFlags) (cells : Fin 13 → E) {pcells : Fin 13 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) (s : KeccakState) :
    keccakInKp.c0.price f cells pcells s ≤ P + 30000 := by
  have := hp 2
  have := byteSwapParts_le ((cells 2).limb 0).lane
  have := finOfNat13_price_le (a := 2) (by decide)
  have := op_le_word (o := .multiply) (a := 8) (b := 0) (by norm_num) (by norm_num)
  rw [keccakInKp.c0.price_eq]
  bound_by [vectorSet_price_le]
  split_ifs <;> kit_omega [run_atoms]

/-- Under `shift`, lane `4` the node address: a power of `g`, its inverse, a word read big
endian. -/
theorem keccakInShift_price_le (f : KeccakFlags) (cells : Fin 13 → E) {pcells : Fin 13 → ℕ}
    {P : ℕ} (hp : ∀ c, pcells c ≤ P) (imm : K) (s : KeccakState) :
    keccakInShift.c0.price f cells pcells imm s ≤ P + 85000 := by
  have := hp 2
  have := finOfNat13_price_le (a := 2) (by decide)
  have := op_le_word (o := .multiply) (a := 8) (b := 0) (by norm_num) (by norm_num)
  have := op_g_le
  rw [keccakInShift.c0.price_eq]
  rcases f.shift with _ | sh <;> dsimp only
  · kit_omega [run_atoms]
  · have hs := sh.isLt
    have := op_le_word (o := .truncatedSubtract) (a := 8) (b := sh.val) (by norm_num) (by omega)
    have := powSq_price_le g 4 (8 - sh.val) (by omega) (by omega)
    have := invItohTsujii_le (g ^ (8 - sh.val))
    have := byteSwapParts_le (((cells 2).limb 1 + imm) * (g ^ (8 - sh.val)).inv).lane
    bound_by [vectorSet_price_le]
    have : kmul = 214 := rfl
    simp only [kInv] at *
    kit_omega [run_atoms]

/-- Under `start`, the value at byte `40`: three windows, three lanes set. -/
theorem keccakInStart_price_le (f : KeccakFlags) (v : List UInt8) (s : KeccakState) :
    keccakInStart.c0.price f v s ≤ if f.start then 90000 else 200 := by
  rw [keccakInStart.c0.price_eq]
  bound_by [vectorSet_price_le]
  have := valueWindowD_price_le v (s := 0) (z := 0) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 8) (z := 0) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 16) (z := 0) (by omega) (by omega)
  split_ifs <;> kit_omega [run_atoms]

/-- Under `chain`, the padding byte. -/
theorem keccakInChain_price_le (f : KeccakFlags) (s : KeccakState) :
    keccakInChain.c0.price f s ≤ if f.chain then 14000 else 200 := by
  rw [keccakInChain.c0.price_eq]
  bound_by [vectorSet_price_le]
  split_ifs <;> kit_omega [run_atoms]

/-- Under `enc`, the counter: a window, a lane set. -/
theorem keccakInEnc_price_le (f : KeccakFlags) (v : List UInt8) (s : KeccakState) :
    keccakInEnc.c0.price f v s ≤ if f.enc then 30000 else 200 := by
  rw [keccakInEnc.c0.price_eq]
  bound_by [vectorSet_price_le]
  have := valueWindowD_price_le v (s := 0) (z := 0) (by omega) (by omega)
  split_ifs <;> kit_omega [run_atoms]

/-- Under `nodeL` or `nodeR`, the tests. -/
theorem keccakInNode_price_le (f : KeccakFlags) (s : KeccakState) :
    keccakInNode.c0.price f s ≤ 1000 := by
  rw [keccakInNode.c0.price_eq]
  split_ifs <;> kit_omega [run_atoms]

/-- Under `nodeL`, the sibling: three windows, three lanes set. -/
theorem keccakInNodeL_price_le (f : KeccakFlags) (v : List UInt8) (s : KeccakState) :
    keccakInNodeL.c0.price f v s ≤ if f.nodeL then 90000 else 200 := by
  rw [keccakInNodeL.c0.price_eq]
  bound_by [vectorSet_price_le]
  have := valueWindowD_price_le v (s := 0) (z := 2) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 6) (z := 0) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 14) (z := 0) (by omega) (by omega)
  split_ifs <;> kit_omega [run_atoms]

/-- Under `nodeR`, the value and the child: three windows, five lanes set. -/
theorem keccakInNodeR_price_le (f : KeccakFlags) (v : List UInt8) (s : KeccakState) :
    keccakInNodeR.c0.price f v s ≤ if f.nodeR then 120000 else 200 := by
  rw [keccakInNodeR.c0.price_eq]
  bound_by [vectorSet_price_le]
  have := valueWindowD_price_le v (s := 0) (z := 0) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 8) (z := 0) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 16) (z := 0) (by omega) (by omega)
  split_ifs <;> kit_omega [run_atoms]

/-- Under `dig`, the value at byte `0`: three windows, three lanes set. -/
theorem keccakInDig_price_le (f : KeccakFlags) (v : List UInt8) (s : KeccakState) :
    keccakInDig.c0.price f v s ≤ if f.dig then 90000 else 200 := by
  rw [keccakInDig.c0.price_eq]
  bound_by [vectorSet_price_le]
  have := valueWindowD_price_le v (s := 0) (z := 0) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 8) (z := 0) (by omega) (by omega)
  have := valueWindowD_price_le v (s := 16) (z := 0) (by omega) (by omega)
  split_ifs <;> kit_omega [run_atoms]

/-- The value stages: a valid combination takes at most one value source (`start`, `chain`,
`nodeL`, `nodeR`, `enc`), and none with `dig`. -/
theorem stages_le (f : KeccakFlags) :
    (if f.start then 90000 else 200) + (if f.chain then 14000 else 200) +
        (if f.enc then 30000 else 200) + (if f.nodeL then 90000 else 200) +
        (if f.nodeR then 120000 else 200) + (if f.dig then 90000 else 200) ≤ 121000 := by
  obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩,
    hv⟩ := f
  simp only [KeccakFlagBits.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hs⟩, -⟩, -⟩, -⟩, -⟩, hd⟩ := hv
  cases start <;> cases chain <;> cases nodeL <;> cases nodeR <;> cases enc <;> cases dig <;>
    simp_all

/-- **A `KECCAK`'s input, stage by stage**: the cells' state with the immediate, the key pair
word, the node address, one value source. -/
theorem keccakInputD_price_le (f : KeccakFlags) (cells : Fin 13 → E) {pcells : Fin 13 → ℕ}
    {P : ℕ} (hp : ∀ c, pcells c ≤ P) (imm : K) (v : List UInt8) :
    keccakInputD.c0.price f cells pcells imm v ≤ 103 * P + 360000 := by
  have := hp 0
  have hw : ∀ c, keccakInputD.c0.lam0.price cells pcells imm c + capture 2 ≤ 2 * P + 616 :=
    fun c ↦ by
      have := withImmediate_price_le cells hp imm c
      rw [keccakInputD.c0.lam0.price_eq]
      kit_omega [run_atoms]
  have := stateOfCells_price_le (withImmediate cells imm) hw f.odd
  have := stages_le f
  have := finOfNat13_price_le (a := 0) (by decide)
  rw [keccakInputD.c0.price_eq]
  bound_by [keccakInKp_price_le f cells hp, keccakInShift_price_le f cells hp imm,
    keccakInStart_price_le]
  cases_opts <;> bound_by [keccakInChain_price_le, keccakInEnc_price_le, keccakInNode_price_le,
    keccakInNodeL_price_le, keccakInNodeR_price_le, keccakInDig_price_le] <;> split_ifs <;>
    kit_omega [run_atoms]

/-! ### The output -/

/-- `cellLanes odd c`, `c < 13`. -/
theorem cellLanes_price_le (odd : Bool) {c : ℕ} (hc : c < 13) :
    cellLanes.c0.price odd c ≤ 500 := by
  have := op_lt_le_word (a := c) (b := 9) (by decide)
  have := op_lt_le_word (a := c) (b := 1) (by decide)
  have := op_le_word (o := .multiply) (a := 2) (b := c) (by decide) (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := 2 * c) (b := 1) (by omega) (by decide)
  have := op_le_word (o := .equal) (a := c) (b := 8) (by omega) (by decide)
  have := op_le_word (o := .add) (a := 2 * c) (b := 1) (by omega) (by decide)
  rw [cellLanes.c0.price_eq]
  split_ifs <;> kit_omega [run_atoms]

/-- `cellsOfState s odd c`: the cell's lanes, each read. -/
theorem cellsOfState_price_le (s : KeccakState) (odd : Bool) (c : Fin 13) :
    cellsOfState.c0.price s odd c ≤ 1500 := by
  have := cellLanes_price_le odd c.isLt
  rw [cellsOfState.c0.price_eq]
  cases (cellLanes odd c).1 <;> cases (cellLanes odd c).2 <;> dsimp only <;> kit_omega [run_atoms]

/-- Whether a read is `some x`. -/
theorem eqSomeB_price_le (o : Option E) (x : E) : eqSomeB.c0.price o x ≤ 300 := by
  rw [eqSomeB.c0.price_eq]
  cases o <;> dsimp only <;> (try split_ifs) <;> kit_omega [run_atoms]

/-- **The state written** at the cells `cs`: each cell's address, its read, its two lanes. -/
theorem stateAgreeD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp oout : K) (s : KeccakState) (outOdd : Bool) :
    ∀ cs : List (Fin 13), stateAgreeD.c0.price d κ mem fp oout s outOdd cs ≤
      cs.length * 7000 + 100
  | [] => by rw [stateAgreeD.c0.price_eq]; simp only [List.length_nil]; kit_omega [run_atoms]
  | c :: cs => by
    have ih := stateAgreeD_price_le hB hd hκ mem fp oout s outOdd cs
    have := powSq_price_le g 4 c.val (by omega) (by omega)
    have := readD_price_le hB hd hκ mem (fp * (g ^ c.val * oout))
    have := cellsOfState_price_le s outOdd c
    have := eqSomeB_price_le (readD d κ mem (fp * (g ^ c.val * oout))) (cellsOfState s outOdd c)
    have := op_g_le
    have : call 8 = 117 := rfl
    rw [stateAgreeD.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    split_ifs <;> kit_omega [run_atoms]

/-- A cell's sixteen bytes. -/
theorem eToBytes_price_le (x : E) : LeanVM.Parameters.E.toBytes.c0.price x ≤ 20000 := by
  have := wordBytes_price_le (x.limb 0).lane
  have := wordBytes_price_le (x.limb 1).lane
  have := append_le (x.limb 1).toBytes (x.limb 0).toBytes
  have : (x.limb 0).toBytes.length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [LeanVM.Parameters.E.toBytes.c0.price_eq]
  simp only [this, loop] at *
  kit_omega [run_atoms]

/-- The output's value: three lanes' bytes, eighteen of them. -/
theorem outputValue_price_le (s : KeccakState) : outputValue.c0.price s ≤ 50000 := by
  have hm := map_le (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
    (fun l ↦ outputValue.c0.lam0.price s l + capture 1) (c := 8000) (List.range 3)
    fun l _ ↦ add_capture_le (by
      have := wordBytes_price_le (Keccak.lane s l)
      rw [outputValue.c0.lam0.price_eq]; kit_omega [run_atoms])
  have := rangeLoop_le 3 [] (by norm_num)
  have := flatten_le (List.map (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
    (List.range 3))
  have := take_le 18 (List.flatMap (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
    (List.range 3)) (by norm_num)
  have : (List.map (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
      (List.range 3)).flatten.length = 24 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes, List.length_flatten, Function.comp_def,
      List.map_const']
  rw [outputValue.c0.price_eq]
  simp only [List.length_range, List.length_map, this, loop] at *
  kit_omega [run_atoms]

/-- A stream window: both cells' bytes, a drop, eighteen taken. -/
theorem streamWindow_price_le (c : Fin 8) (a b : E) : streamWindow.c0.price c a b ≤ 70000 := by
  have := eToBytes_price_le a
  have := eToBytes_price_le b
  have := append_le b.toBytes a.toBytes
  have := drop_le (2 * c.val) (a.toBytes ++ b.toBytes) (by omega)
  have := take_le 18 (List.drop (2 * c.val) (a.toBytes ++ b.toBytes)) (by norm_num)
  have := loop_mono (n := 2 * c.val) (n' := 14) (c := 0) (c' := 0) (by omega) le_rfl
  have := op_le_word (o := .multiply) (a := 2) (b := c.val) (by decide) (by omega)
  have : a.toBytes.length = 16 := by
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  rw [streamWindow.c0.price_eq]
  simp only [this, loop] at *
  kit_omega [run_atoms]

/-- Two byte lists compared, a round per byte of the first. -/
theorem listBeq_price_le : ∀ a b : List UInt8, List.beq.c0.price a b ≤ a.length * 300 + 200
  | [], b => by
    rw [List.beq.c0.price_eq]
    cases b <;> dsimp only <;> kit_omega [run_atoms]
  | x :: a, [] => by
    rw [List.beq.c0.price_eq]
    dsimp only
    simp only [List.length_cons, Nat.succ_mul]
    kit_omega [run_atoms]
  | x :: a, y :: b => by
    have := listBeq_price_le a b
    rw [List.beq.c0.price_eq]
    dsimp only
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    split_ifs <;> kit_omega [run_atoms]

theorem length_streamWindow (c : Fin 8) (a b : E) : (streamWindow c a b).length ≤ 18 := by
  simp [streamWindow]

/-- **A `KECCAK` step's output check**: the state's thirteen cells, a stream write's window, or
the output's one or two cells. -/
theorem keccakOutD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp oout : K) (f : KeccakFlags) (s : KeccakState) :
    keccakOutD.c0.price d KConsts.std κ mem fp oout f s ≤ 135000 := by
  have hR := readD_price_le hB hd hκ mem
  have := stateAgreeD_price_le hB hd hκ mem fp oout s f.outOdd (List.finRange 13)
  have := outputValue_price_le s
  have := op_g_le
  have : call 8 = 117 := rfl
  simp only [List.length_finRange] at *
  rw [keccakOutD.c0.price_eq, show KConsts.std.cells = List.finRange 13 from rfl]
  by_cases hst : f.st = true
  · simp only [hst, ↓reduceIte]
    kit_omega [run_atoms]
  · simp only [hst, Bool.false_eq_true, ↓reduceIte]
    rcases f.sw with _ | c <;> dsimp only
    · have := hR (fp * oout); have := hR (fp * (g * oout))
      have := eqSomeB_price_le (readD d κ mem (fp * oout)) (firstOutputCell s)
      have := eqSomeB_price_le (readD d κ mem (fp * (g * oout))) (secondOutputCell f.trunc s)
      have : secondOutputCell.c0.price f.trunc s ≤ 200 := by
        rw [secondOutputCell.c0.price_eq]; split_ifs <;> kit_omega [run_atoms]
      split_ifs <;> kit_omega [run_atoms]
    · have := hR (fp * oout); have := hR (fp * (g * oout))
      cases readD d κ mem (fp * oout) <;> cases readD d κ mem (fp * (g * oout)) <;> dsimp only
      all_goals try kit_omega [run_atoms]
      rename_i a b
      have := streamWindow_price_le c a b
      have := listBeq_price_le (streamWindow c a b) (outputValue s)
      have := length_streamWindow c a b
      kit_omega [run_atoms]

/-! ### The step -/

/-- A branch's price is at most its taken side's. -/
theorem ite_zero_le (p : Prop) [Decidable p] (a : ℕ) : (if p then a else 0) ≤ a := by
  split <;> omega

/-- `derefSource mode r v`. -/
theorem derefSource_price_le (mode : DerefMode) (r : Registers K) (v : E) :
    derefSource.c0.price mode r v ≤ 1800 := by
  have := powSq_price_le g 2 2 (by decide) (by decide)
  have := op_g_le
  rw [derefSource.c0.price_eq]
  cases mode <;> dsimp only <;> kit_omega [run_atoms]

/-- A `KECCAK` step: its cells read, its hinted value, its input, Keccak-f, its output checked. -/
theorem execKeccak_parts_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hf : FreeBelow d) (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (r : Registers K)
    (om : Vector K 6) (orun ob8 ocap oout imm : K) (flags : KeccakFlags) (cells : Fin 13 → E)
    (s : KeccakState) :
    readCellsD.c0.price d κ mem r.fp (keccakCellOffset om orun ob8 ocap)
          (fun c ↦ execDC.lam0.price om orun ob8 ocap c + capture 4) flags.unread
          (fun c ↦ execDC.lam1.price flags.toKeccakFlagBits c + capture 1) KConsts.std.cells ≤
        210000 ∧
      freeD.c0.price d r ≤ 13000 ∧
      keccakInputD.c0.price flags cells (fun a ↦ execDC.lam2.price cells a + capture 1) imm
          (freeD d r) ≤ 371000 ∧
      keccakFDC.price KConsts.std.pi KConsts.std.rho KConsts.std.rc s ≤ 1929174 ∧
      keccakOutD.c0.price d KConsts.std κ mem r.fp oout flags
          (keccakFD KConsts.std.pi KConsts.std.rho KConsts.std.rc s) ≤ 135000 := by
  refine ⟨?_, freeD_price_le hf r, ?_, ?_, keccakOutD_price_le hB hd hκ mem r.fp oout flags _⟩
  · have h := readCellsD_price_le hB hd hκ mem r.fp (keccakCellOffset om orun ob8 ocap)
      (poffset := fun c ↦ execDC.lam0.price om orun ob8 ocap c + capture 4) (P := 3700) (fun c ↦ by
        have := cellOffset_price_le om orun ob8 ocap c
        simp only [execDC.lam0.price_eq]; kit_omega [run_atoms]) flags.unread
        (punread := fun c ↦ execDC.lam1.price flags.toKeccakFlagBits c + capture 1) (U := 400)
        (fun c ↦ by
        have := unread_price_le flags.toKeccakFlagBits c
        simp only [execDC.lam1.price_eq]; kit_omega [run_atoms]) (List.finRange 13)
    simp only [List.length_finRange] at h
    exact h.trans (by norm_num)
  · have h := keccakInputD_price_le flags cells
      (pcells := fun a ↦ execDC.lam2.price cells a + capture 1) (P := 100) (fun a ↦ by
        simp only [execDC.lam2.price_eq]; kit_omega [run_atoms]) imm (freeD d r)
    exact h.trans (by norm_num)
  · have h := keccakFD_price_le_rounds piTable rotsBelow_rhoTable LeanVM.Parameters.keccakRC s
    rwa [show LeanVM.Parameters.keccakRC.length = 24 from rfl] at h

/-- An instruction's execution, `KECCAK` the dearest: Keccak-f and its cells. -/
theorem execD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hf : FreeBelow d) (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (r : Registers K)
    (i : LeanIsaInstruction) : execDC.price d KConsts.std κ mem r i ≤ 2660000 := by
  have hR := readD_price_le hB hd hκ mem
  rw [execDC.price_eq]
  cases i with
  | xor oA oB oC =>
    have := hR (r.fp * oA); have := hR (r.fp * oB); have := hR (r.fp * oC); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> kit_omega [run_atoms]
  | mulNative oA oB oC =>
    have := hR (r.fp * oA); have := hR (r.fp * oB); have := hR (r.fp * oC); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> kit_omega [run_atoms]
  | setConstant o k =>
    have := hR (r.fp * o); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> kit_omega [run_atoms]
  | deref o1 o2 o3 mode =>
    have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> (try simp only [derefAddr.c0.price_eq]) <;>
      bound_by [hR] <;> bound_by [derefSource_price_le] <;>
      kit_omega [run_atoms]
  | jump oc od of =>
    have := hR (r.fp * oc); have := hR (r.fp * od); have := hR (r.fp * of); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> kit_omega [run_atoms]
  | keccak om orun ob8 ocap oout imm flags =>
    have := op_g_le
    have : fields 7 = 84 := rfl
    have : call 8 = 117 := rfl
    dsimp only
    cases_opts
    · obtain ⟨h1, -⟩ := execKeccak_parts_le hB hd hf hκ mem r om orun ob8 ocap oout imm flags
        (fun _ ↦ 0) 0
      kit_omega [run_atoms]
    · rename_i cells
      obtain ⟨h1, h2, h3, -⟩ := execKeccak_parts_le hB hd hf hκ mem r om orun ob8 ocap oout imm
        flags cells 0
      kit_omega [run_atoms]
    · rename_i cells s
      obtain ⟨h1, h2, h3, h4, h5⟩ := execKeccak_parts_le hB hd hf hκ mem r om orun ob8 ocap oout
        imm flags cells s
      split_ifs <;> kit_omega [run_atoms]

/-- A step: the instruction's index from table `tagCode`, its execution. -/
theorem stepD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hf : FreeBelow d) (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
    (prog : LeanIsaProgram) (mem : Vector E (2 ^ κ)) (r : Registers K) :
    stepD.c0.price d KConsts.std prog κ mem r ≤ 2661398 := by
  have hℓ : prog.logSize < 64 := by have := prog.logSize_le; unfold maxLogBytecode at this; omega
  have := gLogD_price_le (by decide) hC hc hℓ r.pc
  rw [stepD.c0.price_eq]
  cases_opts
  · kit_omega [run_atoms]
  · rename_i i
    have := execD_price_le hB hd hf hκ mem r (prog.instructions i)
    kit_omega [run_atoms]

/-- A round of the halting loop. -/
def loopRoundC : ℕ := 2661981

/-- The halting loop, `fuel` steps from step `n`. -/
theorem haltLoopD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hf : FreeBelow d) (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
    (prog : LeanIsaProgram) (mem : Vector E (2 ^ κ)) (fin : Registers K) :
    ∀ (fuel n : ℕ) (r : Registers K), n + fuel < 2 ^ 64 →
      haltLoopDC.price d KConsts.std prog κ mem fin fuel n r ≤ fuel * loopRoundC + 275
  | 0, n, r, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [haltLoopDC.price_eq]
    simp only [Nat.rec_zero]
    split_ifs <;> kit_omega [run_atoms]
  | fuel + 1, n, r, hn => by
    have := op_eq0_le_word (a := fuel + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := fuel + 1) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .add) (a := n) (b := 1) (by omega) (by decide)
    have := stepD_price_le hB hd hf hκ hC hc prog mem r
    rw [haltLoopDC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, Nat.succ_mul, loopRoundC]
    split_ifs
    all_goals first
      | kit_omega [run_atoms]
      | (cases_opts
         · kit_omega [run_atoms]
         · rename_i r'
           have := haltLoopD_price_le hB hd hf hκ hC hc prog mem fin fuel (n + 1) r' (by omega)
           simp only [loopRoundC] at this
           kit_omega [run_atoms])

/-! ### The hinted values' index -/

theorem packFree_lt : ∀ bs : List UInt8, packFree bs < 256 ^ (bs.length + 1)
  | [] => by decide
  | b :: bs => by
    have := packFree_lt bs
    have := b.toNat_lt
    rw [packFree, List.length_cons, pow_succ 256 (bs.length + 1)]
    omega

/-- `n` bytes packed, below `2^192`. -/
theorem packFree_price_le : ∀ bs : List UInt8, bs.length ≤ 18 →
    packFree.c0.price bs ≤ bs.length * 300 + 100
  | [], _ => by rw [packFree.c0.price_eq]; dsimp only; kit_omega [run_atoms]
  | b :: bs, h => by
    have hl : bs.length + 1 ≤ 18 := by rw [List.length_cons] at h; omega
    have ih := packFree_price_le bs (by omega)
    have hp := packFree_lt bs
    have hp' : packFree bs < 2 ^ 144 := lt_of_lt_of_le hp (by
      calc 256 ^ (bs.length + 1) ≤ 256 ^ 18 := Nat.pow_le_pow_right (by norm_num) hl
        _ = 2 ^ 144 := by norm_num)
    have := op_mul_le_limbs (a := 256) (b := packFree bs) (ka := 1) (kb := 3) (kr := 3)
      (limbs_le (m := 1) le_rfl (by norm_num)) (limbs_le (m := 3) (by omega) (by omega))
      (limbs_le (m := 3) (by omega) (by omega))
    have := op_le_lin (o := .add) (a := b.toNat) (b := 256 * packFree bs) (k := 3) (by omega)
      (by have := b.toNat_lt; omega) (by omega) (.inl ⟨rfl, by have := b.toNat_lt; omega⟩)
    rw [packFree.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    clear hp hp' h
    price_omega

theorem packFree_vector_lt (v : Vector UInt8 18) : packFree v.toList < 2 ^ 192 := by
  have := packFree_lt v.toList
  rw [Vector.length_toList] at this
  exact lt_of_lt_of_le this (by norm_num)

/-- A row filed keeps the table's packed values below `2^192`. -/
theorem FreeBelow.file {d : Dict} (hd : FreeBelow d) (r : Registers K) (v : Vector UInt8 18) :
    FreeBelow (if d.get (freeKey r) = 0 then d.set (freeKey r) (packFree v.toList) else d) :=
  fun r' ↦ by
    split
    · by_cases h : freeKey r = freeKey r'
      · rw [h, Dict.get_set_self]; exact packFree_vector_lt v
      · rw [Dict.get_set_of_ne _ _ (fun e ↦ h e.symm)]; exact hd r'
    · exact hd r'

theorem FreeBelow.fileFree : ∀ (R : List (Registers K × Vector UInt8 18)) {d : Dict},
    FreeBelow d → FreeBelow (fileFree d R)
  | [], _, hd => hd
  | (r, v) :: R, _, hd => FreeBelow.fileFree R (hd.file r v)

theorem FreeBelow.of_fresh {d : Dict} (h : Fresh d tagFree) : FreeBelow d := fun r ↦ by
  rw [show freeKey r = tagKey tagFree _ from rfl, h]
  norm_num

/-- **The hinted values' index**: `fileRowM` a row, from a table of packed values. -/
theorem fileFree_price_le : ∀ (R : List (Registers K × Vector UInt8 18)) (d : Dict),
    FreeBelow d → fileFree.c0.price d R ≤ R.length * fileRowM + 100
  | [], d, _ => by rw [fileFree.c0.price_eq]; dsimp only; kit_omega [run_atoms]
  | (r, v) :: R, d, hd => by
    have hk : freeKey r + 1 < 2 ^ (64 * keyLimbs) := by
      have := freeKey_lt r
      unfold freeKey keyLimbs
      rw [tagKey_eq (by decide), show tagFree = 9 from rfl]
      omega
    have := freeKey_price_le r
    have := hd r
    have := dictGet_le hk
    have := dictSet_le hk
    have := op_eq_le (a := d.get (freeKey r)) (b := 0) (k := 3) (by omega) (by omega) (by omega)
    have hpk := packFree_price_le v.toList (by simp)
    have : dget = 103 := rfl
    have : dset = 109 := rfl
    have ih := fileFree_price_le R _ (hd.file r v)
    rw [Vector.length_toList] at hpk
    rw [fileFree.c0.price_eq]
    simp only [List.length_cons, fileRowM] at ih ⊢
    clear hk
    generalize fileFree.c0.price (if d.get (freeKey r) = 0 then d.set (freeKey r)
      (packFree v.toList) else d) R = x at ih ⊢
    split_ifs <;> price_omega

/-! ## A stack's execution -/

/-- What the run's price needs of the layout: `buildLayoutLite`'s facts (sizes at most `2^30`,
six tables, every offset below `2^48`, the `KECCAK` rows within its height), the step cap at
most `2^30`. -/
structure RunShape (lay : LayoutLite) : Prop where
  facts : LayoutFacts lay
  steps : stepCapLite lay ≤ 2 ^ 30

theorem RunShape.memory {lay : LayoutLite} (hs : RunShape lay) : lay.logMemory ≤ 30 :=
  hs.facts.logMemory_le

theorem RunShape.bytecode {lay : LayoutLite} (hs : RunShape lay) : lay.logBytecode ≤ 30 :=
  hs.facts.logBytecode_le

theorem RunShape.heights {lay : LayoutLite} (hs : RunShape lay) :
    ∀ x ∈ lay.tableLogHeights, x ≤ 30 :=
  hs.facts.heights_le

theorem RunShape.tables {lay : LayoutLite} (hs : RunShape lay) :
    lay.tableLogHeights.length ≤ 6 :=
  hs.facts.heights_length

theorem RunShape.index {lay : LayoutLite} (hs : RunShape lay) (c : ℕ) :
    (lay.placement c).index < 2 ^ 48 :=
  hs.facts.index_lt c

/-- A memory word read from the stack. -/
theorem memoryImage_price_le {lay : LayoutLite} (hs : RunShape lay) {μ : ℕ}
    (q : Vector K (2 ^ μ)) (a : Fin (2 ^ lay.logMemory)) :
    memoryImageLite.c0.price lay q a ≤ 2400 := by
  have ha : a.val < 2 ^ 30 := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hs.memory)
  have := hs.index LeanVM.Protocol.Verifier.memory0
  have := hs.index LeanVM.Protocol.Verifier.memory1
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by decide) none
  rw [memoryImageLite.c0.price_eq]
  bound_ops
  simp only [nth_eq, LeanVM.Protocol.Verifier.memory0, LeanVM.Protocol.Verifier.memory1] at *
  cases_opts <;> kit_omega [run_atoms]

/-- The public input's words. -/
theorem word01_price_le (p : PublicInput) :
    PublicInput.word0.c0.price p ≤ 400 ∧ PublicInput.word1.c0.price p ≤ 400 := by
  rw [PublicInput.word0.c0.price_eq, PublicInput.word1.c0.price_eq]
  simp only [Fin.ofNat.c2.price_eq]
  bound_ops
  constructor <;> kit_omega [run_atoms]

/-- The boundary's check: the memory's size, its first two words. -/
theorem boundary_price_le {lay : LayoutLite} (hs : RunShape lay) (input : PublicInput) {μ : ℕ}
    (q : Vector K (2 ^ μ)) : boundaryOfStack.c0.price input lay q ≤ 12500 := by
  have := hs.memory
  have := word01_price_le input
  have h1 : op .lessThan lay.logMemory minLogMem ≤ word := op_lt_le_word (by decide)
  have h2 : op .lessThan maxLogMem lay.logMemory ≤ word := op_lt_le_word (by omega)
  rw [boundaryOfStack.c0.price_eq]
  by_cases hm : minLogMem ≤ lay.logMemory ∧ lay.logMemory ≤ maxLogMem
  · rw [dite_eq_left_of_eq_true (eq_true hm)]
    bound_by [memoryImage_price_le hs]
    split_ifs <;> kit_omega [run_atoms]
  · rw [dite_eq_right_of_eq_false (eq_false hm)]
    split_ifs <;> kit_omega [run_atoms]

/-- The memory vector: two entries a word. -/
theorem memoryVec_price_le {lay : LayoutLite} (hs : RunShape lay) {μ : ℕ}
    (q : Vector K (2 ^ μ)) :
    memoryVec.c0.price lay q ≤ 2 ^ lay.logMemory * 652 + 2700 := by
  have hm := hs.memory
  have h2 : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hm
  have := hs.index LeanVM.Protocol.Verifier.memory0
  have := hs.index LeanVM.Protocol.Verifier.memory1
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by decide) none
  have := op_shl_one_le_word (k := lay.logMemory) (by omega)
  rw [memoryVec.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le (c := 188) _ _ (by omega) fun i ↦ add_capture_le (by
    have := i.isLt
    rw [memoryVec.c0.lam0.price_eq]
    bound_ops
    kit_omega [run_atoms])]
  have e0 : LeanVM.Protocol.Verifier.memory0 = 0 := rfl
  have e1 : LeanVM.Protocol.Verifier.memory1 = 1 := rfl
  simp only [nth_eq, loop_eq, arrOfList, A, e0, e1] at *
  cases_opts <;> kit_omega [run_atoms]

/-- The final registers: `g^(2^ℓ - 1)` by squaring. -/
theorem pcFinal_price_le (prog : LeanIsaProgram) :
    LeanIsaProgram.pcFinal.c0.price prog ≤ 20000 := by
  have hℓ := prog.logSize_le
  unfold maxLogBytecode at hℓ
  have h2 : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hℓ
  have := powSq_price_le g 30 (2 ^ prog.logSize - 1) (by omega) (by omega)
  have := op_g_le
  rw [LeanIsaProgram.pcFinal.c0.price_eq]
  bound_ops
  kit_omega [run_atoms]

theorem sum_map_pow_le : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 30) →
    (l.map fun x ↦ 2 ^ x).sum ≤ l.length * 2 ^ 30
  | [], _ => by simp
  | x :: l, h => by
    have := sum_map_pow_le l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (h x List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The step cap: the tables' sizes summed, the memory's and the bytecode's. -/
theorem stepCap_price_le {lay : LayoutLite} (hs : RunShape lay) :
    stepCapLite.c0.price lay ≤ 7700 := by
  have hm := hs.memory
  have hb := hs.bytecode
  have ht := hs.tables
  have hsum := sum_map_pow_le _ hs.heights
  have h2m : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hm
  have h2b : 2 ^ lay.logBytecode ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hb
  have hS := sumNat_price_le (lay.tableLogHeights.map fun x ↦ 2 ^ x) (by
    have := Nat.mul_le_mul_right (2 ^ 30) ht; omega)
  have hl := loop_mono (c := 47) (c' := 47)
    (show (lay.tableLogHeights.map fun x ↦ 2 ^ x).length ≤ 6 by simpa using ht) le_rfl
  have hM := map_le (fun x ↦ 2 ^ x) (fun x ↦ stepCapLite.c0.lam0.price x + capture 0)
    (c := 47)
    lay.tableLogHeights fun x hx ↦ add_capture_le (by
      have := hs.heights x hx
      rw [stepCapLite.c0.lam0.price_eq]
      have := op_shl_one_le_word (k := x) (by omega)
      kit_omega [run_atoms])
  have hl' := loop_mono (c := 47) (c' := 47) ht le_rfl
  rw [stepCapLite.c0.price_eq]
  bound_ops
  simp only [loop] at *
  kit_omega [run_atoms]

/-- The `KECCAK` table's rows within the step cap: its height is one of the cap's terms. -/
theorem RunShape.keccakRows_le {lay : LayoutLite} (hs : RunShape lay) :
    lay.keccakRows < stepCapLite lay := by
  have h := hs.facts.keccakRows_le
  have hx : 2 ^ lay.tableLogHeights.getD LeanVM.Protocol.Verifier.opKeccak 0 ≤
      (lay.tableLogHeights.map fun x ↦ 2 ^ x).sum + 1 := by
    by_cases hk : LeanVM.Protocol.Verifier.opKeccak < lay.tableLogHeights.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hk))).trans (Nat.le_succ _)
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  have := Nat.one_le_two_pow (n := lay.logMemory)
  have := Nat.one_le_two_pow (n := lay.logBytecode)
  unfold stepCapLite
  omega

/-- A row's value offset (`hintedOffset`): three bit tests. -/
theorem hintedOffset_price_le (flags : UInt64) :
    LeanVM.Extraction.hintedOffset.c0.price flags ≤ 600 := by
  rw [LeanVM.Extraction.hintedOffset.c0.price_eq]
  bound_ops
  beta_reduce
  split
  · kit_omega [run_atoms]
  · split <;> split <;> kit_omega [run_atoms]

/-- A byte of a row's input lanes. -/
theorem laneByteD_price_le {μ : ℕ} (q : Vector K (2 ^ μ)) (inAt : Array ℕ) (x i : ℕ)
    (hin : ∀ l, inAt.getD l 0 < 2 ^ 48) (hx : x < 2 ^ 48) (hi : i < 2 ^ 48) :
    LeanVM.Extraction.AS.Direct.laneByteD.c0.price q inAt x i ≤ 400 := by
  have := hin (i / 8)
  have : i % 8 < 8 := Nat.mod_lt _ (by omega)
  rw [LeanVM.Extraction.AS.Direct.laneByteD.c0.price_eq]
  bound_ops
  kit_omega [run_atoms]

/-- A `KECCAK` row: its three entries, its value's offset, its `18` bytes. -/
theorem keccakRowD_price_le {μ : ℕ} (q : Vector K (2 ^ μ)) {pcAt fpAt fAt : ℕ} (inAt : Array ℕ)
    (hp : pcAt < 2 ^ 48) (hf : fpAt < 2 ^ 48) (hF : fAt < 2 ^ 48)
    (hin : ∀ l, inAt.getD l 0 < 2 ^ 48) (x : ℕ) (hx : x < 2 ^ 48) :
    LeanVM.Extraction.AS.Direct.keccakRowD.c0.price q pcAt fpAt fAt inAt x ≤ 23000 := by
  have ho := LeanVM.Extraction.hintedOffset_le (q.getD (fAt + x) 0).lane
  have := hintedOffset_price_le (q.getD (fAt + x) 0).lane
  have hl := Sharp.ofFnFrom_le_const (n := 18) (c := 700) (by decide)
    (fun b ↦ laneByteD q inAt x (LeanVM.Extraction.hintedOffset (q.getD (fAt + x) 0).lane + b.val))
    (fun b ↦ LeanVM.Extraction.AS.Direct.keccakRowD.c0.lam0.price q inAt x
      (LeanVM.Extraction.hintedOffset (q.getD (fAt + x) 0).lane) b + capture 5) fun b ↦ by
        have := laneByteD_price_le q inAt x
          (LeanVM.Extraction.hintedOffset (q.getD (fAt + x) 0).lane + b.val) hin hx (by omega)
        rw [LeanVM.Extraction.AS.Direct.keccakRowD.c0.lam0.price_eq]
        bound_ops
        kit_omega [run_atoms]
  have : last = 76 := rfl
  have : arrOfList 18 = 484 := rfl
  have : get = 63 := rfl
  rw [LeanVM.Extraction.AS.Direct.keccakRowD.c0.price_eq, length_ofFnFrom]
  bound_ops
  kit_omega [run_atoms]

/-- `keccakRowsD`: the columns' placements, then a row at a time. -/
theorem keccakRowsD_price_le {lay : LayoutLite} (hs : RunShape lay) {μ : ℕ}
    (q : Vector K (2 ^ μ)) :
    keccakRowsDC.price lay q ≤ lay.keccakRows * rowPerM + rowsBaseM := by
  have hR : lay.keccakRows < 2 ^ 30 := by have := hs.keccakRows_le; have := hs.steps; omega
  have hidx := hs.index
  have hb : LeanVM.Protocol.Verifier.globalColumnBases.getD LeanVM.Protocol.Verifier.opKeccak 0 =
      66 := by decide +kernel
  have hk : LeanVM.Protocol.Verifier.keccakIn = 16 := by decide +kernel
  have hF : LeanVM.Protocol.Verifier.keccakFlagColumn = 2 := by decide +kernel
  have hin : ∀ l, (Array.ofFn fun l : Fin 25 ↦ (lay.placement (66 + 16 + l.val)).index).getD l 0 <
      2 ^ 48 := fun l ↦ by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split
    · exact hidx _
    · simp
  have hmap := Sharp.map_le (c := 31890)
    (keccakRowD q (lay.placement 66).index (lay.placement (66 + 1)).index
      (lay.placement (66 + 2)).index
      (Array.ofFn fun l : Fin 25 ↦ (lay.placement (66 + 16 + l.val)).index))
    (fun x ↦ keccakRowsDC.lam1.price q
      (Array.ofFn fun l : Fin 25 ↦ (lay.placement (66 + 16 + l.val)).index)
      (lay.placement (66 + 2)).index (lay.placement (66 + 1)).index (lay.placement 66).index x +
        capture 6) (List.range lay.keccakRows) fun x hx ↦ by
      have := List.mem_range.mp hx
      have := keccakRowD_price_le q
        (Array.ofFn fun l : Fin 25 ↦ (lay.placement (66 + 16 + l.val)).index)
        (hidx 66) (hidx (66 + 1)) (hidx (66 + 2)) hin x (by omega)
      rw [keccakRowsDC.lam1.price_eq]
      have : capture 6 = 102 := rfl
      kit_omega [run_atoms]
  have hlanes := Sharp.ofFnFrom_le_const (n := 25) (c := 33000) (by decide)
    (fun l : Fin 25 ↦ (lay.placement (66 + 16 + l.val)).index)
    (fun l ↦ keccakRowsDC.lam0.price lay 66 l + capture 2) fun l ↦ by
      have := Sharp.getD_le lay.placements (i := 66 + 16 + l.val) (by omega) none
      rw [keccakRowsDC.lam0.price_eq, hk]
      bound_ops
      cases_opts <;> kit_omega [run_atoms]
  have g0 := Sharp.getD_le LeanVM.Protocol.Verifier.globalColumnBases
    (i := LeanVM.Protocol.Verifier.opKeccak) (by decide) 0
  have g1 := Sharp.getD_le lay.placements (i := 66) (by decide) none
  have g2 := Sharp.getD_le lay.placements (i := 66 + 1) (by decide) none
  have g3 := Sharp.getD_le lay.placements (i := 66 + 2) (by decide) none
  have hr := Sharp.rangeLoop_le (n := lay.keccakRows) (by omega) []
  rw [keccakRowsDC.price_eq]
  simp only [hb, hk, hF, List.length_range, length_ofFnFrom] at *
  have : last = 76 := rfl
  have : arrOfList 25 = 659 := rfl
  have : LeanVM.Protocol.Verifier.opKeccak = 5 := rfl
  have : closure 6 = 92 := rfl
  have e : lay.keccakRows * step + lay.keccakRows * (31890 + step) = lay.keccakRows * 2 ^ 15 := by
    rw [← Nat.mul_add]; rfl
  unfold rowPerM rowsBaseM
  bound_ops
  cases_opts <;> kit_omega [run_atoms]

/-- **The run within the model's closed form** (`candidateM_le`): `runStepM` per step of the cap,
`memPerM` per memory word, `codePerM` per instruction, `rowPerM + fileRowM` per `KECCAK` row,
`candBaseM`, from empty address tables and an empty hinted values' index. -/
theorem candidateD_price_le {lay : LayoutLite} (hs : RunShape lay) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (hf : Fresh d tagFree) (prog : LeanIsaProgram)
    (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) :
    candidateDC.price d KConsts.std prog input lay q ≤ stepCapLite lay * runStepM +
      2 ^ lay.logMemory * memPerM + 2 ^ prog.logSize * codePerM +
        lay.keccakRows * (rowPerM + fileRowM) + candBaseM := by
  obtain ⟨-, e₂, e₃, e₄, e₅, e₆, e₇⟩ := runner_eq
  have hκ := hs.memory
  have hℓ := prog.logSize_le
  unfold maxLogBytecode at hℓ
  have hS := hs.steps
  have h2m : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hκ
  have h2ℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hℓ
  rw [candidateDC.price_eq]
  set d₁ := powTableD tagMem d (2 ^ lay.logMemory) 0 1
  set d₂ := powTableD tagCode d₁ (2 ^ prog.logSize) 0 1
  set d₃ := fileFree d₂ (keccakRowsD lay q)
  have k₁ : Keeps [tagMem] d d₁ := keeps_powTableD (by decide) _ _ _ _
  have k₂ : Keeps [tagCode] d₁ d₂ := keeps_powTableD (by decide) _ _ _ _
  have k₃ : Keeps [tagFree] d₂ d₃ := keeps_fileFree _ _
  have hd₁ := TableBelow.powTable (t := tagMem) (by decide) (2 ^ lay.logMemory) d 0 1 0
    (TableBelow.of_fresh hm)
  have hc₁ := TableBelow.of_keeps k₁ (t := tagCode) (by decide) (by decide)
    (TableBelow.of_fresh hc)
  have hd₂ := TableBelow.of_keeps k₂ (t := tagMem) (by decide) (by decide) hd₁
  have hc₂ := TableBelow.powTable (t := tagCode) (by decide) (2 ^ prog.logSize) d₁ 0 1 0 hc₁
  have hd₃ := TableBelow.of_keeps k₃ (t := tagMem) (by decide) (by decide) hd₂
  have hc₃ := TableBelow.of_keeps k₃ (t := tagCode) (by decide) (by decide) hc₂
  have hf₂ : FreeBelow d₂ := FreeBelow.of_fresh
    (k₂.fresh (t := tagFree) (by decide) (by decide) (k₁.fresh (by decide) (by decide) hf))
  have hf₃ : FreeBelow d₃ := FreeBelow.fileFree _ hf₂
  have := powTableD_price_le (t := tagMem) (by decide) (2 ^ lay.logMemory) d 0 1 (by omega)
  have := powTableD_price_le (t := tagCode) (by decide) (2 ^ prog.logSize) d₁ 0 1 (by omega)
  have := fileFree_price_le (keccakRowsD lay q) d₂ hf₂
  have := haltLoopD_price_le (B := max 0 (0 + 2 ^ lay.logMemory))
    (C := max 0 (0 + 2 ^ prog.logSize)) (by omega) hd₃ hf₃ (by omega) (by omega) hc₃ prog
    (memoryVec lay q) (Registers.final prog) (stepCapLite lay) 0 Registers.initial (by omega)
  have := memoryVec_price_le hs q
  have := pcFinal_price_le prog
  have := stepCap_price_le hs
  have := boundary_price_le hs input q
  have := keccakRowsD_price_le hs q
  have hR : (keccakRowsD lay q).length = lay.keccakRows := by
    simp only [keccakRowsD, List.length_map, List.length_range]
  have := op_shl_one_le_word (k := lay.logMemory) (by omega)
  have := op_shl_one_le_word (k := prog.logSize) (by omega)
  have := op_lt_le_word (a := lay.logMemory) (b := 64) (by decide)
  have : gPlacement = 2 ^ 17 := rfl
  have : call 8 = 117 := rfl
  have : rowsBaseM = 2 ^ 23 := rfl
  simp only [e₂, e₃, e₄, e₅, e₆, tableEntryC, loopRoundC, hR, fileRowM] at *
  split_ifs <;> cases_opts <;> kit_omega [run_atoms]

/-- **The run in the stack's size**: with the step cap, the memory, the program and the `KECCAK`
rows within the stack, within `2707000` per stack word. -/
theorem candidateD_price_le_stack {lay : LayoutLite} (hs : RunShape lay) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (hf : Fresh d tagFree) (prog : LeanIsaProgram)
    (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) (hS : stepCapLite lay ≤ 2 ^ lay.stackLog)
    (hκ : lay.logMemory ≤ lay.stackLog) (hℓ : prog.logSize ≤ lay.stackLog) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 2707000 + 8924223 := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := runner_eq
  have hR := hs.keccakRows_le
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by omega) hκ
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) hℓ
  have h := candidateD_price_le hs hm hc hf prog input q
  rw [e₂, e₃, e₄, e₅, e₆, e₇] at h
  have : stepCapLite lay * 2661981 ≤ 2 ^ lay.stackLog * 2661981 := Nat.mul_le_mul_right _ hS
  have : 2 ^ lay.logMemory * 1572 ≤ 2 ^ lay.stackLog * 1572 := Nat.mul_le_mul_right _ h1
  have : 2 ^ prog.logSize * 1266 ≤ 2 ^ lay.stackLog * 1266 := Nat.mul_le_mul_right _ h2
  have : lay.keccakRows * (32768 + 9000) ≤ 2 ^ lay.stackLog * (32768 + 9000) :=
    Nat.mul_le_mul_right _ (hR.le.trans hS)
  have := Nat.one_le_two_pow (n := lay.stackLog)
  -- `omega` reaches the recursion limit on these products of `2 ^ lay.stackLog`
  exact h.trans (by linarith)

/-! ## The layout the sizes' check admits -/

open LeanVM.Extraction.AS in
/-- **The run's layout facts from the sizes' check**: its shape, the step cap, the memory and
the program within the stack. -/
theorem runShape_of_decSizesL {prog : LeanIsaProgram}
    {h : List LeanVM.Protocol.EndToEnd.Sound.EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL (bytecodeWordsF prog) h = some (lay, ρ)) :
    RunShape lay ∧ stepCapLite lay ≤ 2 ^ lay.stackLog ∧ lay.logMemory ≤ lay.stackLog ∧
      prog.logSize ≤ lay.stackLog ∧ lay.stackLog ≤ 30 := by
  obtain ⟨lm, rows, hb, -, h30⟩ := built_of_decSizesL hd
  have h30' : lay.stackLog ≤ 30 := h30
  obtain ⟨hf, hl⟩ := buildLayoutLite_facts hb
  have hS := stepCapLite_le_stack hb
  have hκ := logMemory_lt_stackLog hb
  have hβ := logBytecode_lt_stackLog hb
  rw [bytecodeWordsF_eq, LeanVM.Protocol.EndToEnd.Front.log2Strict_length_bytecodeWords] at hl
  have hlb : prog.logSize = lay.logBytecode := by
    have := Option.some.inj hl
    simp only [LeanVM.Protocol.Verifier.busBits] at this
    omega
  refine ⟨⟨hf, hS.trans (Nat.pow_le_pow_right (by omega) h30')⟩, hS, hκ.le, by omega, h30'⟩

open LeanVM.Extraction.AS in
/-- **The run after the sizes' check**, from empty address tables and an empty hinted values'
index: within `2707000` per stack word. -/
theorem candidateD_price_le_of_decSizesL {prog : LeanIsaProgram}
    {h : List LeanVM.Protocol.EndToEnd.Sound.EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL (bytecodeWordsF prog) h = some (lay, ρ)) {d : Dict} (hm : Fresh d tagMem)
    (hc : Fresh d tagCode) (hf : Fresh d tagFree) (input : PublicInput)
    (q : Vector K (2 ^ lay.stackLog)) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 2707000 + 8924223 :=
  have ⟨hs, hS, hκ, hℓ, _⟩ := runShape_of_decSizesL hd
  candidateD_price_le_stack hs hm hc hf prog input q hS hκ hℓ

end

end LeanVM.Ram.Price.Ext
