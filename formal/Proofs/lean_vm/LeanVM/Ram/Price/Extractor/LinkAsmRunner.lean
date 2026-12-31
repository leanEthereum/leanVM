module

public import LeanVM.Ram.Price.Extractor.AsmRunner
public import LeanVM.Facts.LayoutBound
import LeanVM.Protocol.EndToEnd.Front.LayoutInstance
public import LeanVM.Ram.Extractor.CompiledRunner
import LeanVM.Ram.Price.Extractor.LinkKit
import LeanVM.Ram.Price.Extractor.LinkAsmKeccak
import LeanVM.Ram.Price.Extractor.LinkKeys
import LeanVM.Ram.Price.Extractor.LinkAsmBytes
import LeanVM.Ram.Price.Extractor.LinkAsmSponge
import LeanVM.Ram.Price.Extractor.LinkTransforms

/-!
# Compiled prices within the models: the candidate run

The compiled run (`candidateDC`, `Ram/Extractor/CompiledRunner.lean`) within the model's closed
form (`AsmRunner.lean`): `runStepM` per step, `memPerM` per memory word,
`codePerM` per instruction, `candBaseM` (**`candidateD_price_le`**), hence `2375000·2^μ` with
the layout's bounds (`RunShape`, from the sizes' check: **`runShape_of_decSizesL`**).

A `KECCAK` step is the dearest (**`execD_price_le`**): its thirteen words read and kept as an
array, packed into its input's number (`packWordsD_price_le`), Keccak-f
(`keccakFD_price_le_rounds`), and the words written checked (`keccakOutD_price_le`).

A table read's price depends on the value it reads (`gLogD` decrements it), so the address
tables hold small values (`TableBelow`): from an empty table, `powTableD` writes indices.
-/

-- the packed words' numbers go up to `2^2560`
set_option exponentiation.threshold 4096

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


/-! ### The cells -/

/-- Cell `c`'s offset (`keccakInputCellOffset`): an operand, read at a price `pom i` of at most
`100`, or a power of `g` times one. -/
theorem cellOffset_price_le (om : Vector K 9) {pom : Fin 9 → ℕ} (ocap : K) (hm : ∀ i, pom i ≤ 100)
    (c : Fin 13) : keccakInputCellOffset.c0.price om pom ocap c ≤ 3600 := by
  have hc := c.isLt
  have h1 := powSq_price_le g 4 (c.val - 9) (by omega) (by omega)
  have := op_g_le
  have := op_lt_le_word (a := c.val) (b := 9) (by decide)
  have := op_le_word (o := .truncatedSubtract) (a := c.val) (b := 9) (by omega) (by decide)
  rw [keccakInputCellOffset.c0.price_eq]
  split_ifs with h0 <;> (try have := hm ⟨c.val, h0⟩) <;> kit_omega [run_atoms]

/-- **A `KECCAK` step's cells** over `cs`: each read, the cells rebuilt as an array. -/
theorem readCellsD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 13 → K)
    {poffset : Fin 13 → ℕ} {P : ℕ} (hp : ∀ c, poffset c ≤ P) :
    ∀ cs : List (Fin 13), readCellsD.c0.price d κ mem fp offset poffset cs ≤
      cs.length * (P + 14000) + 10000
  | [] => by
    rw [readCellsD.c0.price_eq, length_ofFnFrom]
    simp only [readCellsD.c0.lam0.price_eq]
    grw [ofFnFrom_zero_le (c := 62) _ _ (by decide) fun _ ↦ by kit_omega [run_atoms]]
    simp only [List.length_nil, loop, arrOfList, A]
    kit_omega [run_atoms]
  | c :: cs => by
    have ih := readCellsD_price_le hB hd hκ mem fp offset hp cs
    have := hp c
    have := readD_price_le hB hd hκ mem (fp * offset c)
    rw [readCellsD.c0.price_eq]
    simp only [List.length_cons, length_ofFnFrom, Nat.succ_mul, Nat.lt_add_one, ↓reduceIte]
    cases_opts
    all_goals try grw [ofFnFrom_zero_le (c := 200) _ _ (by decide) fun c' ↦ add_capture_le (by
      rw [readCellsD.c0.lam1.price_eq]; bound_ops; split_ifs <;> kit_omega [run_atoms])]
    all_goals try simp only [loop, arrOfList, A]
    all_goals kit_omega [run_atoms]

/-! ### The words' ranges -/

/-- `packOffset p`. -/
theorem packOffset_price_le (p : Fin 5) : packOffset.c0.price p ≤ 100 := by
  have := op_le_word (o := .multiply) (a := 4) (b := p.val) (by decide) (by omega)
  have := op_le_word (o := .add) (a := 2) (b := 4 * p.val) (by decide) (by omega)
  rw [packOffset.c0.price_eq]
  kit_omega [run_atoms]

/-- The bytes a word holds in a layout. -/
theorem range_price_le (l : KeccakLayout) {c : ℕ} (hc : c < 13) :
    KeccakLayout.range.c0.price l c ≤ 1200 := by
  rw [KeccakLayout.range.c0.price_eq]
  cases l with
  | packed p =>
    have := packOffset_price_le p
    have : packOffset p ≤ 18 := by unfold packOffset; omega
    dsimp only
    bound_ops
    split_ifs <;> kit_omega [run_atoms]
  | _ =>
    dsimp only
    bound_ops
    split_ifs <;> kit_omega [run_atoms]

/-- The ranges of the words written: bytes of the state, at most `24` a word. -/
theorem ranges_bounds (write : KeccakWrite) :
    ∀ r ∈ write.ranges, r.1 ≤ 200 ∧ r.2 ≤ 200 ∧ r.2 - r.1 ≤ 24 := by
  rcases write with (_ | _ | p) | _ | _ | p
  case state.packed => revert p; decide
  case cut => revert p; decide
  all_goals decide

/-- The words written, listed. -/
theorem ranges_price_le (write : KeccakWrite) : KeccakWrite.ranges.c0.price write ≤ 30000 := by
  rw [KeccakWrite.ranges.c0.price_eq]
  cases write with
  | state out =>
    have := rangeLoop_le 13 [] (by norm_num)
    have := map_le out.layout.range
      (fun c ↦ KeccakWrite.ranges.c0.lam0.price out.layout c + capture 1) (c := 1300)
      (List.range 13) fun c hc ↦ add_capture_le (by
        have := range_price_le out.layout (List.mem_range.mp hc)
        rw [KeccakWrite.ranges.c0.lam0.price_eq]
        kit_omega [run_atoms])
    simp only [List.length_range, loop] at *
    cases out <;> dsimp only <;> kit_omega [run_atoms]
  | cut p =>
    have := packOffset_price_le p
    dsimp only
    kit_omega [run_atoms]
  | _ => dsimp only; kit_omega [run_atoms]

/-! ### The input -/

theorem wordNumD_lt (x : E) : wordNumD x < 2 ^ 192 := by
  have := (x.limb 0).lane.toNat_lt
  have := (x.limb 1).lane.toNat_lt
  have := (x.limb 2).lane.toNat_lt
  unfold wordNumD
  omega

/-- A word's number. -/
theorem wordNumD_price_le (x : E) : wordNumD.c0.price x ≤ 300 := by
  have h0 := (x.limb 0).lane.toNat_lt
  have h1 := (x.limb 1).lane.toNat_lt
  have h2 := (x.limb 2).lane.toNat_lt
  have h := wordNumD_lt x
  unfold wordNumD at h
  have l64 : limbs (2 ^ 64) ≤ 2 := limbs_le (by norm_num) (by norm_num)
  have := op_le_lin (o := .shiftLeft) (a := 1) (b := 64) (k := 2) (by norm_num) (by norm_num)
    (by norm_num) (.inr (.inl ⟨rfl, by norm_num⟩))
  have := op_mul_le_limbs (a := 2 ^ 64) (b := (x.limb 2).lane.toNat) (kb := 1) (kr := 2) l64
    (limbs_le (by norm_num) (by omega)) (limbs_le (by norm_num) (by omega))
  have := op_le_lin (o := .add) (a := (x.limb 1).lane.toNat)
    (b := 2 ^ 64 * (x.limb 2).lane.toNat) (k := 2) (by norm_num) (by omega) (by omega)
    (.inl ⟨rfl, by omega⟩)
  have := op_mul_le_limbs (a := 2 ^ 64)
    (b := (x.limb 1).lane.toNat + 2 ^ 64 * (x.limb 2).lane.toNat) (kb := 2) (kr := 3) l64
    (limbs_le (by norm_num) (by omega)) (limbs_le (by norm_num) (by omega))
  have := op_le_lin (o := .add) (a := (x.limb 0).lane.toNat)
    (b := 2 ^ 64 * ((x.limb 1).lane.toNat + 2 ^ 64 * (x.limb 2).lane.toNat)) (k := 3)
    (by norm_num) (by omega) (by omega) (.inl ⟨rfl, by omega⟩)
  rw [wordNumD.c0.price_eq]
  simp only [fetch, put, A] at *
  kit_omega [run_atoms]

/-- The packed words are the number of as many bytes as the words hold. -/
theorem packWordsD_lt {read : KeccakLayout} {cells : Fin 13 → E} {cs : List (Fin 13)} {n : ℕ}
    (h : packWordsD read cells cs = some n) :
    n < 2 ^ (8 * (cs.map fun c : Fin 13 ↦ (read.range c).2 - (read.range c).1).sum) := by
  rw [packWordsD_eq] at h
  split at h
  · cases h
    refine (bytesNum_lt _).trans_le (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left 8 ?_))
    rw [List.length_flatMap]
    exact List.sum_le_sum fun c _ ↦ List.length_take_le _ _
  · cases h

theorem sum_range_len_le (read : KeccakLayout) : ∀ cs : List (Fin 13),
    (cs.map fun c : Fin 13 ↦ (read.range c).2 - (read.range c).1).sum ≤ 24 * cs.length
  | [] => le_rfl
  | c :: cs => by
    have := range_len_le read c
    have := sum_range_len_le read cs
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sum_range_len (read : KeccakLayout) :
    ((List.finRange 13).map fun c : Fin 13 ↦ (read.range c).2 - (read.range c).1).sum = 200 := by
  cases read with
  | packed p => revert p; decide
  | _ => decide

theorem range_le (read : KeccakLayout) :
    ∀ c : Fin 13, (read.range c).1 ≤ 200 ∧ (read.range c).2 ≤ 200 := by
  cases read with
  | packed p => revert p; decide
  | _ => decide

/-- **The words, packed**, at most thirteen: each read twice at a price of at most `P`, its range,
its number and its place in the number. -/
theorem packWordsD_price_le (read : KeccakLayout) (cells : Fin 13 → E) {pcells : Fin 13 → ℕ}
    {P : ℕ} (hp : ∀ c, pcells c ≤ P) : ∀ cs : List (Fin 13), cs.length ≤ 13 →
      packWordsD.c0.price read cells pcells cs ≤ cs.length * (P + 3000) + 100
  | [], _ => by
    rw [packWordsD.c0.price_eq]
    simp only [List.length_nil]
    kit_omega [run_atoms]
  | c :: cs, hl => by
    simp only [List.length_cons] at hl
    have ih := packWordsD_price_le read cells hp cs (by omega)
    have := hp c
    have := range_price_le read c.isLt
    have := wordNumD_price_le (cells c)
    have hlen := range_len_le read c
    have hr : (read.range c).1 < 2 ^ 64 ∧ (read.range c).2 < 2 ^ 64 := by
      have := range_le read c
      omega
    have hx := wordNumD_lt (cells c)
    generalize hw : (read.range c).2 - (read.range c).1 = k at *
    have hw4 : 2 ^ (8 * k) < 2 ^ (64 * 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := op_le_word (o := .truncatedSubtract) hr.2 hr.1
    have := op_le_word (o := .multiply) (a := 8) (b := k) (by norm_num) (by omega)
    have := op_le_lin (o := .shiftLeft) (a := 1) (b := 8 * k) (k := 4) (by norm_num) (by norm_num)
      (by omega) (.inr (.inl ⟨rfl, by rw [Nat.one_shiftLeft]; exact hw4⟩))
    have := op_lt_le (a := wordNumD (cells c)) (b := 2 ^ (8 * k)) (k := 3) (by norm_num)
      (.inl hx)
    rw [packWordsD.c0.price_eq]
    rw [List.length_cons, Nat.succ_mul]
    simp only [Nat.lt_add_one, ↓reduceIte, hw]
    rcases hn : packWordsD read cells cs with _ | n
    · dsimp only
      simp only [fetch, put, A] at *
      kit_omega [run_atoms]
    have hnlt : n < 2 ^ (64 * 36) := (packWordsD_lt hn).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by have := sum_range_len_le read cs; omega))
    have hm : 2 ^ (8 * k) * n < 2 ^ (64 * 39) := by
      have h192 : 2 ^ (8 * k) ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 ^ (8 * k) * n < 2 ^ 192 * 2 ^ (64 * 36) :=
            Nat.mul_lt_mul_of_le_of_lt h192 hnlt (Nat.two_pow_pos _)
        _ = 2 ^ (64 * 39) := by rw [← pow_add]
    have := op_mul_le_limbs (a := 2 ^ (8 * k)) (b := n) (limbs_le (by norm_num) hw4)
      (limbs_le (by norm_num) hnlt) (limbs_le (by norm_num) hm)
    have hs : wordNumD (cells c) + 2 ^ (8 * k) * n < 2 ^ (64 * 40) :=
      calc wordNumD (cells c) + 2 ^ (8 * k) * n < 2 ^ (64 * 39) + 2 ^ (64 * 39) :=
            Nat.add_lt_add (hx.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) hm
        _ = 2 ^ (64 * 39 + 1) := (mul_two _).symm.trans (pow_succ 2 _).symm
        _ ≤ 2 ^ (64 * 40) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have := op_le_lin (o := .add) (a := wordNumD (cells c)) (b := 2 ^ (8 * k) * n) (k := 40)
      (by norm_num) (hx.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
      (hm.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (.inl ⟨rfl, hs⟩)
    dsimp only
    simp only [fetch, put, A] at *
    split_ifs <;> kit_omega [run_atoms]

/-- **A `KECCAK`'s input**: its words packed, then the number's lanes. -/
theorem keccakInputD_price_le (read : KeccakLayout) (cells : Fin 13 → E) {pcells : Fin 13 → ℕ}
    {P : ℕ} (hp : ∀ c, pcells c ≤ P) :
    keccakInputD.c0.price read cells pcells (List.finRange 13) ≤ 13 * P + 54000 := by
  have := packWordsD_price_le read cells hp (List.finRange 13) (by simp)
  simp only [List.length_finRange] at this
  rw [keccakInputD.c0.price_eq]
  rcases hn : packWordsD read cells (List.finRange 13) with _ | n
  · dsimp only
    kit_omega [run_atoms]
  · have hlt := packWordsD_lt hn
    rw [sum_range_len] at hlt
    have := unpackState_price_le
      (hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num : 8 * 200 ≤ 64 * 25)))
    dsimp only
    kit_omega [run_atoms]

/-! ### The output -/

/-- Whether a read is `some x`. -/
theorem eqSomeB_price_le (o : Option E) (x : E) : eqSomeB.c0.price o x ≤ 300 := by
  rw [eqSomeB.c0.price_eq]
  cases o <;> dsimp only <;> (try split_ifs) <;> kit_omega [run_atoms]

/-- A word written, off the output's number. -/
theorem rangeWordD_price_le {n : ℕ} (hn : n < 2 ^ (64 * 25)) {r : ℕ × ℕ} (h1 : r.1 ≤ 200)
    (h2 : r.2 ≤ 200) (hr : r.2 - r.1 ≤ 24) : rangeWordD.c0.price n r ≤ 1200 := by
  obtain ⟨a, b⟩ := r
  dsimp only at h1 h2 hr
  have hs : n >>> (8 * a) < 2 ^ (64 * 25) := (Nat.shiftRight_le _ _).trans_lt hn
  have hw4 : 2 ^ (8 * (b - a)) < 2 ^ (64 * 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hx : n >>> (8 * a) % 2 ^ (8 * (b - a)) < 2 ^ (64 * 3) :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hq : n >>> (8 * a) / 2 ^ (8 * (b - a)) < 2 ^ (64 * 25) := (Nat.div_le_self _ _).trans_lt hs
  have hbq : 2 ^ (8 * (b - a)) * (n >>> (8 * a) / 2 ^ (8 * (b - a))) < 2 ^ (64 * 25) :=
    (Nat.mul_div_le _ _).trans_lt hs
  have hmod : op .modulo (n >>> (8 * a)) (2 ^ (8 * (b - a))) ≤ 300 := by
    have l1 := limbs_le (by norm_num) hs
    have l2 := limbs_le (by norm_num) hw4
    have l3 := limbs_le (by norm_num) hq
    have l4 := limbs_le (by norm_num) hbq
    have l5 := limbs_le (m := 25) (by norm_num)
      (hx.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    have m1 := Nat.mul_le_mul l1 l2
    have m2 := Nat.mul_le_mul l2 l3
    have e : n >>> (8 * a) - 2 ^ (8 * (b - a)) * (n >>> (8 * a) / 2 ^ (8 * (b - a))) =
        n >>> (8 * a) % 2 ^ (8 * (b - a)) := by
      have := Nat.mod_add_div (n >>> (8 * a)) (2 ^ (8 * (b - a)))
      omega
    simp only [op, opBody, Op.price, Op.eval, e, fetch, put, A]
    omega
  have := op_le_word (o := .multiply) (a := 8) (b := a) (by norm_num) (by omega)
  have := op_le_lin (o := .shiftRight) (a := n) (b := 8 * a) (k := 25) (by norm_num) hn (by omega)
    (by simp)
  have := op_le_word (o := .truncatedSubtract) (a := b) (b := a) (by omega) (by omega)
  have := op_le_word (o := .multiply) (a := 8) (b := b - a) (by norm_num) (by omega)
  have := op_le_lin (o := .shiftLeft) (a := 1) (b := 8 * (b - a)) (k := 4) (by norm_num)
    (by norm_num) (by omega) (.inr (.inl ⟨rfl, by rw [Nat.one_shiftLeft]; exact hw4⟩))
  have hlane : ∀ i < 3, laneOf.c0.price (n >>> (8 * a) % 2 ^ (8 * (b - a))) i ≤ 100 := by
    intro i hi
    generalize n >>> (8 * a) % 2 ^ (8 * (b - a)) = x at hx
    have := op_le_word (o := .multiply) (a := 64) (b := i) (by norm_num) (by omega)
    have := op_le_lin (o := .shiftRight) (a := x) (b := 64 * i) (k := 3) (by norm_num) hx
      (by omega) (by simp)
    have := op_le_lin (o := .bitwiseAnd) (a := x >>> (64 * i)) (b := 18446744073709551615)
      (k := 3) (by norm_num) ((Nat.shiftRight_le _ _).trans_lt hx) (by norm_num) (by simp)
    rw [laneOf.c0.price_eq]
    simp only [fetch, put, A] at *
    kit_omega [run_atoms]
  have := hlane 0 (by norm_num)
  have := hlane 1 (by norm_num)
  have := hlane 2 (by norm_num)
  rw [rangeWordD.c0.price_eq]
  simp only [fetch, put, A] at *
  kit_omega [run_atoms]

/-- **The words written checked**, from word `k` on, at most thirteen: each a power of `g`, a read,
the output's bytes and a comparison. -/
theorem keccakOutD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp oout : K) {n : ℕ} (hn : n < 2 ^ (64 * 25)) :
    ∀ (rs : List (ℕ × ℕ)) (k : ℕ), k + rs.length ≤ 13 →
      (∀ r ∈ rs, r.1 ≤ 200 ∧ r.2 ≤ 200 ∧ r.2 - r.1 ≤ 24) →
      keccakOutD.c0.price d κ mem fp oout n k rs ≤ rs.length * 7000 + 100
  | [], k, _, _ => by
    rw [keccakOutD.c0.price_eq]
    simp only [List.length_nil]
    kit_omega [run_atoms]
  | r :: rs, k, hk, hr => by
    simp only [List.length_cons] at hk
    have ih := keccakOutD_price_le hB hd hκ mem fp oout hn rs (k + 1) (by omega)
      fun r' h ↦ hr r' (List.mem_cons_of_mem _ h)
    obtain ⟨h1, h2, h3⟩ := hr r List.mem_cons_self
    have := rangeWordD_price_le hn h1 h2 h3
    have := powSq_price_le g 4 k (by omega) (by omega)
    have := readD_price_le hB hd hκ mem (fp * (g ^ k * oout))
    have := eqSomeB_price_le (readD d κ mem (fp * (g ^ k * oout))) (rangeWordD n r)
    have := op_g_le
    have := op_le_word (o := .add) (a := k) (b := 1) (by omega) (by decide)
    have : call 8 = 117 := rfl
    rw [keccakOutD.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    split_ifs <;> kit_omega [run_atoms]

/-! ### The step -/

/-- A `KECCAK` step: its words read, its input, Keccak-f, the words written checked. -/
theorem execKeccak_parts_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (r : Registers K) (om : Vector K 9) (ocap oout : K)
    (flags : KeccakFlags) (cells : Fin 13 → E) (s : KeccakState) :
    readCellsD.c0.price d κ mem r.fp (keccakInputCellOffset om ocap)
          (fun c ↦ execDC.lam0.price om ocap c + capture 2) KConsts.std.cells ≤ 250000 ∧
      keccakInputD.c0.price flags.read cells (fun a ↦ execDC.lam1.price cells a + capture 1)
          KConsts.std.cells ≤ 56000 ∧
      keccakFDC.price KConsts.std.pi KConsts.std.rho KConsts.std.rc s ≤ 1929174 ∧
      packLanes.c0.price (keccakFD KConsts.std.pi KConsts.std.rho KConsts.std.rc s).toList ≤
          6400 ∧
      KeccakWrite.ranges.c0.price flags.write ≤ 30000 ∧
      keccakOutD.c0.price d κ mem r.fp oout
          (packState (keccakFD KConsts.std.pi KConsts.std.rho KConsts.std.rc s)) 0
          flags.write.ranges ≤ 92000 := by
  refine ⟨?_, ?_, ?_, ?_, ranges_price_le flags.write, ?_⟩
  · have h := readCellsD_price_le hB hd hκ mem r.fp (keccakInputCellOffset om ocap)
      (poffset := fun c ↦ execDC.lam0.price om ocap c + capture 2) (P := 3900)
      (fun c ↦ by
        have := cellOffset_price_le om ocap
          (pom := fun a ↦ execDC.lam0.lam0.price om a + capture 1)
          (fun i ↦ by simp only [execDC.lam0.lam0.price_eq]; kit_omega [run_atoms]) c
        simp only [execDC.lam0.price_eq]; kit_omega [run_atoms]) (List.finRange 13)
    simp only [List.length_finRange] at h
    exact h.trans (by norm_num)
  · have h := keccakInputD_price_le flags.read cells
      (pcells := fun a ↦ execDC.lam1.price cells a + capture 1) (P := 100) fun a ↦ by
        simp only [execDC.lam1.price_eq]; kit_omega [run_atoms]
    exact h.trans (by norm_num)
  · have h := keccakFD_price_le_rounds piTable rotsBelow_rhoTable LeanVM.Parameters.keccakRC s
    rwa [show LeanVM.Parameters.keccakRC.length = 24 from rfl] at h
  · have h := packLanes_price_le
      (keccakFD KConsts.std.pi KConsts.std.rho KConsts.std.rc s).toList (by simp)
    rw [Vector.length_toList] at h
    exact h.trans (by norm_num)
  · have hl := length_ranges_le flags.write
    have hn : packState (keccakFD KConsts.std.pi KConsts.std.rho KConsts.std.rc s) <
        2 ^ (64 * 25) := packState_lt _
    exact (keccakOutD_price_le hB hd hκ mem r.fp oout hn _ 0 (by omega)
      (ranges_bounds flags.write)).trans (by omega)

/-- An instruction's execution, `KECCAK` the dearest: Keccak-f and its cells. -/
theorem execD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (r : Registers K)
    (i : LeanIsaInstruction) : execDC.price d KConsts.std κ mem r i ≤ 2370000 := by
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
  | deref o1 o2 o3 =>
    have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> (try simp only [derefAddr.c0.price_eq]) <;>
      bound_by [hR] <;> kit_omega [run_atoms]
  | jump oc od of =>
    have := hR (r.fp * oc); have := hR (r.fp * od); have := hR (r.fp * of); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> kit_omega [run_atoms]
  | keccak om ocap oout flags =>
    have := op_g_le
    have : call 8 = 117 := rfl
    have : arrToList 25 = 829 := rfl
    dsimp only
    cases_opts
    · obtain ⟨h1, -⟩ := execKeccak_parts_le hB hd hκ mem r om ocap oout flags (fun _ ↦ 0) 0
      kit_omega [run_atoms]
    · rename_i cells
      obtain ⟨h1, h2, -⟩ := execKeccak_parts_le hB hd hκ mem r om ocap oout flags cells 0
      kit_omega [run_atoms]
    · rename_i cells s
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        execKeccak_parts_le hB hd hκ mem r om ocap oout flags cells s
      split_ifs <;> kit_omega [run_atoms]

/-- A step: the instruction's index from table `tagCode`, its execution. -/
theorem stepD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
    (prog : LeanIsaProgram) (mem : Vector E (2 ^ κ)) (r : Registers K) :
    stepD.c0.price d KConsts.std prog κ mem r ≤ 2371398 := by
  have hℓ : prog.logSize < 64 := by have := prog.logSize_le; unfold maxLogBytecode at this; omega
  have := gLogD_price_le (by decide) hC hc hℓ r.pc
  rw [stepD.c0.price_eq]
  cases_opts
  · kit_omega [run_atoms]
  · rename_i i
    have := execD_price_le hB hd hκ mem r (prog.instructions i)
    kit_omega [run_atoms]

/-- A round of the halting loop. -/
def loopRoundC : ℕ := 2371981

/-- The halting loop, `fuel` steps from step `n`. -/
theorem haltLoopD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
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
    have := stepD_price_le hB hd hκ hC hc prog mem r
    rw [haltLoopDC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, Nat.succ_mul, loopRoundC]
    split_ifs
    all_goals first
      | kit_omega [run_atoms]
      | (cases_opts
         · kit_omega [run_atoms]
         · rename_i r'
           have := haltLoopD_price_le hB hd hκ hC hc prog mem fin fuel (n + 1) r' (by omega)
           simp only [loopRoundC] at this
           kit_omega [run_atoms])

/-! ## A stack's execution -/

/-- What the run's price needs of the layout: `buildLayoutLite`'s facts (sizes at most `2^30`,
six tables, every offset below `2^48`, the `KECCAK` rows within its height), the step cap at
most `2^32`. -/
structure RunShape (lay : LayoutLite) : Prop where
  facts : LayoutFacts lay
  steps : stepCapLite lay ≤ 2 ^ 32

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
    memoryImageLite.c0.price lay q a ≤ 4500 := by
  have ha : a.val < 2 ^ 30 := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hs.memory)
  have := hs.index LeanVM.Protocol.Verifier.memory0
  have := hs.index LeanVM.Protocol.Verifier.memory1
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by decide) none
  have := hs.index LeanVM.Protocol.Verifier.memory2
  have h2 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory2) (by decide) none
  rw [memoryImageLite.c0.price_eq]
  bound_ops
  simp only [nth_eq, LeanVM.Protocol.Verifier.memory0, LeanVM.Protocol.Verifier.memory1,
    LeanVM.Protocol.Verifier.memory2] at *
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
    (q : Vector K (2 ^ μ)) : boundaryOfStack.c0.price input lay q ≤ 32000 := by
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
    memoryVec.c0.price lay q ≤ 2 ^ lay.logMemory * 794 + 5000 := by
  have hm := hs.memory
  have h2 : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hm
  have := hs.index LeanVM.Protocol.Verifier.memory0
  have := hs.index LeanVM.Protocol.Verifier.memory1
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by decide) none
  have := hs.index LeanVM.Protocol.Verifier.memory2
  have h2 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory2) (by decide) none
  have := op_shl_one_le_word (k := lay.logMemory) (by omega)
  rw [memoryVec.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le (c := 330) _ _ (by omega) fun i ↦ add_capture_le (by
    have := i.isLt
    rw [memoryVec.c0.lam0.price_eq]
    bound_ops
    kit_omega [run_atoms])]
  have e0 : LeanVM.Protocol.Verifier.memory0 = 0 := rfl
  have e1 : LeanVM.Protocol.Verifier.memory1 = 1 := rfl
  have e2 : LeanVM.Protocol.Verifier.memory2 = 2 := rfl
  have : closure 6 = 92 := rfl
  simp only [nth_eq, loop_eq, arrOfList, A, e0, e1, e2] at *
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

/-- **The run within the model's closed form**: `runStepM` per step of the cap,
`memPerM` per memory word, `codePerM` per instruction, `candBaseM`, from empty address tables. -/
theorem candidateD_price_le {lay : LayoutLite} (hs : RunShape lay) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (prog : LeanIsaProgram)
    (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) :
    candidateDC.price d KConsts.std prog input lay q ≤ stepCapLite lay * runStepM +
      2 ^ lay.logMemory * memPerM + 2 ^ prog.logSize * codePerM + candBaseM := by
  obtain ⟨-, e₂, e₃, e₄, e₅⟩ := runner_eq
  have hκ := hs.memory
  have hℓ := prog.logSize_le
  unfold maxLogBytecode at hℓ
  have hS := hs.steps
  have h2m : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hκ
  have h2ℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hℓ
  rw [candidateDC.price_eq]
  set d₁ := powTableD tagMem d (2 ^ lay.logMemory) 0 1
  set d₂ := powTableD tagCode d₁ (2 ^ prog.logSize) 0 1
  have k₁ : Keeps [tagMem] d d₁ := keeps_powTableD (by decide) _ _ _ _
  have k₂ : Keeps [tagCode] d₁ d₂ := keeps_powTableD (by decide) _ _ _ _
  have hd₁ := TableBelow.powTable (t := tagMem) (by decide) (2 ^ lay.logMemory) d 0 1 0
    (TableBelow.of_fresh hm)
  have hc₁ := TableBelow.of_keeps k₁ (t := tagCode) (by decide) (by decide)
    (TableBelow.of_fresh hc)
  have hd₂ := TableBelow.of_keeps k₂ (t := tagMem) (by decide) (by decide) hd₁
  have hc₂ := TableBelow.powTable (t := tagCode) (by decide) (2 ^ prog.logSize) d₁ 0 1 0 hc₁
  have := powTableD_price_le (t := tagMem) (by decide) (2 ^ lay.logMemory) d 0 1 (by omega)
  have := powTableD_price_le (t := tagCode) (by decide) (2 ^ prog.logSize) d₁ 0 1 (by omega)
  have := haltLoopD_price_le (B := max 0 (0 + 2 ^ lay.logMemory))
    (C := max 0 (0 + 2 ^ prog.logSize)) (by omega) hd₂ (by omega) (by omega) hc₂ prog
    (memoryVec lay q) (Registers.final prog) (stepCapLite lay) 0 Registers.initial (by omega)
  have := memoryVec_price_le hs q
  have := pcFinal_price_le prog
  have := stepCap_price_le hs
  have := boundary_price_le hs input q
  have := op_shl_one_le_word (k := lay.logMemory) (by omega)
  have := op_shl_one_le_word (k := prog.logSize) (by omega)
  have := op_lt_le_word (a := lay.logMemory) (b := 64) (by decide)
  have : gPlacement = 2 ^ 17 := rfl
  have : call 8 = 117 := rfl
  simp only [e₂, e₃, e₄, e₅, tableEntryC, loopRoundC] at *
  split_ifs <;> cases_opts <;> kit_omega [run_atoms]

/-- **The run in the stack's size**: with the step cap, the memory and the program within the
stack, within `2375000` per stack word. -/
theorem candidateD_price_le_stack {lay : LayoutLite} (hs : RunShape lay) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (prog : LeanIsaProgram)
    (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) (hS : stepCapLite lay ≤ 2 ^ lay.stackLog)
    (hκ : lay.logMemory ≤ lay.stackLog) (hℓ : prog.logSize ≤ lay.stackLog) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 2375000 + 666479 := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := runner_eq
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by omega) hκ
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) hℓ
  have h := candidateD_price_le hs hm hc prog input q
  rw [e₂, e₃, e₄, e₅] at h
  have : stepCapLite lay * 2371981 ≤ 2 ^ lay.stackLog * 2371981 := Nat.mul_le_mul_right _ hS
  have : 2 ^ lay.logMemory * 1671 ≤ 2 ^ lay.stackLog * 1671 := Nat.mul_le_mul_right _ h1
  have : 2 ^ prog.logSize * 1266 ≤ 2 ^ lay.stackLog * 1266 := Nat.mul_le_mul_right _ h2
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
      prog.logSize ≤ lay.stackLog ∧ lay.stackLog ≤ 32 := by
  obtain ⟨lm, rows, hb, -, h32⟩ := built_of_decSizesL hd
  have h32' : lay.stackLog ≤ 32 := h32
  obtain ⟨hf, hl⟩ := buildLayoutLite_facts hb
  have hS := stepCapLite_le_stack hb
  have hκ := logMemory_lt_stackLog hb
  have hβ := logBytecode_lt_stackLog hb
  rw [bytecodeWordsF_eq, LeanVM.Protocol.EndToEnd.Front.log2Strict_length_bytecodeWords] at hl
  have hlb : prog.logSize = lay.logBytecode := by
    have := Option.some.inj hl
    simp only [LeanVM.Protocol.Verifier.busBits] at this
    omega
  refine ⟨⟨hf, hS.trans (Nat.pow_le_pow_right (by omega) h32')⟩, hS, hκ.le, by omega, h32'⟩

open LeanVM.Extraction.AS in
/-- **The run after the sizes' check**, from empty address tables: within `2375000` per stack
word. -/
theorem candidateD_price_le_of_decSizesL {prog : LeanIsaProgram}
    {h : List LeanVM.Protocol.EndToEnd.Sound.EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL (bytecodeWordsF prog) h = some (lay, ρ)) {d : Dict} (hm : Fresh d tagMem)
    (hc : Fresh d tagCode) (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 2375000 + 666479 :=
  have ⟨hs, hS, hκ, hℓ, _⟩ := runShape_of_decSizesL hd
  candidateD_price_le_stack hs hm hc prog input q hS hκ hℓ

end

end LeanVM.Ram.Price.Ext
