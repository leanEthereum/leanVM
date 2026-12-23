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
`codePerM` per instruction, `candBaseM` (**`candidateD_price_le`**), hence `2665000·2^μ` with
the layout's bounds (`RunShape`, from the sizes' check: **`runShape_of_decSizesL`**).

A `KECCAK` step is the dearest (**`execD_price_le`**): its seventeen cells read and kept as an
array, its input (the state cells' state, then the value slots' stage or their zero check),
Keccak-f (`keccakFD_price_le_rounds`) and its output's cells or placed write checked.

A table read's price depends on the value it reads (`gLogD` decrements it), so the address
tables hold small values (`TableBelow`): from an empty table, `powTableD` writes indices.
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
  op_le_word (by native_decide) (by native_decide)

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
  have := gLogD_price_le (by native_decide) hB hd hκ a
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
    have := op_eq0_le_word (a := 0) (by native_decide)
    simp only [Nat.rec_zero]
    kit_omega [run_atoms]
  | n + 1, d, i, x, hn => by
    have ih := powTableD_price_le ht n (d.set (tagKey t x.lane.toNat) (i + 1)) (i + 1) (x * g)
      (by omega)
    have hk := x.lane.toNat_lt
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by native_decide)
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by native_decide)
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
    have := op_eq0_le_word (a := 0) (by native_decide)
    simp only [↓reduceIte]
    kit_omega [run_atoms]
  | k + 1, n, hn, hk => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Ram.Lang.Rewrite.powSq.c0.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have := op_eq0_le_word (a := 0) (by native_decide)
      simp only [↓reduceIte]
      kit_omega [run_atoms]
    · have ih := powSq_price_le (a * a) k (n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      have := op_eq0_le_word hn64
      have := op_le_word (o := .divide) hn64 (b := 2) (by native_decide)
      have := op_le_word (o := .modulo) hn64 (b := 2) (by native_decide)
      have := op_le_word (o := .equal) (a := n % 2) (b := 1) (by omega) (by native_decide)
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

/-! ### The cells -/

/-- A value slot's index, `a < 2`. -/
theorem finOfNat2_price_le {a : ℕ} (ha : a < 2) : Fin.ofNat.c1.price a ≤ 47 := by
  have := op_le_word (o := .modulo) (a := a) (b := 2) (by omega) (by native_decide)
  rw [Fin.ofNat.c1.price_eq]
  price_omega

/-- Cell `c`'s offset (`keccakInputCellOffset`): an operand, or a power of `g` times one, each
operand read at a price `pom i` or `pox i` of at most `100`. -/
theorem cellOffset_price_le (om : Fin 4 → K) {pom : Fin 4 → ℕ} (otail ob8 ocap : K)
    (ox : Fin 2 → K) {pox : Fin 2 → ℕ} (hm : ∀ i, pom i ≤ 100) (hx : ∀ i, pox i ≤ 100)
    (c : Fin 17) : keccakInputCellOffset.c0.price om pom otail ob8 ocap ox pox c ≤ 3600 := by
  have hc := c.isLt
  have := hx 0; have := hx 1
  have := finOfNat2_price_le (a := 0) (by native_decide)
  have := finOfNat2_price_le (a := 1) (by native_decide)
  have h1 := powSq_price_le g 4 (c.val - 4) (by omega) (by omega)
  have h2 := powSq_price_le g 4 (c.val - 9) (by omega) (by omega)
  have h3 := powSq_price_le g 4 (c.val - 13) (by omega) (by omega)
  have h4 := powSq_price_le g 4 (c.val - 15) (by omega) (by omega)
  have := op_g_le
  have := op_lt_le_word (a := c.val) (b := 4) (by native_decide)
  have := op_lt_le_word (a := c.val) (b := 8) (by native_decide)
  have := op_lt_le_word (a := c.val) (b := 13) (by native_decide)
  have := op_lt_le_word (a := c.val) (b := 15) (by native_decide)
  have := op_le_word (o := .equal) (a := c.val) (b := 8) (by omega) (by native_decide)
  have := op_le_word (o := .truncatedSubtract) (a := c.val) (b := 4) (by omega) (by native_decide)
  have := op_le_word (o := .truncatedSubtract) (a := c.val) (b := 9) (by omega) (by native_decide)
  have := op_le_word (o := .truncatedSubtract) (a := c.val) (b := 13) (by omega) (by native_decide)
  have := op_le_word (o := .truncatedSubtract) (a := c.val) (b := 15) (by omega) (by native_decide)
  rw [keccakInputCellOffset.c0.price_eq]
  split_ifs with h0 <;> (try have := hm ⟨c.val, h0⟩) <;> kit_omega [run_atoms]

/-- **A `KECCAK` step's cells** over `cs`: each read, the cells rebuilt as an array. -/
theorem readCellsD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 17 → K)
    {poffset : Fin 17 → ℕ} {P : ℕ} (hp : ∀ c, poffset c ≤ P) :
    ∀ cs : List (Fin 17), readCellsD.c0.price d κ mem fp offset poffset cs ≤
      cs.length * (P + 14000) + 10000
  | [] => by
    rw [readCellsD.c0.price_eq, length_ofFnFrom]
    simp only [readCellsD.c0.lam0.price_eq]
    grw [ofFnFrom_zero_le (c := 62) _ _ (by native_decide) fun _ ↦ by kit_omega [run_atoms]]
    simp only [List.length_nil, loop, arrOfList, A]
    kit_omega [run_atoms]
  | c :: cs => by
    have ih := readCellsD_price_le hB hd hκ mem fp offset hp cs
    have := hp c
    have := readD_price_le hB hd hκ mem (fp * offset c)
    rw [readCellsD.c0.price_eq]
    simp only [List.length_cons, length_ofFnFrom, Nat.succ_mul, Nat.lt_add_one, ↓reduceIte]
    cases_opts
    all_goals try grw [ofFnFrom_zero_le (c := 200) _ _ (by native_decide) fun c' ↦ add_capture_le (by
      rw [readCellsD.c0.lam1.price_eq]; bound_ops; split_ifs <;> kit_omega [run_atoms])]
    all_goals try simp only [loop, arrOfList, A]
    all_goals kit_omega [run_atoms]

/-! ### The input -/

/-- The cell and the limb holding lane `l`. -/
theorem laneCellLimbD_price_le (odd : Bool) (l : Fin 25) :
    laneCellD.c0.price odd l ≤ 200 ∧ laneLimbD.c0.price odd l ≤ 200 := by
  have hl := l.isLt
  have := op_lt_le_word (a := 16) (b := l.val) (by omega)
  have := op_le_word (o := .add) (a := l.val) (b := 1) (by omega) (by native_decide)
  have := op_le_word (o := .divide) (a := l.val + 1) (b := 2) (by omega) (by native_decide)
  have := op_le_word (o := .divide) (a := l.val) (b := 2) (by omega) (by native_decide)
  have := op_le_word (o := .modulo) (a := l.val + 1) (b := 2) (by omega) (by native_decide)
  have := op_le_word (o := .modulo) (a := l.val) (b := 2) (by omega) (by native_decide)
  rw [laneCellD.c0.price_eq, laneLimbD.c0.price_eq]
  constructor <;> split_ifs <;> kit_omega [run_atoms]

/-- A lane of `stateOfCellsD`: its cell read twice, its limb. -/
theorem stateOfCellsLam0_price_le (cells : Fin 13 → E) {pcells : Fin 13 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) (odd : Bool) (l : Fin 25) :
    stateOfCellsD.c0.lam0.price cells pcells odd l ≤ 3 * P + 3500 := by
  have := laneCellLimbD_price_le odd l
  have := hp (laneCellD odd l)
  have hb := (laneLimbD odd l).isLt
  have := (getD_le [(cells (laneCellD odd l)).limb 0, (cells (laneCellD odd l)).limb 1,
    (cells (laneCellD odd l)).limb 2] (i := laneLimbD odd l) (by omega) 0).trans
    (nth_mono (show (laneLimbD odd l : ℕ) ≤ 2 by omega))
  rw [stateOfCellsD.c0.lam0.price_eq]
  simp only [nth_eq] at *
  kit_omega [run_atoms]

/-- **The cells' state**: twenty-five lanes, each its cell's limb. -/
theorem stateOfCells_price_le (cells : Fin 13 → E) {pcells : Fin 13 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) (odd : Bool) :
    stateOfCellsD.c0.price cells pcells odd ≤ 25 * (3 * P + 4000) + 2000 := by
  rw [stateOfCellsD.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le (c := 3 * P + 3500) _ _ (by native_decide) fun l ↦
    add_capture_le (stateOfCellsLam0_price_le cells hp odd l)]
  simp only [loop, arrOfList, A]
  kit_omega [run_atoms]

/-- A slot cell's index, `c < 17`. -/
theorem finOfNat17_price_le {a : ℕ} (ha : a < 17) : Fin.ofNat.c3.price a ≤ 100 := by
  have := op_le_word (o := .modulo) (a := a) (b := 17) (by omega) (by native_decide)
  rw [Fin.ofNat.c3.price_eq]
  kit_omega [run_atoms]

/-- Under `val`, the value slots' stage: eight slot limbs (each cell read twice), five lanes
tested, five set. -/
theorem keccakInValD_price_le (cells : Fin 17 → E) {pcells : Fin 17 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) (s : KeccakState) :
    keccakInValD.c0.price cells pcells s ≤ 16 * P + 110000 := by
  have := hp 13; have := hp 14; have := hp 15; have := hp 16
  have := finOfNat17_price_le (a := 13) (by native_decide)
  have := finOfNat17_price_le (a := 14) (by native_decide)
  have := finOfNat17_price_le (a := 15) (by native_decide)
  have := finOfNat17_price_le (a := 16) (by native_decide)
  rw [keccakInValD.c0.price_eq]
  bound_by [vectorSet_price_le]
  split_ifs <;> kit_omega [run_atoms]

/-- A branch's price is at most its taken side's. -/
theorem ite_zero_le (p : Prop) [Decidable p] (a : ℕ) : (if p then a else 0) ≤ a := by
  split <;> omega

/-- The cells' limbs `2` zero: a test a cell. -/
theorem limbTwoZeroD_price_le (cells : Fin 17 → E) {pcells : Fin 17 → ℕ} {P : ℕ}
    (hp : ∀ c, pcells c ≤ P) : ∀ cs : List (Fin 17),
      limbTwoZeroD.c0.price cells pcells cs ≤ cs.length * (P + 400) + 100
  | [] => by rw [limbTwoZeroD.c0.price_eq]; simp only [List.length_nil]; kit_omega [run_atoms]
  | c :: cs => by
    have ih := limbTwoZeroD_price_le cells hp cs
    have := hp c
    rw [limbTwoZeroD.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    split_ifs <;> kit_omega [run_atoms]

/-- **A `KECCAK`'s input**: the cells' limbs `2` tested, the state cells' state, then the value
slots' stage under `val`, their zero check without it. -/
theorem keccakInputD_price_le (f : KeccakFlags) (cells : Fin 17 → E) {pcells : Fin 17 → ℕ}
    {P : ℕ} (hp : ∀ c, pcells c ≤ P) (cs : List (Fin 17)) (hcs : cs.length ≤ 17) :
    keccakInputD.c0.price f cells pcells cs ≤ 120 * P + 300000 := by
  have := hp 13; have := hp 14; have := hp 15; have := hp 16
  have := finOfNat17_price_le (a := 13) (by native_decide)
  have := finOfNat17_price_le (a := 14) (by native_decide)
  have := finOfNat17_price_le (a := 15) (by native_decide)
  have := finOfNat17_price_le (a := 16) (by native_decide)
  have hz := limbTwoZeroD_price_le cells hp cs
  have := Nat.mul_le_mul_right (P + 400) hcs
  have hw : ∀ c, keccakInputD.c0.lam0.price cells pcells c + capture 1 ≤ P + 300 :=
    fun c ↦ by
      have := hp (c.castLE (by native_decide))
      rw [keccakInputD.c0.lam0.price_eq]
      kit_omega [run_atoms]
  have := stateOfCells_price_le (fun c ↦ cells (c.castLE (by native_decide))) hw f.odd
  rw [keccakInputD.c0.price_eq]
  by_cases hz : limbTwoZeroD cells cs = true
  · rw [ite_eq_left hz]
    by_cases hv : f.val = true
    · rw [ite_eq_left hv]
      have := keccakInValD_price_le cells hp
        (stateOfCellsD (fun c ↦ cells (Fin.castLE (by native_decide) c)) f.odd)
      kit_omega [run_atoms]
    · rw [ite_eq_right hv]
      repeat' grw [ite_zero_le]
      repeat' grw [hp]
      simp only [Fin.ofNat.c3.price_eq] at *
      bound_ops
      kit_omega [run_atoms]
  · rw [ite_eq_right hz]
    kit_omega [run_atoms]

/-! ### The output -/

/-- `cellLanes odd c`, `c < 13`. -/
theorem cellLanes_price_le (odd : Bool) {c : ℕ} (hc : c < 13) :
    cellLanes.c0.price odd c ≤ 500 := by
  have := op_lt_le_word (a := c) (b := 9) (by native_decide)
  have := op_lt_le_word (a := c) (b := 1) (by native_decide)
  have := op_le_word (o := .multiply) (a := 2) (b := c) (by native_decide) (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := 2 * c) (b := 1) (by omega) (by native_decide)
  have := op_le_word (o := .equal) (a := c) (b := 8) (by omega) (by native_decide)
  have := op_le_word (o := .add) (a := 2 * c) (b := 1) (by omega) (by native_decide)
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

/-- **The first `count` cells written** at the cells `cs`: each cell's test, address, read and
two lanes. -/
theorem stateAgreeD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp oout : K) (s : KeccakState) (outOdd : Bool)
    {count : ℕ} (hn : count ≤ 13) :
    ∀ cs : List (Fin 13), stateAgreeD.c0.price d κ mem fp oout s outOdd count cs ≤
      cs.length * 7200 + 100
  | [] => by rw [stateAgreeD.c0.price_eq]; simp only [List.length_nil]; kit_omega [run_atoms]
  | c :: cs => by
    have ih := stateAgreeD_price_le hB hd hκ mem fp oout s outOdd hn cs
    have := powSq_price_le g 4 c.val (by omega) (by omega)
    have := readD_price_le hB hd hκ mem (fp * (g ^ c.val * oout))
    have := cellsOfState_price_le s outOdd c
    have := eqSomeB_price_le (readD d κ mem (fp * (g ^ c.val * oout))) (cellsOfState s outOdd c)
    have := op_g_le
    have := op_lt_le_word (a := c.val) (b := count) (by omega)
    have : call 8 = 117 := rfl
    rw [stateAgreeD.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    split_ifs <;> kit_omega [run_atoms]

/-- The output's value, written inline by `keccakOutD`: three lanes' bytes, twenty of them. -/
theorem outputValue_price_le (s : KeccakState) :
    List.range.loop.c0.price 3 [] +
      List.map.c0.price (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
        (fun l ↦ keccakOutD.c0.lam0.price s l + capture 1) (List.range 3) +
      List.flatten.c0.price (List.map (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
        (List.range 3)) +
      List.take.c0.price keccakValueBytes
        (List.flatMap (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
          (List.range 3)) ≤ 50000 := by
  have hm := map_le (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
    (fun l ↦ keccakOutD.c0.lam0.price s l + capture 1) (c := 8000) (List.range 3)
    fun l _ ↦ add_capture_le (by
      have := wordBytes_price_le (Keccak.lane s l)
      rw [keccakOutD.c0.lam0.price_eq]; kit_omega [run_atoms])
  have := rangeLoop_le 3 [] (by norm_num)
  have := flatten_le (List.map (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
    (List.range 3))
  have hv : keccakValueBytes = 20 := rfl
  have := take_le keccakValueBytes (List.flatMap
    (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l)) (List.range 3))
    (by rw [hv]; norm_num)
  have : (List.map (fun l ↦ LeanVM.Protocol.KeccakHash.wordBytes (Keccak.lane s l))
      (List.range 3)).flatten.length = 24 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes, List.length_flatten, Function.comp_def,
      List.map_const']
  simp only [List.length_range, List.length_map, this, hv, loop] at *
  kit_omega [run_atoms]

theorem placedCells_le (c : Fin 8) : placedCells c ≤ 3 := by
  unfold placedCells placedCellsAt keccakValueBytes
  have := c.isLt
  omega

theorem placedCells_price_le (c : Fin 8) : placedCells.c0.price c ≤ 1000 := by
  have hv : keccakValueBytes = 20 := rfl
  have := c.isLt
  have := op_le_word (o := .multiply) (a := 2) (b := c.val) (by native_decide) (by omega)
  have := op_le_word (o := .add) (a := 2 * c.val) (b := 20) (by omega) (by native_decide)
  have := op_le_word (o := .add) (a := 2 * c.val + 20) (b := 15) (by omega) (by native_decide)
  have := op_le_word (o := .divide) (a := 2 * c.val + 20 + 15) (b := 16) (by omega) (by native_decide)
  rw [placedCells.c0.price_eq, placedCellsAt.c0.price_eq]
  simp only [hv]
  kit_omega [run_atoms]

/-- A placed write's bytes: each cell's low limbs' bytes, a drop, twenty taken, at most three
cells. -/
theorem placedBytes_price_le (c : Fin 8) (cells : List E) (hn : cells.length ≤ 3) :
    placedBytes.c0.price c cells ≤ 125000 := by
  have hk : ∀ x : K, x.toBytes.length = 8 := fun x ↦ by
    simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have hv : keccakValueBytes = 20 := rfl
  have hc := c.isLt
  have hm := map_le (fun x : E ↦ (x.limb 0).toBytes ++ (x.limb 1).toBytes)
    (fun x ↦ placedBytes.c0.lam0.price x + capture 0) (c := 20000) cells
    fun x _ ↦ add_capture_le (by
      have := wordBytes_price_le (x.limb 0).lane
      have := wordBytes_price_le (x.limb 1).lane
      have := append_le (x.limb 1).toBytes (x.limb 0).toBytes
      rw [placedBytes.c0.lam0.price_eq]
      simp only [hk, loop] at *
      kit_omega [run_atoms])
  have hlen : ∀ l : List E,
      (l.map fun x : E ↦ (x.limb 0).toBytes ++ (x.limb 1).toBytes).flatten.length =
        16 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, hk, ih, List.length_cons]
      omega
  have hf := flatten_le (cells.map fun x : E ↦ (x.limb 0).toBytes ++ (x.limb 1).toBytes)
  rw [hlen, List.length_map] at hf
  have := drop_le (2 * c.val)
    (List.flatMap (fun x : E ↦ (x.limb 0).toBytes ++ (x.limb 1).toBytes) cells) (by omega)
  have := take_le keccakValueBytes
    (List.drop (2 * c.val)
      (List.flatMap (fun x : E ↦ (x.limb 0).toBytes ++ (x.limb 1).toBytes) cells))
    (by rw [hv]; norm_num)
  have := loop_mono (n := 2 * c.val) (n' := 14) (c := 0) (c' := 0) (by omega) le_rfl
  have := loop_mono (n := cells.length) (n' := 3) (c := 20000) (c' := 20000) hn le_rfl
  have := loop_mono (n := 16 * cells.length) (n' := 48) (c := 0) (c' := 0) (by omega) le_rfl
  have := loop_mono (n := cells.length) (n' := 3) (c := stop) (c' := stop) hn le_rfl
  have := op_le_word (o := .multiply) (a := 2) (b := c.val) (by native_decide) (by omega)
  rw [placedBytes.c0.price_eq]
  simp only [hv, loop] at *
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

theorem length_placedBytes (c : Fin 8) (cells : List E) : (placedBytes c cells).length ≤ 20 :=
  (List.length_take_le _ _).trans (le_of_eq rfl)

theorem readFromD_length {d : Dict} {κ : ℕ} {mem : Vector E (2 ^ κ)} {fp oout : K} :
    ∀ n i (l : List E), readFromD d κ mem fp oout i n = some l → l.length = n
  | 0, i, l, h => by
    simp only [readFromD, Option.some.injEq] at h
    subst h; rfl
  | n + 1, i, l, h => by
    rcases h1 : readD d κ mem (fp * (g ^ i * oout)) with _ | a <;>
      rcases h2 : readFromD d κ mem fp oout (i + 1) n with _ | l' <;>
      simp only [readFromD, h1, h2, Option.some.injEq, reduceCtorEq] at h
    subst h
    simp [readFromD_length n (i + 1) l' h2]

/-- The cells `limbTwoZeroL` tests. -/
theorem limbTwoZeroL_price_le : ∀ xs : List E,
    limbTwoZeroL.c0.price xs ≤ xs.length * 300 + 200
  | [] => by rw [limbTwoZeroL.c0.price_eq]; simp only [List.length_nil]; kit_omega [run_atoms]
  | x :: xs => by
    have ih := limbTwoZeroL_price_le xs
    rw [limbTwoZeroL.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    split_ifs <;> kit_omega [run_atoms]

/-- The `n` cells read from `i`, at most three. -/
theorem readFromD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp oout : K) :
    ∀ n i : ℕ, i + n ≤ 3 → readFromD.c0.price d κ mem fp oout i n ≤ n * 4000 + 200
  | 0, i, _ => by
    rw [readFromD.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by native_decide)
    simp only [Nat.rec_zero, Nat.zero_mul]
    kit_omega [run_atoms]
  | n + 1, i, hi => by
    have ih := readFromD_price_le hB hd hκ mem fp oout n (i + 1) (by omega)
    have := powSq_price_le g 2 i (by omega) (by omega)
    have := readD_price_le hB hd hκ mem (fp * (g ^ i * oout))
    have := op_g_le
    have := op_le_word (o := .equal) (a := n + 1) (b := 0) (by omega) (by native_decide)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by native_decide)
    have := op_le_word (o := .bitwiseAnd) (a := 2) (b := 18446744073709551615) (by native_decide)
      (by native_decide)
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by native_decide)
    rw [readFromD.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    cases readD d κ mem (fp * (g ^ i * oout)) <;>
      cases readFromD d κ mem fp oout (i + 1) n <;> dsimp only <;> kit_omega [run_atoms]

/-- The number of cells written. -/
theorem written_price_le (f : KeccakFlagBits) :
    LeanVM.Ram.Auto.LeanVM.Semantics.KeccakFlagBits.written.c0.price f ≤ 1200 := by
  rw [LeanVM.Ram.Auto.LeanVM.Semantics.KeccakFlagBits.written.c0.price_eq]
  rcases f.place with _ | c
  · dsimp only
    split_ifs <;> kit_omega [run_atoms]
  · have := placedCells_price_le c
    dsimp only
    kit_omega [run_atoms]

theorem written_le (f : KeccakFlagBits) : f.written ≤ 13 := by
  unfold KeccakFlagBits.written
  rcases f.place with _ | c
  · show (if f.two = true then 2 else 13) ≤ 13
    split_ifs <;> omega
  · show placedCells c ≤ 13
    have := placedCells_le c
    omega

/-- **A `KECCAK` step's output check**: a placed write's bytes, or the output's first `written`
cells. -/
theorem keccakOutD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp oout : K) (f : KeccakFlags) (s : KeccakState) :
    keccakOutD.c0.price d KConsts.std κ mem fp oout f s ≤ 210000 := by
  have := stateAgreeD_price_le hB hd hκ mem fp oout s f.outOdd (written_le f.toKeccakFlagBits)
    (List.finRange 13)
  have := written_price_le f.toKeccakFlagBits
  have := outputValue_price_le s
  have := op_g_le
  have : call 8 = 117 := rfl
  simp only [List.length_finRange] at *
  rw [keccakOutD.c0.price_eq, show KConsts.std.outs = List.finRange 13 from rfl]
  rcases f.place with _ | c <;> dsimp only
  · kit_omega [run_atoms]
  · have hpc := placedCells_le c
    have := placedCells_price_le c
    have := readFromD_price_le hB hd hκ mem fp oout (placedCells c) 0 (by omega)
    rcases hr : readFromD d κ mem fp oout 0 (placedCells c) with _ | cells
    · rw [hr] at *; dsimp only; kit_omega [run_atoms]
    · have hl := readFromD_length (placedCells c) 0 cells hr
      have := limbTwoZeroL_price_le cells
      have := placedBytes_price_le c cells (by omega)
      have := listBeq_price_le (placedBytes c cells) (outputValue s)
      have := length_placedBytes c cells
      dsimp only
      split_ifs <;> kit_omega [run_atoms]

/-! ### The step -/

/-- `derefSource mode r v`. -/
theorem derefSource_price_le (mode : DerefMode) (r : Registers K) (v : E) :
    derefSource.c0.price mode r v ≤ 1800 := by
  have := powSq_price_le g 2 2 (by native_decide) (by native_decide)
  have := op_g_le
  rw [derefSource.c0.price_eq]
  cases mode <;> dsimp only <;> kit_omega [run_atoms]

/-- A `KECCAK` step: its cells read, its input, Keccak-f, its output checked. -/
theorem execKeccak_parts_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (r : Registers K)
    (om : Fin 4 → K) (otail ob8 ocap oout : K) (ox : Fin 2 → K) (flags : KeccakFlags)
    (cells : Fin 17 → E) (s : KeccakState) :
    readCellsD.c0.price d κ mem r.fp (keccakInputCellOffset om otail ob8 ocap ox)
          (fun c ↦ execDC.lam0.price om otail ob8 ocap ox c + capture 5) KConsts.std.cells ≤
        320000 ∧
      keccakInputD.c0.price flags cells (fun a ↦ execDC.lam1.price cells a + capture 1)
          KConsts.std.cells ≤ 320000 ∧
      keccakFDC.price KConsts.std.pi KConsts.std.rho KConsts.std.rc s ≤ 1929174 ∧
      keccakOutD.c0.price d KConsts.std κ mem r.fp oout flags
          (keccakFD KConsts.std.pi KConsts.std.rho KConsts.std.rc s) ≤ 210000 := by
  refine ⟨?_, ?_, ?_, keccakOutD_price_le hB hd hκ mem r.fp oout flags _⟩
  · have h := readCellsD_price_le hB hd hκ mem r.fp (keccakInputCellOffset om otail ob8 ocap ox)
      (poffset := fun c ↦ execDC.lam0.price om otail ob8 ocap ox c + capture 5) (P := 3900)
      (fun c ↦ by
        have := cellOffset_price_le om otail ob8 ocap ox
          (pom := fun a ↦ execDC.lam0.lam0.price om a + capture 1)
          (pox := fun a ↦ execDC.lam0.lam1.price ox a + capture 1)
          (fun i ↦ by simp only [execDC.lam0.lam0.price_eq]; kit_omega [run_atoms])
          (fun i ↦ by simp only [execDC.lam0.lam1.price_eq]; kit_omega [run_atoms]) c
        simp only [execDC.lam0.price_eq]; kit_omega [run_atoms]) (List.finRange 17)
    simp only [List.length_finRange] at h
    exact h.trans (by norm_num)
  · have h := keccakInputD_price_le flags cells
      (pcells := fun a ↦ execDC.lam1.price cells a + capture 1) (P := 100) (fun a ↦ by
        simp only [execDC.lam1.price_eq]; kit_omega [run_atoms]) KConsts.std.cells
      (by simp [show KConsts.std.cells = List.finRange 17 from rfl])
    exact h.trans (by norm_num)
  · have h := keccakFD_price_le_rounds piTable rotsBelow_rhoTable LeanVM.Parameters.keccakRC s
    rwa [show LeanVM.Parameters.keccakRC.length = 24 from rfl] at h

/-- An instruction's execution, `KECCAK` the dearest: Keccak-f and its cells. -/
theorem execD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (r : Registers K)
    (i : LeanIsaInstruction) : execDC.price d KConsts.std κ mem r i ≤ 2790000 := by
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
  | keccak om otail ob8 ocap oout ox flags =>
    have := op_g_le
    have : fields 7 = 84 := rfl
    have : call 8 = 117 := rfl
    dsimp only
    cases_opts
    · obtain ⟨h1, -⟩ := execKeccak_parts_le hB hd hκ mem r om otail ob8 ocap oout ox flags
        (fun _ ↦ 0) 0
      kit_omega [run_atoms]
    · rename_i cells
      obtain ⟨h1, h2, -⟩ := execKeccak_parts_le hB hd hκ mem r om otail ob8 ocap oout ox flags
        cells 0
      kit_omega [run_atoms]
    · rename_i cells s
      obtain ⟨h1, h2, h3, h4⟩ := execKeccak_parts_le hB hd hκ mem r om otail ob8 ocap oout ox
        flags cells s
      split_ifs <;> kit_omega [run_atoms]

/-- A step: the instruction's index from table `tagCode`, its execution. -/
theorem stepD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
    (prog : LeanIsaProgram) (mem : Vector E (2 ^ κ)) (r : Registers K) :
    stepD.c0.price d KConsts.std prog κ mem r ≤ 2791398 := by
  have hℓ : prog.logSize < 64 := by have := prog.logSize_le; unfold maxLogBytecode at this; omega
  have := gLogD_price_le (by native_decide) hC hc hℓ r.pc
  rw [stepD.c0.price_eq]
  cases_opts
  · kit_omega [run_atoms]
  · rename_i i
    have := execD_price_le hB hd hκ mem r (prog.instructions i)
    kit_omega [run_atoms]

/-- A round of the halting loop. -/
def loopRoundC : ℕ := 2791981

/-- The halting loop, `fuel` steps from step `n`. -/
theorem haltLoopD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
    (prog : LeanIsaProgram) (mem : Vector E (2 ^ κ)) (fin : Registers K) :
    ∀ (fuel n : ℕ) (r : Registers K), n + fuel < 2 ^ 64 →
      haltLoopDC.price d KConsts.std prog κ mem fin fuel n r ≤ fuel * loopRoundC + 275
  | 0, n, r, _ => by
    have := op_eq0_le_word (a := 0) (by native_decide)
    rw [haltLoopDC.price_eq]
    simp only [Nat.rec_zero]
    split_ifs <;> kit_omega [run_atoms]
  | fuel + 1, n, r, hn => by
    have := op_eq0_le_word (a := fuel + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := fuel + 1) (b := 1) (by omega) (by native_decide)
    have := op_le_word (o := .add) (a := n) (b := 1) (by omega) (by native_decide)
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
    memoryImageLite.c0.price lay q a ≤ 4500 := by
  have ha : a.val < 2 ^ 30 := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hs.memory)
  have := hs.index LeanVM.Protocol.Verifier.memory0
  have := hs.index LeanVM.Protocol.Verifier.memory1
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by native_decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by native_decide) none
  have := hs.index LeanVM.Protocol.Verifier.memory2
  have h2 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory2) (by native_decide) none
  rw [memoryImageLite.c0.price_eq]
  bound_ops
  simp only [nth_eq, LeanVM.Protocol.Verifier.memory0, LeanVM.Protocol.Verifier.memory1,
    LeanVM.Protocol.Verifier.memory2] at *
  cases_opts <;> kit_omega [run_atoms]

/-- The public input's words. -/
theorem word01_price_le (p : PublicInput) :
    PublicInput.word0.c0.price p ≤ 400 ∧ PublicInput.word1.c0.price p ≤ 400 := by
  rw [PublicInput.word0.c0.price_eq, PublicInput.word1.c0.price_eq]
  simp only [Fin.ofNat.c0.price_eq]
  bound_ops
  constructor <;> kit_omega [run_atoms]

/-- The boundary's check: the memory's size, its first two words. -/
theorem boundary_price_le {lay : LayoutLite} (hs : RunShape lay) (input : PublicInput) {μ : ℕ}
    (q : Vector K (2 ^ μ)) : boundaryOfStack.c0.price input lay q ≤ 32000 := by
  have := hs.memory
  have := word01_price_le input
  have h1 : op .lessThan lay.logMemory minLogMem ≤ word := op_lt_le_word (by native_decide)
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
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by native_decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by native_decide) none
  have := hs.index LeanVM.Protocol.Verifier.memory2
  have h2 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory2) (by native_decide) none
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

/-- **The run within the model's closed form** (`candidateM_le`): `runStepM` per step of the cap,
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
  have k₁ : Keeps [tagMem] d d₁ := keeps_powTableD (by native_decide) _ _ _ _
  have k₂ : Keeps [tagCode] d₁ d₂ := keeps_powTableD (by native_decide) _ _ _ _
  have hd₁ := TableBelow.powTable (t := tagMem) (by native_decide) (2 ^ lay.logMemory) d 0 1 0
    (TableBelow.of_fresh hm)
  have hc₁ := TableBelow.of_keeps k₁ (t := tagCode) (by native_decide) (by native_decide)
    (TableBelow.of_fresh hc)
  have hd₂ := TableBelow.of_keeps k₂ (t := tagMem) (by native_decide) (by native_decide) hd₁
  have hc₂ := TableBelow.powTable (t := tagCode) (by native_decide) (2 ^ prog.logSize) d₁ 0 1 0 hc₁
  have := powTableD_price_le (t := tagMem) (by native_decide) (2 ^ lay.logMemory) d 0 1 (by omega)
  have := powTableD_price_le (t := tagCode) (by native_decide) (2 ^ prog.logSize) d₁ 0 1 (by omega)
  have := haltLoopD_price_le (B := max 0 (0 + 2 ^ lay.logMemory))
    (C := max 0 (0 + 2 ^ prog.logSize)) (by omega) hd₂ (by omega) (by omega) hc₂ prog
    (memoryVec lay q) (Registers.final prog) (stepCapLite lay) 0 Registers.initial (by omega)
  have := memoryVec_price_le hs q
  have := pcFinal_price_le prog
  have := stepCap_price_le hs
  have := boundary_price_le hs input q
  have := op_shl_one_le_word (k := lay.logMemory) (by omega)
  have := op_shl_one_le_word (k := prog.logSize) (by omega)
  have := op_lt_le_word (a := lay.logMemory) (b := 64) (by native_decide)
  have : gPlacement = 2 ^ 17 := rfl
  have : call 8 = 117 := rfl
  simp only [e₂, e₃, e₄, e₅, tableEntryC, loopRoundC] at *
  split_ifs <;> cases_opts <;> kit_omega [run_atoms]

/-- **The run in the stack's size**: with the step cap, the memory and the program within the
stack, within `2795000` per stack word. -/
theorem candidateD_price_le_stack {lay : LayoutLite} (hs : RunShape lay) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (prog : LeanIsaProgram)
    (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) (hS : stepCapLite lay ≤ 2 ^ lay.stackLog)
    (hκ : lay.logMemory ≤ lay.stackLog) (hℓ : prog.logSize ≤ lay.stackLog) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 2795000 + 666479 := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := runner_eq
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by omega) hκ
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by omega) hℓ
  have h := candidateD_price_le hs hm hc prog input q
  rw [e₂, e₃, e₄, e₅] at h
  have : stepCapLite lay * 2791981 ≤ 2 ^ lay.stackLog * 2791981 := Nat.mul_le_mul_right _ hS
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
/-- **The run after the sizes' check**, from empty address tables: within `2795000` per stack
word. -/
theorem candidateD_price_le_of_decSizesL {prog : LeanIsaProgram}
    {h : List LeanVM.Protocol.EndToEnd.Sound.EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL (bytecodeWordsF prog) h = some (lay, ρ)) {d : Dict} (hm : Fresh d tagMem)
    (hc : Fresh d tagCode) (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 2795000 + 666479 :=
  have ⟨hs, hS, hκ, hℓ, _⟩ := runShape_of_decSizesL hd
  candidateD_price_le_stack hs hm hc prog input q hS hκ hℓ

end

end LeanVM.Ram.Price.Ext
