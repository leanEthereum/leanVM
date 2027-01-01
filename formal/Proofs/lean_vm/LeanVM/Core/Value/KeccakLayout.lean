/-
  LeanVM.Core.Value.KeccakLayout

  The bytes of `16`-byte cells, the lanes of the twelve cells of a state in layout `0` and `1`, and one
  `KECCAK` in either as the absorption of a block of message cells XORed into a previous output.
-/

module

public import LeanVM.Core.Value.KeccakWords
public import LeanVM.Parameters.Field
import LeanVM.Core.Value.KeccakEval
import LeanVM.Core.Value.Tower
import LeanVM.Facts.Lanes
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The cells of a Keccak state

A cell is a word that holds sixteen bytes, its limb `0` then its limb `1` (`cellBytes`; the Rust's `bytes_word`),
its limb `2` zero: words `0` to `8` of layouts `0` and `1` (`cellLayout`) but one, which holds eight bytes (`halfCell`),
word `8` of layout `0` and word `0` of layout `1`. Words `9` to `11`, lanes `17` to `24`, hold three lanes each but the
last, two, and pass from a block to the next unchanged. Lane `l` of a state is limb `laneLimbIdx odd l` of cell
`laneCellIdx odd l` (`stateOfCells`, `cellsOfState`, `cellLanes`).

The guest reads block `k` of a message from its cell `17k/2` in the layout of `k`'s parity: a block of `136` bytes is
`8.5` cells, so an even block ends with the low half of a cell (`lowHalf`), and the odd block after it starts with the
high half of the same cell (`highHalf`), two words of eight bytes the guest splits the cell into (`split_cell`). The
nine words of a block are `blockWord` of its nine cells. XORing them into the previous output, which `KECCAK` wrote in
that same layout, XORs the block's seventeen lanes into the rate (`stateOfCells_xor`), and the instruction is
`absorbBlock` (`keccak_block`).

* `leLane_cellsBytes`: lane `l` of the bytes of cells is limb `l % 2` of cell `l / 2`;
* `heldState_cells`, `stateWord_cells`: the two layouts' instances of the words of any layout
  (`KeccakWords.lean`);
* `keccak_block`: a `KECCAK` whose inputs are a state's cells plus a block's is `absorbBlock`;
* `keccakInput_cells`: a `KECCAK`'s input in either layout, the state its twelve cells hold.
-/

namespace LeanVM.Core.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.KeccakEval

@[expose] public section

/-! ## Bytes of cells -/

/-- The sixteen bytes a cell holds: its limb `0`, then its limb `1`, little-endian
(`bytes_word`, `crates/aggregation/src/cells.rs`). -/
def cellBytes (c : E) : List UInt8 := K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)

/-- The bytes of a run of cells, in order. -/
def cellsBytes (cs : List E) : List UInt8 := cs.flatMap cellBytes

@[simp] theorem length_wordBytes (w : UInt64) : (wordBytes w).length = 8 := by
  simp [wordBytes]

@[simp] theorem length_cellBytes (c : E) : (cellBytes c).length = 16 := by
  simp [cellBytes, K.toBytes]

@[simp] theorem cellsBytes_nil : cellsBytes [] = [] := rfl

theorem cellsBytes_cons (c : E) (cs : List E) :
    cellsBytes (c :: cs) = cellBytes c ++ cellsBytes cs := rfl

@[simp] theorem length_cellsBytes (cs : List E) : (cellsBytes cs).length = 16 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [cellsBytes_cons, List.length_append, ih, length_cellBytes]; simp; ring

theorem cellsBytes_append (cs ds : List E) :
    cellsBytes (cs ++ ds) = cellsBytes cs ++ cellsBytes ds := by
  simp [cellsBytes]

theorem cellsBytes_drop (cs : List E) (m : ℕ) :
    cellsBytes (cs.drop m) = (cellsBytes cs).drop (16 * m) := by
  induction cs generalizing m with
  | nil => simp
  | cons c cs ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.drop_succ_cons, ih, cellsBytes_cons, show 16 * (m + 1) = 16 + 16 * m by ring,
        ← List.drop_drop, List.drop_left' (length_cellBytes c)]

/-- The bytes of zero cells are zero. -/
theorem cellsBytes_replicate_zero (n : ℕ) :
    cellsBytes (List.replicate n 0) = List.replicate (16 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, cellsBytes_cons, ih, show 16 * (n + 1) = 16 + 16 * n by ring,
      List.replicate_add, cellBytes, limb_zero, limb_zero]
    rfl

/-! ## Lanes of bytes -/

/-- A lane past the first reads the bytes past the first eight. -/
theorem leLane_succ (bs : List UInt8) (l : ℕ) : littleEndianLane bs (l + 1) = littleEndianLane
    (bs.drop 8) l := by
  unfold littleEndianLane
  congr 1
  funext acc k
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 8 * (l + 1) + k = 8 + (8 * l + k) by ring]

theorem leLane_nil (l : ℕ) : littleEndianLane [] l = 0 := by
  simp [littleEndianLane]

/-- **Lane `l` of the bytes of cells** is limb `l % 2` of cell `l / 2` (zero past the end). -/
theorem leLane_cellsBytes (cs : List E) (l : ℕ) :
    littleEndianLane (cellsBytes cs) l = ((cs.getD (l / 2) 0).limb ⟨l % 2, by omega⟩).lane := by
  rw [littleEndianLane_eq_drop, show 8 * l = 16 * (l / 2) + 8 * (l % 2) by omega, ← List.drop_drop,
    ← cellsBytes_drop]
  rw [List.getD_eq_getElem?_getD, show cs[l / 2]? = (cs.drop (l / 2))[0]? by simp]
  generalize cs.drop (l / 2) = ds
  rcases ds with _ | ⟨d, ds⟩
  · simp only [cellsBytes_nil, List.drop_nil, leLane_nil, List.getElem?_nil, Option.getD_none]
    rw [limb_zero]; rfl
  · rcases Nat.mod_two_eq_zero_or_one l with h | h <;>
      simp only [h, cellsBytes_cons, cellBytes, K.toBytes, List.append_assoc, Nat.mul_zero,
        List.drop_zero, Nat.mul_one, littleEndianLane_wordBytes_append, List.getElem?_cons_zero,
        Option.getD_some, List.drop_left' (length_wordBytes _)]
    · rfl
    · rfl

/-! ## Lanes in the two layouts -/

/-- The layout of `16`-byte cells that the blocks of one parity take: layout `0` for even blocks, `1` for odd ones. -/
def cellLayout (odd : Bool) : KeccakInputLayout := if odd then 1 else 0

/-- The row of both tables that `cellLayout odd` is. -/
def cellRow (odd : Bool) : Fin 7 := if odd then 1 else 0

/-- The output layout that writes a state as `cellLayout odd` reads it. -/
def cellOutput (odd : Bool) : KeccakOutputLayout := .asInput (cellRow odd)

theorem cellLayout_eq (odd : Bool) : cellLayout odd = (cellRow odd).castSucc := by cases odd <;> rfl

@[simp] theorem words_cellOutput (odd : Bool) : (cellOutput odd).words = 12 := KeccakOutputLayout.words_asInput _

/-- The cell holding lane `l` in `cellLayout odd`. -/
def laneCellIdx (odd : Bool) (l : ℕ) : ℕ :=
  if 17 ≤ l then 9 + (l - 17) / 3 else if odd then (l + 1) / 2 else l / 2

/-- The limb of `laneCellIdx odd l` holding lane `l`. -/
def laneLimbIdx (odd : Bool) (l : ℕ) : ℕ :=
  if 17 ≤ l then (l - 17) % 3 else if odd then (if l = 0 then 0 else (l + 1) % 2) else l % 2

theorem laneCellIdx_lt (odd : Bool) {l : ℕ} (hl : l < 25) : laneCellIdx odd l < 12 := by
  unfold laneCellIdx; split_ifs <;> omega

theorem laneLimbIdx_lt (odd : Bool) (l : ℕ) : laneLimbIdx odd l < 3 := by
  unfold laneLimbIdx; split_ifs <;> omega

/-- The cell holding lane `l < 25`. -/
def laneCell (odd : Bool) (l : Fin 25) : Fin 12 := ⟨laneCellIdx odd l, laneCellIdx_lt odd l.isLt⟩

/-- The limb holding lane `l`. -/
def laneLimb (odd : Bool) (l : ℕ) : Fin 3 := ⟨laneLimbIdx odd l, laneLimbIdx_lt odd l⟩

/-- The state twelve cells hold in `cellLayout odd`. -/
def stateOfCells (cells : Fin 12 → E) (odd : Bool) : KeccakState :=
  Vector.ofFn fun l ↦ ((cells (laneCell odd l)).limb (laneLimb odd l)).lane

/-- The lanes cell `c` holds in its three limbs, in `cellLayout odd`; `none` marks a limb that holds no byte. -/
def cellLanes (odd : Bool) (c : ℕ) : Option ℕ × Option ℕ × Option ℕ :=
  if 9 ≤ c then (some (3 * c - 10), some (3 * c - 9), if c = 11 then none else some (3 * c - 8))
  else if odd then (if c = 0 then (some 0, none, none) else (some (2 * c - 1), some (2 * c), none))
  else if c = 8 then (some 16, none, none)
  else (some (2 * c), some (2 * c + 1), none)

/-- The twelve cells holding a state in `cellLayout odd`. -/
def cellsOfState (S : KeccakState) (odd : Bool) (c : Fin 12) : E :=
  let limb := fun (l : Option ℕ) ↦ match l with
    | some l => K.ofLane (Keccak.lane S l)
    | none => 0
  E.ofLimbs (limb (cellLanes odd c).1) (limb (cellLanes odd c).2.1) (limb (cellLanes odd c).2.2)

/-- `lane_stateOfCells` on a numeral. -/
theorem lane_stateOfCells_nat (cells : Fin 12 → E) (odd : Bool) (l : ℕ) (hl : l < 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells ⟨laneCellIdx odd l, laneCellIdx_lt odd hl⟩).limb (laneLimb odd l)).lane := by
  have e := lane_fin (stateOfCells cells odd) ⟨l, hl⟩
  simp only [Fin.getElem_fin, stateOfCells, Vector.getElem_ofFn] at e
  exact e

/-- **Where the cells hold each lane**: lane `l` of the state twelve cells hold is limb
`laneLimb odd l` of cell `laneCell odd l`. -/
theorem lane_stateOfCells (cells : Fin 12 → E) (odd : Bool) (l : Fin 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells (laneCell odd l)).limb (laneLimb odd l)).lane :=
  lane_stateOfCells_nat cells odd l l.isLt

/-- The cells `KECCAK` writes hold lane `l` where `lane_stateOfCells` reads it. -/
theorem limb_cellsOfState (S : KeccakState) (odd : Bool) (l : Fin 25) :
    (cellsOfState S odd (laneCell odd l)).limb (laneLimb odd l) = K.ofLane (Keccak.lane S l) := by
  cases odd <;> fin_cases l <;> rfl

theorem laneCellIdx_lt_nine (odd : Bool) {l : ℕ} (hl : l < 17) : laneCellIdx odd l < 9 := by
  unfold laneCellIdx; split_ifs <;> omega

theorem nine_le_laneCellIdx (odd : Bool) {l : ℕ} (hl : 17 ≤ l) : 9 ≤ laneCellIdx odd l := by
  unfold laneCellIdx; split_ifs; omega

/-! ## A block XORed into a state -/

/-- Addition in `K` is `XOR` of the lanes. -/
theorem lane_add (a b : K) : K.lane (a + b) = K.lane a ^^^ K.lane b := rfl

@[simp] theorem lane_ofLane (w : UInt64) : K.lane (K.ofLane w) = w := rfl

@[simp] theorem ofLane_lane (a : K) : K.ofLane (K.lane a) = a := rfl
@[simp] theorem lane_zero : K.lane 0 = 0 := rfl

@[simp] theorem ofLane_zero : K.ofLane 0 = 0 := rfl

/-- The bytes of a block held by the nine cells from its first, in `cellLayout odd`: in layout
`1` the block starts at the first cell's limb `1`. -/
def blockBytes (odd : Bool) (blk : List E) : List UInt8 :=
  if odd then (cellsBytes blk).drop 8 else cellsBytes blk

/-- The word of a cell's first eight bytes. -/
def lowHalf (c : E) : E := E.ofLimbs (c.limb 0) 0 0

/-- The word of a cell's last eight bytes. -/
def highHalf (c : E) : E := E.ofLimbs (c.limb 1) 0 0

/-- A cell's halves hold eight bytes. -/
theorem wordHolds_lowHalf (c : E) : WordHolds 8 (lowHalf c) := by
  rw [WordHolds, lowHalf, E.toBytes, ofLimbs_limb1, ofLimbs_limb2, List.append_assoc,
    List.drop_left' (kBytes_length _)]
  rfl

@[inherit_doc wordHolds_lowHalf]
theorem wordHolds_highHalf (c : E) : WordHolds 8 (highHalf c) := wordHolds_lowHalf (ofK (c.limb 1))

/-- A word that holds eight bytes is its low half. -/
theorem WordHolds.eq_lowHalf {x : E} (hx : WordHolds 8 x) : x = lowHalf x := by
  refine hx.ext (wordHolds_lowHalf x) ?_
  rw [firstBytes, firstBytes, E.toBytes, E.toBytes, List.append_assoc, List.append_assoc,
    List.take_left' (kBytes_length _), List.take_left' (kBytes_length _)]
  rfl

/-- **A cell split into its halves**: two words of eight bytes that sum to the cell, the second times `y`. -/
theorem split_cell {L H c : E} (hL : WordHolds 8 L) (hH : WordHolds 8 H) :
    L + y * H = c ↔ L = lowHalf c ∧ H = highHalf c ∧ c.limb 2 = 0 := by
  have e : L + y * H = E.ofLimbs (L.limb 0) (H.limb 0) 0 := by
    conv_lhs => rw [hL.eq_lowHalf, hH.eq_lowHalf, lowHalf, lowHalf]
    rw [← ofK_eq_ofLimbs, ← ofK_eq_ofLimbs, ofK_add_y_mul_ofK]
  rw [e]
  constructor
  · rintro rfl
    exact ⟨hL.eq_lowHalf, hH.eq_lowHalf, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2]
    exact (eq_ofLimbs_of_limb2 h3).symm

/-- **Word `c < 9` of a block** read from its nine cells `blk` in `cellLayout odd`: the cell, but the half the block
covers of the cell it shares with the next block or the one before. -/
def blockWord (odd : Bool) (blk : List E) (c : ℕ) : E :=
  if odd ∧ c = 0 then highHalf (blk.getD 0 0)
  else if ¬ odd ∧ c = 8 then lowHalf (blk.getD 8 0)
  else blk.getD c 0

/-- Lane `l` of a block is where its words hold it in the block's layout. -/
theorem leLane_blockBytes (odd : Bool) (blk : List E) {l : ℕ} (hl : l < 17) :
    littleEndianLane (blockBytes odd blk) l =
      ((blockWord odd blk (laneCellIdx odd l)).limb (laneLimb odd l)).lane := by
  cases odd
  · simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, leLane_cellsBytes]
    have hc : laneCellIdx false l = l / 2 := by simp [laneCellIdx, show ¬ 17 ≤ l by omega]
    have hi : laneLimb false l = ⟨l % 2, by omega⟩ :=
      Fin.ext (by simp [laneLimb, laneLimbIdx, show ¬ 17 ≤ l by omega])
    rw [hc, hi, blockWord]
    simp only [Bool.false_eq_true, false_and, not_false_eq_true, true_and, ↓reduceIte]
    split
    · obtain rfl : l = 16 := by omega
      rfl
    · rfl
  · simp only [blockBytes, ↓reduceIte, ← leLane_succ, leLane_cellsBytes]
    have hc : laneCellIdx true l = (l + 1) / 2 := by simp [laneCellIdx, show ¬ 17 ≤ l by omega]
    rw [hc, blockWord]
    simp only [true_and, not_true_eq_false, false_and, ↓reduceIte]
    split
    · obtain rfl : l = 0 := by omega
      rfl
    · have hi : laneLimb true l = ⟨(l + 1) % 2, by omega⟩ :=
        Fin.ext (by simp [laneLimb, laneLimbIdx, show ¬ l = 0 by omega, show ¬ 17 ≤ l by omega])
      rw [hi]

/-- **The cells of a state plus a block's nine words hold the state with the block XORed into
its rate**, in the block's layout. -/
theorem stateOfCells_xor {S : KeccakState} {odd : Bool} {blk : List E} {I : Fin 12 → E}
    (hI : ∀ c : Fin 12, I c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0) :
    stateOfCells I odd = xorRate S (blockBytes odd blk) := by
  apply Vector.ext
  intro i hi
  have e := lane_fin (stateOfCells I odd) ⟨i, hi⟩
  simp only [Fin.getElem_fin] at e
  rw [← e, lane_stateOfCells I odd ⟨i, hi⟩, xorRate, Vector.getElem_ofFn, hI, limb_add,
    limb_cellsOfState, lane_add, lane_ofLane]
  by_cases h : i < 17
  · have h9 := laneCellIdx_lt_nine odd h
    simp only [laneCell, h9, ↓reduceIte, h, leLane_blockBytes odd blk h]
  · have h9 := nine_le_laneCellIdx odd (Nat.le_of_not_lt h)
    simp only [laneCell, show ¬ laneCellIdx odd i < 9 by omega, ↓reduceIte, h, limb_zero,
      lane_zero, UInt64.xor_zero]

/-- **One `KECCAK` absorbs a block**: inputs that are the cells of `S` in the block's layout plus
the block's nine words (the capacity cells unchanged) permute to `absorbBlock S (blockBytes odd
blk)`. -/
theorem keccak_block {S : KeccakState} {odd : Bool} {blk : List E} {I : Fin 12 → E}
    (hI : ∀ c : Fin 12, I c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0) :
    keccakF1600 (stateOfCells I odd) = absorbBlock S (blockBytes odd blk) := by
  rw [stateOfCells_xor hI, absorbBlock_eq]

/-- The zero state's cells are zero. -/
theorem cellsOfState_zero (odd : Bool) (c : Fin 12) :
    cellsOfState (Vector.replicate 25 0) odd c = 0 := by
  apply E.ext
  intro i
  rw [limb_zero]
  cases odd <;> fin_cases c <;> fin_cases i <;> rfl

/-! ## A `KECCAK`'s input -/

/-- Every one of a `KECCAK`'s twelve read words has a zero limb `2`, but words `9` and `10`, which hold three lanes. -/
def TopsZero (cells : Fin 12 → E) : Prop := ∀ c : Fin 12, c.val ≠ 9 → c.val ≠ 10 → (cells c).limb 2 = 0

/-- The words of a state that `TopsZero` is about: all but words `9` and `10`. -/
def topWords {α : Type} (ws : List α) : List α := ws.take 9 ++ ws.drop 11

theorem map_topWords {α β : Type} (f : α → β) (ws : List α) : (topWords ws).map f = topWords (ws.map f) := by
  simp [topWords]

/-- **`TopsZero` on a list of twelve words** is a condition on its `topWords`. -/
theorem topsZero_iff_topWords {ws : List E} (hl : ws.length = 12) :
    TopsZero (fun c ↦ ws.getD c.val 0) ↔ ∀ w ∈ topWords ws, w.limb 2 = 0 := by
  match ws, hl with
  | [_, _, _, _, _, _, _, _, _, _, _, _], _ =>
    simp only [topWords, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨fun h ↦ ⟨h 0 ?_ ?_, h 1 ?_ ?_, h 2 ?_ ?_, h 3 ?_ ?_, h 4 ?_ ?_, h 5 ?_ ?_, h 6 ?_ ?_, h 7 ?_ ?_, h 8 ?_ ?_,
      h 11 ?_ ?_⟩, ?_⟩
    any_goals decide
    rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h11⟩ c h9 h10
    fin_cases c <;> first | assumption | exact absurd rfl h9 | exact absurd rfl h10

/-- A state's cells hold at most sixteen bytes where a layout of cells says so. -/
theorem topsZero_cellsOfState (S : KeccakState) (odd : Bool) : TopsZero (cellsOfState S odd) := by
  intro c h9 h10
  cases odd <;> fin_cases c <;> first | rfl | exact absurd rfl h9 | exact absurd rfl h10

/-- The cells of a state that a block is added to have a zero limb `2`. -/
theorem cellsOfState_limb2 (S : KeccakState) (odd : Bool) {c : Fin 12} (hc : c.val < 9) :
    (cellsOfState S odd c).limb 2 = 0 := topsZero_cellsOfState S odd c (by omega) (by omega)

/-- The bytes that twelve cells hold, lane by lane. -/
theorem bytesOfWords_cells (odd : Bool) (cells : Fin 12 → E) :
    bytesOfWords (cellLayout odd) cells = (List.range 25).flatMap fun l ↦
      wordBytes ((cells (Fin.ofNat 12 (laneCellIdx odd l))).limb (laneLimb odd l)).lane := by
  cases odd <;> kernel_rfl

/-- **The state twelve words hold in either layout of cells.** -/
theorem heldState_cells (odd : Bool) (cells : Fin 12 → E) :
    heldState (cellLayout odd) cells = stateOfCells cells odd := by
  apply Vector.ext
  intro i hi
  rw [heldState, stateOfCells, Vector.getElem_ofFn, Vector.getElem_ofFn, bytesOfWords_cells,
    littleEndianLane_flatMap (fun l ↦ ((cells (Fin.ofNat 12 (laneCellIdx odd l))).limb (laneLimb odd l)).lane) hi]
  have : Fin.ofNat 12 (laneCellIdx odd i) = laneCell odd ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt (laneCellIdx_lt odd hi))
  rw [this]

/-- **A state's words in either layout of cells are its cells.** -/
theorem stateWord_cells (odd : Bool) (S : KeccakState) (c : Fin 12) :
    stateWord (cellLayout odd) S c = cellsOfState S odd c := by
  -- Limb `i` of the word that holds `[a, b)`, from lane `l` on: lane `l + i`, or zero past `b`.
  have e : ∀ a b i l : ℕ, a = 8 * l → l + i < 25 → 8 * (l + i) + 8 ≤ b →
      littleEndianLane (((stateBytes S).take b).drop a) i = Keccak.lane S (l + i) := by
    intro a b i l ha hi hb
    rw [← littleEndianLane_stateBytes S hi]
    refine (littleEndianLane_eq_drop _ _).trans ((littleEndianLane_congr fun k hk ↦ ?_).trans
      (littleEndianLane_eq_drop _ _).symm)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take, Nat.mul_zero, Nat.zero_add]
    rw [ite_eq_left (by omega), show a + (8 * i + k) = 8 * (l + i) + k by omega]
  have z : ∀ a b i : ℕ, b ≤ a + 8 * i → littleEndianLane (((stateBytes S).take b).drop a) i = 0 := fun a b i h ↦ by
    rw [littleEndianLane_eq_drop, List.drop_drop, List.drop_eq_nil_of_le (by simp; omega)]
    exact leLane_nil 0
  have hc := c.isLt
  simp only [stateWord, wordOfBytes, E.ofBytes, cellsOfState, cellLanes]
  by_cases h9 : 9 ≤ c.val
  · simp only [KeccakInputLayout.range_last _ _ hc h9, h9, ↓reduceIte]
    rw [e _ _ 0 (3 * c.val - 10) (by omega) (by omega) (by omega),
      e _ _ 1 (3 * c.val - 10) (by omega) (by omega) (by omega), show 3 * c.val - 10 + 1 = 3 * c.val - 9 by omega]
    by_cases h11 : c.val = 11
    · rw [z _ _ 2 (by omega), ite_eq_left h11]
      rfl
    · rw [e _ _ 2 (3 * c.val - 10) (by omega) (by omega) (by omega), ite_eq_right h11,
        show 3 * c.val - 10 + 2 = 3 * c.val - 8 by omega]
      rfl
  cases odd
  · simp only [h9, cellLayout, KeccakInputLayout.range_0 _ (Nat.lt_of_not_le h9), Bool.false_eq_true, ↓reduceIte]
    rw [z _ _ 2 (by omega), e _ _ 0 (2 * c.val) (by omega) (by omega) (by omega)]
    by_cases h8 : c.val = 8
    · rw [z _ _ 1 (by omega), ite_eq_left h8, h8]
      rfl
    · rw [e _ _ 1 (2 * c.val) (by omega) (by omega) (by omega), ite_eq_right h8]
      rfl
  · simp only [h9, cellLayout, KeccakInputLayout.range_1 _ (Nat.lt_of_not_le h9), ↓reduceIte]
    rw [z _ _ 2 (by omega)]
    by_cases h0 : c.val = 0
    · rw [e _ _ 0 0 (by omega) (by omega) (by omega), z _ _ 1 (by omega), ite_eq_left h0]
      rfl
    · rw [e _ _ 0 (2 * c.val - 1) (by omega) (by omega) (by omega), ite_eq_right h0,
        e _ _ 1 (2 * c.val - 1) (by omega) (by omega) (by omega), show 2 * c.val - 1 + 1 = 2 * c.val by omega]
      rfl

/-- The words that hold the first sixteen bytes and the next sixteen of a state are its cells `0` and `1`. -/
theorem wordOfBytes_cell (S : KeccakState) {c : ℕ} (hc : c < 8) :
    wordOfBytes (stateBytes S) (16 * c) (16 * c + 16) = cellsOfState S false ⟨c, by omega⟩ := by
  rw [← stateWord_cells, stateWord]
  simp only [cellLayout, Bool.false_eq_true, ↓reduceIte, KeccakInputLayout.range_0 c (by omega),
    show min (16 * c + 16) 136 = 16 * c + 16 by omega]

/-- The word of a layout of cells that holds eight bytes: word `8` in layout `0`, word `0` in layout `1`. -/
def halfCell (odd : Bool) : Fin 12 := if odd then 0 else 8

/-- The words are as a layout of cells says when the limbs `2` of those that hold at most sixteen bytes are zero, and
limb `1` of the one that holds eight. -/
theorem readsHold_cells {odd : Bool} {cells : Fin 12 → E} :
    ReadsHold (cellLayout odd) cells ↔ TopsZero cells ∧ (cells (halfCell odd)).limb 1 = 0 := by
  have hs : ∀ odd : Bool, ∀ c : Fin 12, (cellLayout odd).size c =
      if c = halfCell odd then 8 else if c.val = 9 ∨ c.val = 10 then 24 else 16 := by decide
  have h9 : ∀ odd : Bool, (halfCell odd).val ≠ 9 ∧ (halfCell odd).val ≠ 10 := by decide
  have key : ∀ c : Fin 12, WordHolds ((cellLayout odd).size c) (cells c) ↔
      (c.val ≠ 9 → c.val ≠ 10 → (cells c).limb 2 = 0) ∧ (c = halfCell odd → (cells (halfCell odd)).limb 1 = 0) := by
    intro c
    rw [hs]
    split_ifs with h h'
    · rw [wordHolds_eight_iff, h]
      simp [h9 odd]
    · rcases h' with h' | h' <;> simp [h, h', wordHolds_twentyFour]
    · rw [not_or] at h'
      rw [wordHolds_sixteen_iff]
      simp [h, h']
  simp only [ReadsHold, key]
  exact ⟨fun h ↦ ⟨fun c ↦ (h c).1, (h _).2 rfl⟩, fun h c ↦ ⟨h.1 c, fun _ ↦ h.2⟩⟩

/-- **A `KECCAK`'s input in either layout of cells** is the state its twelve cells hold, when the limbs `2` of those
that hold at most sixteen bytes are zero, and limb `1` of the one that holds eight. -/
theorem keccakInput_cells {odd : Bool} {cells : Fin 12 → E} {input : KeccakState} :
    keccakInput (cellLayout odd) cells = some input ↔
      (TopsZero cells ∧ (cells (halfCell odd)).limb 1 = 0) ∧ input = stateOfCells cells odd := by
  rw [keccakInput_eq_some_iff, readsHold_cells, heldState_cells]

/-- The words of a block of cells are as the block's layout says. -/
theorem holds_blockWord {odd : Bool} {blk : List E} (h : ∀ c < 9, (blk.getD c 0).limb 2 = 0) :
    (cellLayout odd).Holds (fun c ↦ blockWord odd blk c) := by
  let I : Fin 12 → E := fun c ↦ if c.val < 9 then blockWord odd blk c else 0
  have hI : ReadsHold (cellLayout odd) I := by
    refine readsHold_cells.mpr ⟨fun c _ _ ↦ ?_, by cases odd <;> rfl⟩
    simp only [I]
    split
    · unfold blockWord
      split_ifs <;> first | rfl | exact h _ ‹_›
    · exact limb_zero 2
  intro c
  have := hI (c.castLE (by decide))
  simpa [I] using this

end
end LeanVM.Core.Value.Keccak
