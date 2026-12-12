/-
  LeanVM.Guest.Value.KeccakLayout

  The bytes of canonical cells, the lanes of the thirteen cells of a `KECCAK` in either layout,
  and one `KECCAK` as the absorption of a block of message cells XORed into a previous output.
-/

module

public import LeanVM.Protocol.KeccakAbsorb
public import Statement.LeanIsa
import LeanVM.Guest.Value.KeccakEval
import LeanVM.Guest.Value.Tower
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The cells of a Keccak state

A `KECCAK` cell holds sixteen message bytes, its limb `0` then its limb `1`, each as eight
little-endian bytes (`cellBytes`; the Rust's `pack_16_bytes`), its limb `2` zero. A Keccak state
sits in thirteen cells in one of two layouts (`cellLanes`, `Statement/LeanIsa.lean`): lane `l` is
limb `laneLimbIdx odd l` of cell `laneCellIdx odd l` (`lane_stateOfCells`). The compiler's
`emit_keccak_message` (`crates/zkdsl_compiler/src/lower/builtins.rs`)
reads block `k` of a message from its cell `17k/2` in the layout of `k`'s parity: a block of `136`
bytes is `8.5` cells, so an odd block starts in its first cell's limb `1`, which the odd layout
places at lane `0`. XORing the block's nine cells into the previous output, which `KECCAK` wrote in
that same layout, XORs its seventeen lanes into the rate (`stateOfCells_xor`), and the instruction
is `absorbBlock` (`keccak_block`).

* `leLane_cellsBytes`: lane `l` of the bytes of cells is limb `l % 2` of cell `l / 2`;
* `lane_stateOfCells`, `limb_cellsOfState`: where each lane sits;
* `keccak_block`: a `KECCAK` whose inputs are a state's cells plus a block's is `absorbBlock`;
* `keccakInput_noVal`, `keccakInput_val`: a `KECCAK`'s input, the state its thirteen state cells
  hold, or under `val` the state `valCells` hold, the values' words in lanes `5` to `9`.
-/

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.KeccakEval

@[expose] public section

/-! ## Bytes of cells -/

/-- The sixteen bytes a cell holds: its limb `0`, then its limb `1`, little-endian
(`pack_16_bytes`, `crates/aggregation/src/cells.rs`). -/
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

/-- Eight little-endian bytes, reassembled: the bytes of `n` below `2^(8m)`. -/
private theorem foldl_bytes (n : ℕ) :
    ∀ m, m ≤ 8 → (List.range m).foldl
      (fun acc k ↦ acc ||| (((n >>> (8 * k)) % 256) <<< (8 * k)) % 2 ^ 64) 0 = n % 2 ^ (8 * m)
  | 0, _ => by simp [Nat.mod_one]
  | m + 1, hm => by
    rw [List.range_succ, List.foldl_append, foldl_bytes n m (by omega), List.foldl_cons,
      List.foldl_nil, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hlt : n / 2 ^ (8 * m) % 256 * 2 ^ (8 * m) < 2 ^ 64 := by
      have h1 : n / 2 ^ (8 * m) % 256 < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
      calc n / 2 ^ (8 * m) % 256 * 2 ^ (8 * m) < 2 ^ 8 * 2 ^ (8 * m) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ (8 + 8 * m) := (Nat.pow_add 2 8 (8 * m)).symm
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.mod_eq_of_lt hlt, Nat.or_comm, Nat.mul_comm,
      two_pow_mul_or (Nat.mod_lt _ (Nat.two_pow_pos _)),
      show 8 * (m + 1) = 8 * m + 8 by ring, Nat.pow_add, Nat.mod_mul]
    ring

/-- **The lane of a word's bytes is the word.** -/
theorem leLane_wordBytes_append (w : UInt64) (rest : List UInt8) :
    littleEndianLane (wordBytes w ++ rest) 0 = w := by
  apply UInt64.toNat_inj.mp
  rw [leLane_toNat, leLaneN]
  have hk : ∀ k ∈ List.range 8, ((wordBytes w ++ rest).map UInt8.toNat).getD (8 * 0 + k) 0 =
      w.toNat >>> (8 * k) % 256 := by
    intro k hk
    have hk : k < 8 := List.mem_range.mp hk
    have h8 : (8 * k).toUInt64.toNat = 8 * k := by simp; omega
    rw [List.map_append, List.getD_append _ _ _ _ (by simp [wordBytes]; omega)]
    simp only [wordBytes, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some, Function.comp_apply,
      UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8,
      Nat.mod_eq_of_lt (show 8 * k < 64 by omega),
      Nat.zero_add, Nat.mul_zero]
  rw [List.foldl_ext _ (fun acc k ↦ acc ||| (((w.toNat >>> (8 * k)) % 256) <<< (8 * k)) % 2 ^ 64)
    _ (fun acc k hm ↦ by rw [hk k hm]), foldl_bytes _ 8 le_rfl, Nat.mod_eq_of_lt w.toNat_lt]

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

/-- Lane `l` of a byte string is the bytes from `8l`. -/
theorem leLane_eq_drop (bs : List UInt8) (l : ℕ) : littleEndianLane bs l = littleEndianLane (bs.drop
    (8 * l)) 0 := by
  induction l generalizing bs with
  | zero => rfl
  | succ l ih => rw [leLane_succ, ih, List.drop_drop]; congr 2; ring

/-- **Lane `l` of the bytes of cells** is limb `l % 2` of cell `l / 2` (zero past the end). -/
theorem leLane_cellsBytes (cs : List E) (l : ℕ) :
    littleEndianLane (cellsBytes cs) l = ((cs.getD (l / 2) 0).limb ⟨l % 2, by omega⟩).lane := by
  rw [leLane_eq_drop, show 8 * l = 16 * (l / 2) + 8 * (l % 2) by omega, ← List.drop_drop,
    ← cellsBytes_drop]
  rw [List.getD_eq_getElem?_getD, show cs[l / 2]? = (cs.drop (l / 2))[0]? by simp]
  generalize cs.drop (l / 2) = ds
  rcases ds with _ | ⟨d, ds⟩
  · simp only [cellsBytes_nil, List.drop_nil, leLane_nil, List.getElem?_nil, Option.getD_none]
    rw [limb_zero]; rfl
  · rcases Nat.mod_two_eq_zero_or_one l with h | h <;>
      simp only [h, cellsBytes_cons, cellBytes, K.toBytes, List.append_assoc, Nat.mul_zero,
        List.drop_zero, Nat.mul_one, leLane_wordBytes_append, List.getElem?_cons_zero,
        Option.getD_some, List.drop_left' (length_wordBytes _)]
    · rfl
    · rfl

/-! ## Lanes in the two layouts -/

/-- The cell holding lane `l` in the layout `odd` (`cellLanes`). -/
def laneCellIdx (odd : Bool) (l : ℕ) : ℕ := if odd ∨ 17 ≤ l then (l + 1) / 2 else l / 2

/-- The limb of `laneCellIdx odd l` holding lane `l`. -/
def laneLimbIdx (odd : Bool) (l : ℕ) : ℕ := if odd ∨ 17 ≤ l then (l + 1) % 2 else l % 2

theorem laneCellIdx_lt (odd : Bool) {l : ℕ} (hl : l < 25) : laneCellIdx odd l < 13 := by
  unfold laneCellIdx; split <;> omega

theorem laneLimbIdx_lt (odd : Bool) (l : ℕ) : laneLimbIdx odd l < 2 := by
  unfold laneLimbIdx; split <;> omega

/-- The cell holding lane `l < 25`. -/
def laneCell (odd : Bool) (l : Fin 25) : Fin 13 := ⟨laneCellIdx odd l, laneCellIdx_lt odd l.isLt⟩

/-- The limb holding lane `l`, `0` or `1`. -/
def laneLimb (odd : Bool) (l : ℕ) : Fin 3 := ⟨laneLimbIdx odd l, by have := laneLimbIdx_lt odd l; omega⟩

/-- `lane_stateOfCells` on a numeral. -/
theorem lane_stateOfCells_nat (cells : Fin 13 → E) (odd : Bool) (l : ℕ) (hl : l < 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells ⟨laneCellIdx odd l, laneCellIdx_lt odd hl⟩).limb (laneLimb odd l)).lane := by
  cases odd <;> interval_cases l <;> kernel_rfl

/-- **Where the cells hold each lane**: lane `l` of the state thirteen cells hold is limb
`laneLimb odd l` of cell `laneCell odd l`. -/
theorem lane_stateOfCells (cells : Fin 13 → E) (odd : Bool) (l : Fin 25) :
    Keccak.lane (stateOfCells cells odd) l =
      ((cells (laneCell odd l)).limb (laneLimb odd l)).lane :=
  lane_stateOfCells_nat cells odd l l.isLt

/-- The cells `KECCAK` writes hold lane `l` where `lane_stateOfCells` reads it. -/
theorem limb_cellsOfState (S : KeccakState) (odd : Bool) (l : Fin 25) :
    (cellsOfState S odd (laneCell odd l)).limb (laneLimb odd l) = K.ofLane (Keccak.lane S l) := by
  cases odd <;> fin_cases l <;> rfl

theorem laneCellIdx_lt_nine (odd : Bool) {l : ℕ} (hl : l < 17) : laneCellIdx odd l < 9 := by
  unfold laneCellIdx; split <;> omega

theorem nine_le_laneCellIdx (odd : Bool) {l : ℕ} (hl : 17 ≤ l) : 9 ≤ laneCellIdx odd l := by
  unfold laneCellIdx; split <;> omega

/-! ## A block XORed into a state -/

/-- Addition in `K` is `XOR` of the lanes. -/
theorem lane_add (a b : K) : K.lane (a + b) = K.lane a ^^^ K.lane b := rfl

@[simp] theorem lane_ofLane (w : UInt64) : K.lane (K.ofLane w) = w := rfl

@[simp] theorem ofLane_lane (a : K) : K.ofLane (K.lane a) = a := rfl
@[simp] theorem lane_zero : K.lane 0 = 0 := rfl

@[simp] theorem ofLane_zero : K.ofLane 0 = 0 := rfl

/-- The bytes of a block held by the nine cells from its first, in the layout `odd`: in the odd
layout the block starts at the first cell's limb `1`. -/
def blockBytes (odd : Bool) (blk : List E) : List UInt8 :=
  if odd then (cellsBytes blk).drop 8 else cellsBytes blk

/-- The state with a block's seventeen lanes XORed into the rate: what `absorbBlock` permutes. -/
def xorRate (S : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17
      then Keccak.lane S i ^^^ littleEndianLane block i else Keccak.lane S i

theorem absorbBlock_eq (S : KeccakState) (block : List UInt8) :
    absorbBlock S block = keccakF1600 (xorRate S block) := rfl

/-- Lane `l` of a block is where its cells hold it in the block's layout. -/
theorem leLane_blockBytes (odd : Bool) (blk : List E) {l : ℕ} (hl : l < 17) :
    littleEndianLane (blockBytes odd blk) l =
      ((blk.getD (laneCellIdx odd l) 0).limb (laneLimb odd l)).lane := by
  cases odd
  · simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, leLane_cellsBytes, laneCellIdx,
      laneLimb, laneLimbIdx, false_or, show ¬ 17 ≤ l by omega]
  · simp only [blockBytes, ↓reduceIte, ← leLane_succ, leLane_cellsBytes, laneCellIdx, laneLimb,
      laneLimbIdx, true_or]

/-- **The cells of a state plus a block's nine cells hold the state with the block XORed into
its rate**, in the block's layout. -/
theorem stateOfCells_xor {S : KeccakState} {odd : Bool} {blk : List E} {I : Fin 13 → E}
    (hI : ∀ c : Fin 13, I c = cellsOfState S odd c + if c.val < 9 then blk.getD c 0 else 0) :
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
the block's nine cells (the capacity cells unchanged) permute to `absorbBlock S (blockBytes inOdd
blk)`. -/
theorem keccak_block {S : KeccakState} {inOdd : Bool} {blk : List E} {I : Fin 13 → E}
    (hI : ∀ c : Fin 13, I c = cellsOfState S inOdd c + if c.val < 9 then blk.getD c 0 else 0) :
    keccakF1600 (stateOfCells I inOdd) = absorbBlock S (blockBytes inOdd blk) := by
  rw [stateOfCells_xor hI, absorbBlock_eq]

/-- The zero state. -/
abbrev zeroState : KeccakState := Vector.replicate 25 0

/-- The zero state's lanes are zero. -/
@[simp] theorem lane_zeroState (l : ℕ) : Keccak.lane zeroState l = 0 := by
  unfold Keccak.lane zeroState; simp [Array.getD]

/-- The zero state's cells are zero. -/
theorem cellsOfState_zero (odd : Bool) (c : Fin 13) :
    cellsOfState (Vector.replicate 25 0) odd c = 0 := by
  apply E.ext
  intro i
  rw [limb_zero]
  cases odd <;> fin_cases c <;> fin_cases i <;> rfl

/-! ## A `KECCAK`'s input -/

/-- The thirteen state cells among a `KECCAK`'s seventeen read cells. -/
def stateCells (cells : Fin 17 → E) (c : Fin 13) : E := cells (c.castLE (by decide))

/-- The second cell `b` of a value slot: the slot's bytes `18` to `31` are zero. -/
def SlotTail (b : E) : Prop := (b.limb 0).lane >>> 16 = 0 ∧ b.limb 1 = 0

/-- **The reads of a `val` block** (`keccakInput`): the state cells hold zero where the values go,
lanes `5` to `8` and lane `9`'s low `32` bits (cell `2`'s limb `1`, cell `3`, cell `4`'s limb `0` and
the low half of its limb `1`), and both slots, cells `13`, `14` and `15`, `16`, end in zeros
(`SlotTail`). -/
def ValReads (cells : Fin 17 → E) : Prop :=
  (cells 2).limb 1 = 0 ∧ cells 3 = 0 ∧ (cells 4).limb 0 = 0 ∧
    ((cells 4).limb 1).lane &&& 0xFFFFFFFF = 0 ∧ SlotTail (cells 14) ∧ SlotTail (cells 16)

/-- **The cells of a `val` block's input**: the state cells with the values' words in place of
lanes `5` to `8` and in lane `9`'s low `32` bits (`keccakInput`), in the even layout. -/
def valCells (cells : Fin 17 → E) (c : Fin 13) : E :=
  let w (k : Fin 4) (i : Fin 3) : UInt64 := ((cells (Fin.natAdd 13 k)).limb i).lane
  if c = 2 then E.ofLimbs ((cells 2).limb 0) (K.ofLane (w 0 0)) 0
  else if c = 3 then E.ofLimbs (K.ofLane (w 0 1)) (K.ofLane (w 1 0 ||| w 2 0 <<< 16)) 0
  else if c = 4 then E.ofLimbs (K.ofLane (w 2 0 >>> 48 ||| w 2 1 <<< 16))
    (K.ofLane (((cells 4).limb 1).lane ||| w 2 1 >>> 48 ||| w 3 0 <<< 16)) 0
  else stateCells cells c

/-- A `K` word is zero exactly when its lane is. -/
theorem lane_eq_zero_iff (a : K) : a.lane = 0 ↔ a = 0 :=
  ⟨fun h ↦ by rw [← ofLane_lane a, h]; rfl, fun h ↦ h ▸ rfl⟩

/-- Every one of a `KECCAK`'s seventeen read cells has a zero limb `2`. -/
def TopsZero (cells : Fin 17 → E) : Prop := ∀ c : Fin 17, (cells c).limb 2 = 0

/-- **A `KECCAK` without `val`**: its input is the state its thirteen state cells hold, when its
cells' top limbs are zero and both slots read zero. -/
theorem keccakInput_noVal {f : KeccakFlags} (hv : f.val = false) (cells : Fin 17 → E)
    (input : KeccakState) :
    keccakInput f cells = some input ↔ TopsZero cells ∧
      (∀ k : Fin 4, cells (Fin.natAdd 13 k) = 0) ∧ input = stateOfCells (stateCells cells) f.odd := by
  unfold keccakInput
  simp only [hv, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨t, ht, u, hu, rfl⟩
    exact ⟨by simpa [TopsZero, guard, apply_ite] using ht, by simpa [guard, apply_ite] using hu, rfl⟩
  · rintro ⟨ht, h, rfl⟩
    exact ⟨(), by simp [guard, show ∀ c : Fin 17, (cells c).limb 2 = 0 from ht], (), by simp [guard, h], rfl⟩

/-- **A `val` block's input** is the state `valCells` hold in the even layout, when its reads
are `ValReads`. -/
theorem keccakInput_val {f : KeccakFlags} (hv : f.val = true) (cells : Fin 17 → E)
    (input : KeccakState) :
    keccakInput f cells = some input ↔
      TopsZero cells ∧ ValReads cells ∧ input = stateOfCells (valCells cells) false := by
  have hodd : f.odd = false := by
    have := f.valid
    simp only [KeccakFlagBits.valid, hv, Bool.and_eq_true, Bool.not_true, Bool.false_or,
      Bool.not_eq_eq_eq_not] at this
    exact this.2
  have hstate : stateOfCells (valCells cells) false =
      let s := stateOfCells (stateCells cells) false
      let w (k : Fin 4) (i : Fin 3) : UInt64 := ((cells (Fin.natAdd 13 k)).limb i).lane
      ((((s.set 5 (w 0 0)).set 6 (w 0 1)).set 7 (w 1 0 ||| w 2 0 <<< 16)).set 8
        (w 2 0 >>> 48 ||| w 2 1 <<< 16)).set 9 (Keccak.lane s 9 ||| w 2 1 >>> 48 ||| w 3 0 <<< 16) := by
    have e : ∀ (cs : Fin 13 → E) (l : ℕ) (hl : l < 25), (stateOfCells cs false)[l] =
        ((cs ⟨laneCellIdx false l, laneCellIdx_lt false hl⟩).limb (laneLimb false l)).lane := by
      intro cs l hl
      rw [← lane_stateOfCells_nat cs false l hl]
      simp [Keccak.lane, Array.getD_eq_getD_getElem?, hl]
    apply Vector.ext
    intro i hi
    simp only [lane_stateOfCells_nat _ false 9 (by omega), Vector.getElem_set, e _ _ hi]
    interval_cases i <;> simp [valCells, laneCellIdx, laneLimb, laneLimbIdx, stateCells]
  have hreads : TopsZero cells ∧ ValReads cells ↔ TopsZero cells ∧
      (let s := stateOfCells (stateCells cells) false
       Keccak.lane s 5 = 0 ∧ Keccak.lane s 6 = 0 ∧ Keccak.lane s 7 = 0 ∧ Keccak.lane s 8 = 0 ∧
        Keccak.lane s 9 &&& 0xFFFFFFFF = 0) ∧
      (((cells 14).limb 0).lane >>> 16 = 0 ∧ ((cells 14).limb 1).lane = 0 ∧
        ((cells 16).limb 0).lane >>> 16 = 0 ∧ ((cells 16).limb 1).lane = 0) := by
    simp only [ValReads, SlotTail, lane_stateOfCells_nat _ false 5 (by omega),
      lane_stateOfCells_nat _ false 6 (by omega), lane_stateOfCells_nat _ false 7 (by omega),
      lane_stateOfCells_nat _ false 8 (by omega), lane_stateOfCells_nat _ false 9 (by omega),
      lane_eq_zero_iff, laneCellIdx, laneLimb, laneLimbIdx]
    constructor
    · rintro ⟨ht, h2, h3, h4, h9, ⟨s1, s1'⟩, ⟨s3, s3'⟩⟩
      refine ⟨ht, ⟨h2, ?_, ?_, h4, h9⟩, s1, s1', s3, s3'⟩ <;> simp [stateCells, h3, limb_zero]
    · rintro ⟨ht, ⟨h2, h6, h7, h4, h9⟩, s1, s1', s3, s3'⟩
      refine ⟨ht, h2, E.ext fun i ↦ ?_, h4, h9, ⟨s1, s1'⟩, ⟨s3, s3'⟩⟩
      rw [limb_zero]
      fin_cases i
      · exact h6
      · exact h7
      · exact ht 3
  rw [← and_assoc, hreads]
  unfold keccakInput
  simp only [hv, hodd, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq]
  rw [show (fun c : Fin 13 ↦ cells (Fin.castLE (by decide) c)) = stateCells cells from rfl, hstate]
  simp only [guard]
  constructor
  · rintro ⟨t, ht, u, hu, v, hv', rfl⟩
    split at ht <;> split at hu <;> split at hv' <;> simp_all [TopsZero]
  · rintro ⟨⟨ht, h1, h2⟩, rfl⟩
    exact ⟨(), by simp [show ∀ c : Fin 17, (cells c).limb 2 = 0 from ht], (), by simp [h1], (),
      by simp [h2], rfl⟩

/-! ## A placed write -/

/-- **The two cells a placed write at byte `2c` leaves**, from their prior words `a`, `b` and the
value `v`: the bytes of their limbs `0` and `1` with bytes `2c` to `2c + 17` the value's, as the
executor writes them (zero for a cell not written before), limbs `2` zero. -/
def placedMerge (c : Fin 8) (a b : E) (v : List UInt8) : E × E :=
  let bytes := (cellBytes a ++ cellBytes b).take (2 * c.val) ++ v ++
    (cellBytes a ++ cellBytes b).drop (2 * c.val + 18)
  let word (i : ℕ) : K := K.ofLane (littleEndianLane bytes i)
  (E.ofLimbs (word 0) (word 1) 0, E.ofLimbs (word 2) (word 3) 0)

/-- **A placed write onto cells that already hold its value leaves them.** -/
theorem placedMerge_self {c : Fin 8} {a b : E} {v : List UInt8} (ha : a.limb 2 = 0)
    (hb2 : b.limb 2 = 0) (h : placedBytes c a b = v) : placedMerge c a b v = (a, b) := by
  have hb : (cellBytes a ++ cellBytes b).take (2 * c.val) ++ v ++
      (cellBytes a ++ cellBytes b).drop (2 * c.val + 18) =
      wordBytes (a.limb 0).lane ++ (wordBytes (a.limb 1).lane ++ (wordBytes (b.limb 0).lane ++
        (wordBytes (b.limb 1).lane ++ []))) := by
    rw [← h, placedBytes, show cellBytes a ++ cellBytes b = K.toBytes (a.limb 0) ++ K.toBytes (a.limb 1) ++
      K.toBytes (b.limb 0) ++ K.toBytes (b.limb 1) by simp [cellBytes], List.append_assoc,
      ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
    simp [K.toBytes]
  have hw (w : UInt64) : littleEndianLane (wordBytes w) 0 = w := by
    simpa using leLane_wordBytes_append w []
  simp only [placedMerge, hb, Prod.mk.injEq]
  refine ⟨E.ext fun i ↦ ?_, E.ext fun i ↦ ?_⟩ <;> fin_cases i <;>
    simp [leLane_succ, List.drop_left' (length_wordBytes _), leLane_wordBytes_append, hw, ha, hb2]

end
end LeanVM.Guest.Value.Keccak
