/-
  LeanVM.Guest.Value.KeccakLayout

  The bytes of canonical cells, the lanes of the thirteen cells of a `KECCAK` in either layout,
  and one `KECCAK` as the absorption of a block of message cells XORed into a previous output.
-/

module

public import Statement.LeanIsa
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Word
import LeanVM.Semantics.KeccakCells
public import Mathlib.Data.List.GetD

open EthLib.Cryptography.Hash.Keccak (State keccakF toLEBytes RATE_256 lanesBytes laneAt_lanesBytes)
open EthLib.Cryptography.Hash.Keccak.Internal (laneAt absorbBlock blockLane laneOfArray)

/-!
# The cells of a Keccak state

A canonical cell holds sixteen message bytes, its limb `0` then its limb `1`, each as eight
little-endian bytes (`cellBytes`; the Rust's `pack_16_bytes`, the Spec's `E.toBytes`). A Keccak state
sits in thirteen cells in one of two layouts (`cellLanes`, `Statement/LeanIsa.lean`): lane `l` is
limb `laneLimbIdx odd l` of cell `laneCellIdx odd l` (`lane_stateOfCells`). The compiler's
`emit_keccak_message` (`crates/lean_compiler/src/lower/builtins.rs` at leanVM main `40f877dc`)
reads block `k` of a message from its cell `17k/2` in the layout of `k`'s parity: a block of `136`
bytes is `8.5` cells, so an odd block starts in its first cell's limb `1`, which the odd layout
places at lane `0`. XORing the block's nine cells into the previous output, which `KECCAK` wrote in
that same layout, XORs its seventeen lanes into the rate, and the instruction is EthLib's
`absorbBlock` followed by Keccak-f[1600] (`keccak_block`).

* `leLane_cellsBytes`: lane `l` of the bytes of cells is limb `l % 2` of cell `l / 2`;
* `lane_stateOfCells`, `limb_cellsOfState`: where each lane sits;
* `keccak_block`: a `KECCAK` whose inputs are a state's cells plus a block's is `absorbBlock`.
-/

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Bytes of cells -/

/-- The sixteen bytes a cell holds: its limb `0`, then its limb `1`, little-endian
(`pack_16_bytes`, `crates/aggregation/src/cells.rs`). -/
def cellBytes (c : E) : List UInt8 := K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)

/-- The bytes of a run of cells, in order. -/
def cellsBytes (cs : List E) : List UInt8 := cs.flatMap cellBytes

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

/-- The lanes of a run of cells: each cell's limb `0`, then its limb `1`. -/
def cellsLanes (cs : List E) : List UInt64 := cs.flatMap fun c ↦ [(c.limb 0).lane, (c.limb 1).lane]

/-- The bytes of cells are the bytes of their lanes. -/
theorem cellsBytes_eq_lanesBytes (cs : List E) :
    cellsBytes cs = lanesBytes (cellsLanes cs).toArray := by
  simp only [cellsBytes, cellsLanes, lanesBytes, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  congr 1

/-- The bytes of cells past their first lane are the bytes of their lanes past the first. -/
theorem cellsBytes_drop_eight (cs : List E) :
    (cellsBytes cs).drop 8 = lanesBytes ((cellsLanes cs).drop 1).toArray := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [cellsBytes_eq_lanesBytes, cellsLanes, List.flatMap_cons, List.cons_append,
      List.nil_append, List.drop_succ_cons, List.drop_zero, lanesBytes, List.flatMap_cons]
    exact List.drop_left' (by simp)

/-- Lane `l` of the cells' lanes is limb `l % 2` of cell `l / 2`, zero past the end. -/
theorem getD_cellsLanes (cs : List E) (l : ℕ) :
    (cellsLanes cs).getD l 0 = ((cs.getD (l / 2) 0).limb ⟨l % 2, by omega⟩).lane := by
  induction cs generalizing l with
  | nil => simp [cellsLanes, limb_zero]; rfl
  | cons c cs ih =>
    rcases l with _ | _ | l
    · rfl
    · rfl
    · have h1 : (cellsLanes (c :: cs)).getD (l + 1 + 1) 0 = (cellsLanes cs).getD l 0 := by
        simp [cellsLanes]
      have e2 : (⟨(l + 1 + 1) % 2, by omega⟩ : Fin 2) = ⟨l % 2, by omega⟩ := Fin.ext (show (l + 1 + 1) % 2 = l % 2 by omega)
      rw [h1, ih]
      simp only [show (l + 1 + 1) / 2 = l / 2 + 1 by omega, List.getD_cons_succ, e2]

/-- **Lane `l` of the bytes of cells** is limb `l % 2` of cell `l / 2` (zero past the end). -/
theorem leLane_cellsBytes (cs : List E) (l : ℕ) :
    laneAt ⟨(cellsBytes cs).toArray⟩ (8 * l) = ((cs.getD (l / 2) 0).limb ⟨l % 2, by omega⟩).lane := by
  rw [cellsBytes_eq_lanesBytes, laneAt_lanesBytes, laneOfArray, Nat.mul_div_cancel_left _ (by omega),
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    getD_cellsLanes]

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

/-- The limb holding lane `l`. -/
def laneLimb (odd : Bool) (l : ℕ) : Fin 2 := ⟨laneLimbIdx odd l, laneLimbIdx_lt odd l⟩

private theorem lane_stateOfCells_nat (cells : Fin 13 → E) (odd : Bool) (l : ℕ) (hl : l < 25) :
    State.getD (stateOfCells cells odd) l =
      ((cells ⟨laneCellIdx odd l, laneCellIdx_lt odd hl⟩).limb (laneLimb odd l)).lane := by
  cases odd <;> interval_cases l <;> rfl

/-- **Where the cells hold each lane**: lane `l` of the state thirteen cells hold is limb
`laneLimb odd l` of cell `laneCell odd l`. -/
theorem lane_stateOfCells (cells : Fin 13 → E) (odd : Bool) (l : Fin 25) :
    State.getD (stateOfCells cells odd) l =
      ((cells (laneCell odd l)).limb (laneLimb odd l)).lane :=
  lane_stateOfCells_nat cells odd l l.isLt

/-- The cells `KECCAK` writes hold lane `l` where `lane_stateOfCells` reads it. -/
theorem limb_cellsOfState (S : State) (odd : Bool) (l : Fin 25) :
    (cellsOfState S odd (laneCell odd l)).limb (laneLimb odd l) = K.ofLane (State.getD S l) := by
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

/-- Lane `l` of a block is where its cells hold it in the block's layout. -/
theorem leLane_blockBytes (odd : Bool) (blk : List E) {l : ℕ} (hl : l < 17) :
    laneAt ⟨(blockBytes odd blk).toArray⟩ (8 * l) =
      ((blk.getD (laneCellIdx odd l) 0).limb (laneLimb odd l)).lane := by
  cases odd
  · simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, leLane_cellsBytes, laneCellIdx,
      laneLimb, laneLimbIdx, false_or, show ¬ 17 ≤ l by omega]
  · rw [blockBytes, ite_eq_left rfl, cellsBytes_drop_eight, laneAt_lanesBytes, laneOfArray,
      Nat.mul_div_cancel_left _ (by omega), Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_drop, ← List.getD_eq_getElem?_getD, getD_cellsLanes]
    simp only [laneCellIdx, laneLimb, laneLimbIdx, true_or, ↓reduceIte, Nat.add_comm 1 l]

/-- **The cells of a state plus a block's nine cells hold the state with the block absorbed**, in
the block's layout, for a reader whose rate lanes are the block's. -/
theorem stateOfCells_xor {S : State} {odd : Bool} {blk : List E} {I : Fin 13 → E}
    {read : ℕ → UInt64} {start : ℕ}
    (hI : ∀ c : Fin 13, I c = cellsOfState S odd c + if c.val < 9 then blk.getD c 0 else 0)
    (hread : ∀ l < 17, read (start + 8 * l) =
      ((blk.getD (laneCellIdx odd l) 0).limb (laneLimb odd l)).lane) :
    stateOfCells I odd = absorbBlock RATE_256 S read start := by
  ext ⟨i, hi⟩
  rw [← State.getD_val, lane_stateOfCells I odd ⟨i, hi⟩, hI, limb_add, limb_cellsOfState, lane_add,
    lane_ofLane, State.getD_val,
    show (absorbBlock RATE_256 S read start).get ⟨i, hi⟩ =
        S.get ⟨i, hi⟩ ^^^ blockLane RATE_256 read start i by
      interval_cases i <;> rfl, blockLane]
  by_cases h : i < 17
  · have h9 := laneCellIdx_lt_nine odd h
    simp only [laneCell, h9, ↓reduceIte, show 8 * i + 8 ≤ RATE_256 by simp [RATE_256]; omega,
      hread i h]
  · have h9 := nine_le_laneCellIdx odd (Nat.le_of_not_lt h)
    simp only [laneCell, show ¬ laneCellIdx odd i < 9 by omega, ↓reduceIte, limb_zero,
      lane_zero, UInt64.xor_zero, show ¬ 8 * i + 8 ≤ RATE_256 by simp [RATE_256]; omega]

/-- **One `KECCAK` absorbs a block**: inputs that are the cells of `S` in the block's layout plus
the block's nine cells (the capacity cells unchanged) permute to the cells of EthLib's block
absorption, for a reader whose rate lanes are the block's, in the output layout. -/
theorem keccak_block {S : State} {inOdd outOdd : Bool} {blk : List E} {I O : Fin 13 → E}
    {read : ℕ → UInt64} {start : ℕ}
    (hI : ∀ c : Fin 13, I c = cellsOfState S inOdd c + if c.val < 9 then blk.getD c 0 else 0)
    (hread : ∀ l < 17, read (start + 8 * l) =
      ((blk.getD (laneCellIdx inOdd l) 0).limb (laneLimb inOdd l)).lane)
    (h : KeccakCellsRelation I inOdd O outOdd .all) :
    O = cellsOfState (keccakF (absorbBlock RATE_256 S read start)) outOdd := by
  funext c
  rw [h c c.isLt, stateOfCells_xor hI hread]

/-- The zero state's cells are zero. -/
theorem cellsOfState_zero (odd : Bool) (c : Fin 13) :
    cellsOfState (State.zero) odd c = 0 := by
  apply E.ext
  intro i
  rw [limb_zero]
  cases odd <;> fin_cases c <;> fin_cases i <;> rfl

end
end LeanVM.Guest.Value.Keccak
