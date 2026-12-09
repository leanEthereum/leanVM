/-
  LeanVM.Guest.Value.KeccakLayout

  The bytes of canonical cells, the lanes of the nine message cells of a `KECCAK` in either
  layout, and one `KECCAK` as the absorption of a block of message cells into a state.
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
# The message cells of a `KECCAK`

A canonical cell holds sixteen message bytes, its limb `0` then its limb `1`, each as eight
little-endian bytes (`cellBytes`; the Rust's `pack_16_bytes`, the Spec's `E.toBytes`). A `KECCAK`
reads nine message cells in one of two layouts (`cellLanes`, `Statement/LeanIsa.lean`): rate lane
`l < 17` is limb `laneLimb odd l` of cell `laneCellIdx odd l` (`lane_messageState`). The
compiler's `emit_keccak_message` (`crates/zkdsl_compiler/src/lower/builtins.rs`) reads block `k` of a
message from its cell `17k/2` in the layout of `k`'s parity: a block of `136` bytes is `8.5` cells,
so an odd block starts in its first cell's limb `1`, which the odd layout places at lane `0`. So a
block's message state is the block XORed into the zero state's rate (`messageState_blockMsg`),
and a sponge block continuing `S` is `absorbBlock S` of the block (`keccak_cont`).

* `leLane_cellsBytes`: lane `l` of the bytes of cells is limb `l % 2` of cell `l / 2`;
* `lane_messageState`: where each lane sits;
* `keccak_cont`, `keccak_fresh`: a sponge block and a fresh block are `absorbBlock`.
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

/-- The message cell holding rate lane `l < 17` in the layout `odd` (`cellLanes`). -/
def laneCellIdx (odd : Bool) (l : ℕ) : ℕ := if odd then (l + 1) / 2 else l / 2

/-- The limb of `laneCellIdx odd l` holding lane `l`. -/
def laneLimbIdx (odd : Bool) (l : ℕ) : ℕ := if odd then (l + 1) % 2 else l % 2

theorem laneCellIdx_lt_nine (odd : Bool) {l : ℕ} (hl : l < 17) : laneCellIdx odd l < 9 := by
  unfold laneCellIdx; split <;> omega

theorem laneLimbIdx_lt (odd : Bool) (l : ℕ) : laneLimbIdx odd l < 2 := by
  unfold laneLimbIdx; split <;> omega

/-- The limb holding lane `l`. -/
def laneLimb (odd : Bool) (l : ℕ) : Fin 2 := ⟨laneLimbIdx odd l, laneLimbIdx_lt odd l⟩

private theorem lane_messageState_nat (cells : Fin 9 → E) (odd : Bool) (l : ℕ) (_hl : l < 25) :
    Keccak.lane (messageState cells odd) l =
      if h : l < 17 then
        ((cells ⟨laneCellIdx odd l, laneCellIdx_lt_nine odd h⟩).limb (laneLimb odd l)).lane
      else 0 := by
  cases odd <;> interval_cases l <;> kernel_rfl

/-- **Where the message cells hold each lane**: rate lane `l < 17` of the state nine message cells
hold is limb `laneLimb odd l` of cell `laneCellIdx odd l`; the capacity lanes are zero. -/
theorem lane_messageState (cells : Fin 9 → E) (odd : Bool) (l : Fin 25) :
    Keccak.lane (messageState cells odd) l =
      if h : l.val < 17 then
        ((cells ⟨laneCellIdx odd l, laneCellIdx_lt_nine odd h⟩).limb (laneLimb odd l)).lane
      else 0 :=
  lane_messageState_nat cells odd l l.isLt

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
theorem leLane_blockBytes (odd : Bool) (blk : List E) (l : ℕ) :
    littleEndianLane (blockBytes odd blk) l =
      ((blk.getD (laneCellIdx odd l) 0).limb (laneLimb odd l)).lane := by
  cases odd
  · simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, leLane_cellsBytes, laneCellIdx,
      laneLimb, laneLimbIdx]
  · simp only [blockBytes, ↓reduceIte, ← leLane_succ, leLane_cellsBytes, laneCellIdx, laneLimb,
      laneLimbIdx]

/-- The zero state's lanes are zero. -/
@[simp] theorem lane_zeroState (l : ℕ) : Keccak.lane zeroState l = 0 := by
  unfold Keccak.lane zeroState; simp [Array.getD]

/-- The nine message cells of a block, from the list of its cells (`0` past its end). -/
def blockMsg (blk : List E) (c : Fin 9) : E := blk.getD c.val 0

/-- **A block's message state is the block XORed into the zero state's rate**, in the block's
layout. -/
theorem messageState_blockMsg (odd : Bool) (blk : List E) :
    messageState (blockMsg blk) odd = xorRate zeroState (blockBytes odd blk) := by
  apply Vector.ext
  intro i hi
  have e := lane_fin (messageState (blockMsg blk) odd) ⟨i, hi⟩
  simp only [Fin.getElem_fin] at e
  rw [← e, lane_messageState (blockMsg blk) odd ⟨i, hi⟩, xorRate, Vector.getElem_ofFn]
  by_cases h : i < 17
  · simp only [h, ↓reduceDIte, ↓reduceIte, leLane_blockBytes odd blk, blockMsg,
      lane_zeroState, UInt64.zero_xor]
  · simp only [h, ↓reduceDIte, ↓reduceIte, lane_zeroState]

/-- Lane `l < 25` of two states added is the two lanes XORed. -/
theorem lane_addStates (a b : KeccakState) (l : Fin 25) :
    Keccak.lane (addStates a b) l = Keccak.lane a l ^^^ Keccak.lane b l := by
  rw [lane_fin, lane_fin, lane_fin]
  simp [addStates]

/-- A block XORed into the zero state's rate, added to `S`, is the block XORed into `S`'s. -/
theorem addStates_xorRate_zero (S : KeccakState) (bs : List UInt8) :
    addStates (xorRate zeroState bs) S = xorRate S bs := by
  apply Vector.ext
  intro i hi
  have hs : Keccak.lane S i = S[i] := lane_fin S ⟨i, hi⟩
  simp only [addStates, xorRate, Vector.getElem_ofFn, lane_zeroState, hs]
  by_cases h : i < 17 <;> simp [h, UInt64.xor_comm]

/-- The zero state added changes nothing. -/
theorem addStates_zeroState (a : KeccakState) : addStates a zeroState = a := by
  apply Vector.ext
  intro i hi
  simp [addStates, zeroState]

/-- **A sponge block absorbs its cells**: a `KECCAK` continuing `S` as a sponge block, its nine
message cells those of `blk` in the layout `odd`, outputs `absorbBlock S (blockBytes odd blk)`. -/
theorem keccak_cont (S : KeccakState) (odd : Bool) (blk : List E) :
    keccakF1600 (addStates (messageState (blockMsg blk) odd) S) =
      absorbBlock S (blockBytes odd blk) := by
  simp only [messageState_blockMsg, addStates_xorRate_zero, absorbBlock_eq]

/-- **A fresh block absorbs its cells into the zero state.** -/
theorem keccak_fresh (odd : Bool) (blk : List E) :
    keccakF1600 (messageState (blockMsg blk) odd) = absorbBlock zeroState (blockBytes odd blk) := by
  rw [← keccak_cont, addStates_zeroState]

/-- A plain sponge block's flags: its layout, `cont` and its outputs, no flag changing a lane. -/
def plainFlags (f : KeccakFlags) : Bool :=
  !f.kp && f.shift.isNone && !f.start && !f.chain && !f.nodeL && !f.nodeR && !f.dig && !f.enc

/-- **A plain block's input** is its message's state, the previous state added under `cont`, whatever
the hinted value. -/
theorem keccakInput_plain {f : KeccakFlags} (hf : plainFlags f = true) (cells : Fin 9 → E) (imm : K)
    (prev : KeccakState) (v : List UInt8) :
    keccakInput f cells imm prev v = some (if f.cont then
      addStates (messageState (withImmediate cells imm) f.odd) prev
      else messageState (withImmediate cells imm) f.odd) := by
  simp only [plainFlags, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hf
  unfold keccakInput
  cases hc : f.cont <;> simp [*]

/-- No immediate leaves the cells as they are. -/
theorem withImmediate_zero (cells : Fin 9 → E) : withImmediate cells (K.ofBits 0) = cells := by
  funext c
  unfold withImmediate
  split
  · rw [show E.ofLimbs 0 (K.ofBits 0) = 0 from rfl, add_zero]
  · rfl

end
end LeanVM.Guest.Value.Keccak
