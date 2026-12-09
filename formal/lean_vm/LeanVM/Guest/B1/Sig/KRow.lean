/-
  LeanVM.Guest.B1.Sig.KRow

  A signature scheme's addressed hash as one `KECCAK` row: a fresh odd row over a 40-byte prefix
  and a value from the previous row's output or the hinted value has the hash input's padded block
  as its input state.
-/

module

public import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# An addressed hash as a `KECCAK` row

Both schemes hash `P ‖ ADRSc ‖ payload`: an 18-byte `P` and a 22-byte address, 40 bytes, five
lanes, then one or two 18-byte values (and an encoding's 4-byte counter). The guest hashes each in
one fresh `KECCAK` in the odd layout: lanes `0` to `4` from message cells `0` to `2`, the address
lanes read big endian under `kp` and `shift` (`lane3`, `lane4`); the values from the previous row's
output (`chain`, `nodeL`, `nodeR`) and the hinted value (`start`, `nodeL`, `nodeR`, `enc`); the
padding from constant cells. Given the prefix's lanes, the row's input state is the hash input's
padded block XORed into the zero state, so its output is that block's permutation:
`keccakInput_start`, `keccakInput_chain`, `keccakInput_enc`, `keccakInput_nodeL`,
`keccakInput_nodeR`.

The proofs compare lanes byte by byte (`LeanVM.Semantics.KeccakBytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Lanes and bytes -/

/-- Two states with the same `25` lanes are equal. -/
theorem state_eq_of_lanes {a b : KeccakState} (h : ∀ l < 25, Keccak.lane a l = Keccak.lane b l) :
    a = b := by
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [Keccak.lane, Array.getD_eq_getD_getElem?, hi] using this

/-- A lane of a state with one lane set. -/
theorem lane_vset (s : KeccakState) (i : ℕ) (x : UInt64) (hi : i < 25) (j : ℕ) :
    Keccak.lane (s.set i x hi) j = if j = i then x else Keccak.lane s j := by
  simp only [Keccak.lane, Vector.toArray_set, Array.getD_eq_getD_getElem?, Array.getElem?_set]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Lane `l` of a message state in the odd layout: limb `(l + 1) % 2` of cell `(l + 1) / 2` below
`17`, else zero. -/
theorem lane_messageState_odd (cells : Fin 9 → E) (l : ℕ) :
    Keccak.lane (messageState cells true) l = if h : l < 17 then
      ((cells ⟨(l + 1) / 2, by omega⟩).limb ⟨(l + 1) % 2, by omega⟩).lane else 0 := by
  by_cases hl : l < 25
  · simpa [laneCellIdx, laneLimb, laneLimbIdx] using lane_messageState cells true ⟨l, hl⟩
  · simp [Keccak.lane, Array.getD_eq_getD_getElem?, show ¬ l < 17 by omega, hl]

/-- **A state is a block XORed into the zero state's rate** when its rate lanes are the block's
lanes and its capacity lanes are zero. -/
theorem eq_xorRate_zeroState {s : KeccakState} {bl : List UInt8}
    (hr : ∀ l < 17, Keccak.lane s l = littleEndianLane bl l)
    (hc : ∀ l, 17 ≤ l → l < 25 → Keccak.lane s l = 0) : s = xorRate zeroState bl := by
  apply state_eq_of_lanes
  intro l hl
  have e : Keccak.lane (xorRate zeroState bl) l =
      if l < 17 then Keccak.lane zeroState l ^^^ littleEndianLane bl l
      else Keccak.lane zeroState l := by
    simp [xorRate, Keccak.lane, Array.getD_eq_getD_getElem?, hl]
  rw [e]
  by_cases h : l < 17
  · simp [h, hr l h]
  · simp [h, hc l (by omega) hl]

/-- Byte `k` of lane `l` of a byte string is its byte `8 l + k`. -/
theorem byteOf_leLane (bs : List UInt8) (l : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (littleEndianLane bs l) k = bs.getD (8 * l + k) 0 := by
  rw [leLane_eq_drop, byteOf_littleEndianLane _ hk, List.getD_eq_getElem?_getD,
    List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- Byte `k` of the window `W_s` of a value: byte `s + k` of the value, zero outside it. -/
theorem byteOf_valueWindow (v : List UInt8) (s : Int) {k : ℕ} (hk : k < 8) :
    byteOf (valueWindow v s) k = if 0 ≤ s + k ∧ s + k < 18 then v.getD (s + k).toNat 0 else 0 := by
  unfold valueWindow
  rw [byteOf_littleEndianLane _ hk]
  simp [List.getD_eq_getElem?_getD, hk]

/-- Byte `k` of a `K` word read from a number. -/
theorem byteOf_lane_ofBits (n : ℕ) {k : ℕ} (hk : k < 8) :
    byteOf (K.ofBits n).lane k = UInt8.ofNat (n % 2 ^ 64 / 2 ^ (8 * k) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk]
  simp [K.ofBits]

/-- The bytes of a value carried by an output: `18`. -/
@[simp] theorem length_outputValue (s : KeccakState) : (outputValue s).length = 18 := by
  simp only [outputValue, List.length_take, List.length_flatMap, length_wordBytes]
  decide

/-- The prefix lanes of a padded block: a lane inside the first `40` bytes is the prefix's. -/
theorem leLane_padBlock_prefix {pre x : List UInt8} (hpre : pre.length = 40)
    (hx : x.length < 96) {l : ℕ} (hl : l < 5) :
    littleEndianLane (padBlock (pre ++ x)) l = littleEndianLane pre l := by
  apply eq_of_bytes
  intro k hk
  have hlen : (pre ++ x).length < rate := by simp [rate, hpre]; omega
  have h1 : ¬ 8 * l + k = (pre ++ x).length := by simp [hpre]; omega
  have h2 : ¬ 8 * l + k = rate - 1 := by simp [rate]; omega
  rw [byteOf_leLane _ _ hk, byteOf_leLane _ _ hk, getD_padBlock _ hlen (by simp [rate]; omega)]
  simp only [h1, h2, ↓reduceIte, UInt8.xor_zero]
  rw [List.getD_append _ _ _ _ (by omega)]

/-- A padded block's byte `i` past a 40-byte prefix: the payload's byte `i - 40`, the padding's
`0x01` after it and `0x80` at its end. -/
theorem getD_padBlock_payload {pre x : List UInt8} (hpre : pre.length = 40) (hx : x.length < 96)
    {i : ℕ} (hi : 40 ≤ i) (hi' : i < 136) :
    (padBlock (pre ++ x)).getD i 0 = x.getD (i - 40) 0 ^^^
      (if i = 40 + x.length then 1 else 0) ^^^ (if i = 135 then 0x80 else 0) := by
  have hlen : (pre ++ x).length < rate := by simp [rate, hpre]; omega
  rw [getD_padBlock _ hlen (by simp [rate]; omega),
    List.getD_append_right _ _ _ _ (show pre.length ≤ i by omega)]
  simp only [List.length_append, hpre, rate]
  rfl

/-! ## The address lanes -/

/-- Lane `3` of a fresh odd row: cell `2`'s low limb, read big endian under `kp`. -/
def lane3 (f : KeccakFlags) (cells : Fin 9 → E) : UInt64 :=
  if f.kp then byteSwap ((cells 2).limb 0).lane else ((cells 2).limb 0).lane

/-- Lane `4` of a fresh odd row: cell `2`'s high limb plus the immediate, under `shift` `s` divided
by `x^(8 - s)` and read big endian. -/
def lane4 (f : KeccakFlags) (cells : Fin 9 → E) (imm : K) : UInt64 :=
  match f.shift with
  | some s => byteSwap ((((cells 2).limb 1 + imm) * K.inv (g ^ (8 - s.val))).lane)
  | none => ((cells 2).limb 1 + imm).lane

/-- The prefix of a fresh odd row: lanes `0` to `4` are the 40 bytes `pre`'s. -/
structure RowPrefix (f : KeccakFlags) (cells : Fin 9 → E) (imm : K) (pre : List UInt8) : Prop where
  length : pre.length = 40
  lane0 : ((cells 0).limb 1).lane = littleEndianLane pre 0
  lane1 : ((cells 1).limb 0).lane = littleEndianLane pre 1
  lane2 : ((cells 1).limb 1).lane = littleEndianLane pre 2
  lane3 : lane3 f cells = littleEndianLane pre 3
  lane4 : lane4 f cells imm = littleEndianLane pre 4

/-! ## The flags -/

theorem flags_of_start {f : KeccakFlags} (h : f.start = true) :
    f.odd = true ∧ f.cont = false ∧ f.chain = false ∧ f.nodeL = false ∧ f.nodeR = false ∧
      f.dig = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.chain <;> cases hl : f.nodeL <;> cases hr : f.nodeR <;> simp_all

@[simp] theorem limb_zero_E (i : Fin 2) : (0 : E).limb i = 0 := by
  fin_cases i <;> rfl

/-- Cell `c`'s low limb with the immediate added: cell `c`'s. -/
@[simp] theorem withImmediate_limb0 (cells : Fin 9 → E) (imm : K) (c : Fin 9) :
    (withImmediate cells imm c).limb 0 = (cells c).limb 0 := by
  unfold withImmediate
  split
  · exact add_zero _
  · rfl

/-- Cell `c`'s high limb with the immediate added: plus the immediate at cell `2`. -/
@[simp] theorem withImmediate_limb1 (cells : Fin 9 → E) (imm : K) (c : Fin 9) :
    (withImmediate cells imm c).limb 1 = (cells c).limb 1 + if c.val = 2 then imm else 0 := by
  unfold withImmediate
  split
  · rfl
  · exact (add_zero _).symm

/-! ## The two stages of a row's input

`keccakInput` first forms the prefix (the message's state with the address lanes, `prefixState`),
then the value lanes from the previous output and the hinted value (`valueStage`). -/

/-- The message's state with lane `3` under `kp` and lane `4` under `shift`. -/
def prefixState (f : KeccakFlags) (cells : Fin 9 → E) (imm : K) : KeccakState :=
  let s := messageState (withImmediate cells imm) f.odd
  let s := if f.kp then s.set 3 (byteSwap ((cells 2).limb 0).lane) else s
  match f.shift with
  | some sh => s.set 4 (byteSwap (((cells 2).limb 1 + imm) * K.inv (g ^ (8 - sh.val))).lane)
  | none => s

/-- `keccakInput` past the prefix, from the state `s0`. -/
def valueStage (f : KeccakFlags) (cells : Fin 9 → E) (s0 prev : KeccakState) (v : List UInt8) :
    Option KeccakState := do
  let lane := Keccak.lane
  let prevW := valueWindow (outputValue prev)
  let freeW := valueWindow v
  let mut s := s0
  if f.cont then
    s := addStates s prev
  if f.chain || f.nodeL then
    s := (s.set 5 (lane s 5 ^^^ prevW 0)).set 6 (lane s 6 ^^^ prevW 8)
    if f.chain then
      s := s.set 7 (lane s 7 ^^^ prevW 16)
      if f.enc then
        guard (lane s 7 >>> 16 &&& 0xFFFFFFFF = 0)
        s := s.set 7 (lane s 7 ||| (freeW 0 &&& 0xFFFFFFFF) <<< 16)
    else
      guard (((cells 5).limb 0).lane &&& 0xFFFFFFFF = 0)
      s := ((s.set 7 (prevW 16 ||| freeW (-2))).set 8 (freeW 6)).set 9
        (((cells 5).limb 0).lane ^^^ freeW 14)
  if f.start then
    guard (lane s 7 &&& 0xFFFF = 0)
    s := ((s.set 5 (freeW 0)).set 6 (freeW 8)).set 7 (lane s 7 ||| freeW 16)
  if f.nodeR then
    let rest := lane s 7 ^^^ prevW (-2)
    guard (rest &&& 0xFFFF = 0)
    s := ((((s.set 5 (freeW 0)).set 6 (freeW 8)).set 7 (rest ||| freeW 16)).set 8
      (lane s 8 ^^^ prevW 6)).set 9 (lane s 9 ^^^ prevW 14)
  if f.dig then
    guard (lane s 2 &&& 0xFFFF = 0)
    s := ((s.set 0 (freeW 0)).set 1 (freeW 8)).set 2 (lane s 2 ||| freeW 16)
  pure s

theorem keccakInput_stages (f : KeccakFlags) (cells : Fin 9 → E) (imm : K) (prev : KeccakState)
    (v : List UInt8) :
    keccakInput f cells imm prev v = valueStage f cells (prefixState f cells imm) prev v := by
  unfold keccakInput valueStage prefixState
  rcases f.kp with _ | _ <;> rcases f.shift with _ | sh <;> rfl

/-! ## The payloads -/

/-- The lanes of a state below a payload: lanes `0` to `4` the prefix's, the cells' constant lanes
from `10` to `15` zero, lane `16` the closing `0x80`, the capacity zero. -/
structure BelowPayload (S : KeccakState) (pre : List UInt8) : Prop where
  pre : ∀ l < 5, Keccak.lane S l = littleEndianLane pre l
  zero : ∀ l, 10 ≤ l → l < 16 → Keccak.lane S l = 0
  last : Keccak.lane S 16 = 0x8000000000000000
  cap : ∀ l, 17 ≤ l → l < 25 → Keccak.lane S l = 0

/-- Byte `i` of the padded block of `pre ‖ x` past the 40-byte prefix. -/
def padByte (x : List UInt8) (i : ℕ) : UInt8 :=
  x.getD (i - 40) 0 ^^^ (if i = 40 + x.length then 1 else 0) ^^^ (if i = 135 then 0x80 else 0)

theorem byteOf_leLane_padBlock {pre x : List UInt8} (hpre : pre.length = 40) (hx : x.length < 40)
    {l : ℕ} (hl : 5 ≤ l) (hl' : l < 17) {k : ℕ} (hk : k < 8) :
    byteOf (littleEndianLane (padBlock (pre ++ x)) l) k = padByte x (8 * l + k) := by
  rw [byteOf_leLane _ _ hk, getD_padBlock_payload hpre (by omega) (by omega) (by omega)]
  rfl

/-- The padding's bytes past `80`: zero but the closing `0x80`. -/
theorem padByte_high {x : List UInt8} (hx : x.length < 40) {i : ℕ} (hi : 80 ≤ i) :
    padByte x i = if i = 135 then 0x80 else 0 := by
  unfold padByte
  rw [List.getD_eq_default _ _ (by omega)]
  simp [show ¬ i = 40 + x.length by omega]

/-- The lanes past `9` of a state below a payload are the padded block's. -/
theorem lane_high_padBlock {S : KeccakState} {pre x : List UInt8} (hS : BelowPayload S pre)
    (hpre : pre.length = 40) (hx : x.length < 40) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 17) :
    Keccak.lane S l = littleEndianLane (padBlock (pre ++ x)) l := by
  apply eq_of_bytes
  intro k hk
  rw [byteOf_leLane_padBlock hpre hx (by omega) hl' hk, padByte_high hx (by omega)]
  interval_cases l
  all_goals first | rw [hS.last] | rw [hS.zero _ (by norm_num) (by norm_num)]
  all_goals interval_cases k <;> simp

/-- **A payload in lanes `5` to `7`**, lanes `8` and `9` zero: the state is the padded block of
`pre ‖ x` when the three lanes' bytes are its. -/
theorem payload3 {S : KeccakState} {pre x : List UInt8} (hS : BelowPayload S pre)
    (hpre : pre.length = 40) (hx : x.length < 40) (h8 : Keccak.lane S 8 = 0)
    (h9 : Keccak.lane S 9 = 0) {L5 L6 L7 : UInt64}
    (b5 : ∀ k < 8, byteOf L5 k = padByte x (8 * 5 + k)) (b6 : ∀ k < 8, byteOf L6 k = padByte x (8 * 6 + k))
    (b7 : ∀ k < 8, byteOf L7 k = padByte x (8 * 7 + k)) (b8 : ∀ k < 8, padByte x (8 * 8 + k) = 0)
    (b9 : ∀ k < 8, padByte x (8 * 9 + k) = 0) (h5 : 5 < 25) (h6 : 6 < 25) (h7 : 7 < 25) :
    ((S.set 5 L5 h5).set 6 L6 h6).set 7 L7 h7 = xorRate zeroState (padBlock (pre ++ x)) := by
  apply eq_xorRate_zeroState
  · intro l hl
    by_cases hl5 : l < 5
    · rw [leLane_padBlock_prefix hpre (by omega) hl5]
      simp only [lane_vset, show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 by omega, ↓reduceIte, hS.pre l hl5]
    by_cases hl10 : 10 ≤ l
    · simp only [lane_vset, show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 by omega, ↓reduceIte]
      exact lane_high_padBlock hS hpre hx hl10 hl
    apply eq_of_bytes
    intro k hk
    rw [byteOf_leLane_padBlock hpre hx (by omega) hl hk]
    interval_cases l
    · simpa [lane_vset] using b5 k hk
    · simpa [lane_vset] using b6 k hk
    · simpa [lane_vset] using b7 k hk
    · simpa [lane_vset, h8] using (b8 k hk).symm
    · simpa [lane_vset, h9] using (b9 k hk).symm
  · intro l hl hl'
    simp only [lane_vset, show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 by omega, ↓reduceIte, hS.cap l hl hl']

/-- **A payload in lanes `5` to `9`**: the state is the padded block of `pre ‖ x` when the five
lanes' bytes are its. -/
theorem payload5 {S : KeccakState} {pre x : List UInt8} (hS : BelowPayload S pre)
    (hpre : pre.length = 40) (hx : x.length < 40) {L5 L6 L7 L8 L9 : UInt64}
    (b5 : ∀ k < 8, byteOf L5 k = padByte x (8 * 5 + k)) (b6 : ∀ k < 8, byteOf L6 k = padByte x (8 * 6 + k))
    (b7 : ∀ k < 8, byteOf L7 k = padByte x (8 * 7 + k)) (b8 : ∀ k < 8, byteOf L8 k = padByte x (8 * 8 + k))
    (b9 : ∀ k < 8, byteOf L9 k = padByte x (8 * 9 + k)) (h5 : 5 < 25) (h6 : 6 < 25) (h7 : 7 < 25)
    (h8 : 8 < 25) (h9 : 9 < 25) :
    ((((S.set 5 L5 h5).set 6 L6 h6).set 7 L7 h7).set 8 L8 h8).set 9 L9 h9 =
      xorRate zeroState (padBlock (pre ++ x)) := by
  apply eq_xorRate_zeroState
  · intro l hl
    by_cases hl5 : l < 5
    · rw [leLane_padBlock_prefix hpre (by omega) hl5]
      simp only [lane_vset, show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 8 ∧ l ≠ 9 by omega, ↓reduceIte,
        hS.pre l hl5]
    by_cases hl10 : 10 ≤ l
    · simp only [lane_vset, show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 8 ∧ l ≠ 9 by omega, ↓reduceIte]
      exact lane_high_padBlock hS hpre hx hl10 hl
    apply eq_of_bytes
    intro k hk
    rw [byteOf_leLane_padBlock hpre hx (by omega) hl hk]
    interval_cases l
    · simpa [lane_vset] using b5 k hk
    · simpa [lane_vset] using b6 k hk
    · simpa [lane_vset] using b7 k hk
    · simpa [lane_vset] using b8 k hk
    · simpa [lane_vset] using b9 k hk
  · intro l hl hl'
    simp only [lane_vset, show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 8 ∧ l ≠ 9 by omega, ↓reduceIte,
      hS.cap l hl hl']

/-! ## The prefix stage of a fresh odd row -/

/-- The message cells past the prefix of a fresh odd row: cell `3` zero (a cell a flag skips is
`0`), cell `4` the number `c4`, cell `5` the number `c5`, cells `6` and `7` zero, cell `8` the
closing `0x80`. -/
structure OddTail (cells : Fin 9 → E) (c4 c5 : ℕ) : Prop where
  cell3 : cells 3 = 0
  cell4 : cells 4 = E.ofLimbs (K.ofBits c4) 0
  cell5 : cells 5 = E.ofLimbs (K.ofBits c5) 0
  cell6 : cells 6 = 0
  cell7 : cells 7 = 0
  cell8 : cells 8 = E.ofLimbs 0 (K.ofBits (2 ^ 63))

theorem lane_prefixState_low {f : KeccakFlags} (hodd : f.odd = true) {cells : Fin 9 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) {l : ℕ} (hl : l < 5) :
    Keccak.lane (prefixState f cells imm) l = littleEndianLane pre l := by
  have h3 := hp.lane3
  have h4 := hp.lane4
  unfold lane3 at h3
  unfold lane4 at h4
  unfold prefixState
  rcases hk : f.kp with _ | _ <;> rcases hsh : f.shift with _ | sh <;>
    simp only [hk, hsh, hodd, ↓reduceIte, Bool.false_eq_true] at h3 h4 ⊢ <;>
    interval_cases l <;>
    simp [lane_vset, lane_messageState_odd, h3, h4, hp.lane0, hp.lane1, hp.lane2]

theorem lane_prefixState_high {f : KeccakFlags} (hodd : f.odd = true) {cells : Fin 9 → E}
    {imm : K} {c4 c5 : ℕ} (ht : OddTail cells c4 c5) {l : ℕ} (hl : 5 ≤ l) :
    Keccak.lane (prefixState f cells imm) l =
      if l = 7 then (K.ofBits c4).lane else if l = 9 then (K.ofBits c5).lane
      else if l = 16 then 0x8000000000000000 else 0 := by
  have e : Keccak.lane (prefixState f cells imm) l =
      Keccak.lane (messageState (withImmediate cells imm) true) l := by
    unfold prefixState
    rcases f.kp with _ | _ <;> rcases f.shift with _ | sh <;>
      simp [lane_vset, hodd, show l ≠ 3 ∧ l ≠ 4 by omega]
  rw [e, lane_messageState_odd]
  by_cases h17 : l < 17
  · rw [dite_eq_left_of_eq_true (eq_true h17)]
    interval_cases l <;>
      simp [ht.cell3, ht.cell4, ht.cell5, ht.cell6, ht.cell7, ht.cell8, K.ofBits]
  · simp [h17, show l ≠ 7 ∧ l ≠ 9 ∧ l ≠ 16 by omega]

theorem belowPayload_prefixState {f : KeccakFlags} (hodd : f.odd = true) {cells : Fin 9 → E}
    {imm : K} {pre : List UInt8} (hp : RowPrefix f cells imm pre) {c4 c5 : ℕ}
    (ht : OddTail cells c4 c5) : BelowPayload (prefixState f cells imm) pre where
  pre _ hl := lane_prefixState_low hodd hp hl
  zero l hl hl' := by
    rw [lane_prefixState_high hodd ht (by omega)]; simp [show l ≠ 7 ∧ l ≠ 9 ∧ l ≠ 16 by omega]
  last := by rw [lane_prefixState_high hodd ht (by omega)]; simp
  cap l hl hl' := by
    rw [lane_prefixState_high hodd ht (by omega)]; simp [show l ≠ 7 ∧ l ≠ 9 ∧ l ≠ 16 by omega]

theorem flags_of_chain {f : KeccakFlags} (h : f.chain = true) :
    f.odd = true ∧ f.cont = false ∧ f.start = false ∧ f.nodeL = false ∧ f.nodeR = false ∧
      f.dig = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.start <;> cases hl : f.nodeL <;> cases hr : f.nodeR <;> simp_all

theorem flags_of_nodeL {f : KeccakFlags} (h : f.nodeL = true) :
    f.odd = true ∧ f.cont = false ∧ f.start = false ∧ f.chain = false ∧ f.nodeR = false ∧
      f.dig = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.start <;> cases hl : f.chain <;> cases hr : f.nodeR <;> simp_all

theorem flags_of_nodeR {f : KeccakFlags} (h : f.nodeR = true) :
    f.odd = true ∧ f.cont = false ∧ f.start = false ∧ f.chain = false ∧ f.nodeL = false ∧
      f.dig = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.start <;> cases hl : f.chain <;> cases hr : f.nodeL <;> simp_all

/-! ## The rows -/

/-- **A `start` row hashes the prefix and the hinted value**: the input state of a fresh odd row
with `start`, prefix `pre` and the padding `0x01` at byte `58` (cell `4`), is the padded block of
`pre ‖ v`. -/
theorem keccakInput_start {f : KeccakFlags} (hs : f.start = true) {cells : Fin 9 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) (ht : OddTail cells (2 ^ 16) 0)
    (prev : KeccakState) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm prev v = some (xorRate zeroState (padBlock (pre ++ v))) := by
  obtain ⟨hodd, hcont, hch, hl, hr, hd, -⟩ := flags_of_start hs
  have hB := belowPayload_prefixState hodd hp ht
  have hh := fun l (h : 5 ≤ l) ↦ lane_prefixState_high (f := f) (imm := imm) hodd ht h
  rw [keccakInput_stages]
  generalize prefixState f cells imm = S at hB hh
  unfold valueStage
  simp only [hs, hcont, hch, hl, hr, hd, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  simp [hh 7 (by norm_num), K.ofBits, guard]
  refine payload3 hB hp.length (by omega) (by simpa [K.ofBits] using hh 8 (by norm_num))
    (by simpa [K.ofBits] using hh 9 (by norm_num)) ?_ ?_ ?_ ?_ ?_ _ _ _ <;>
    intro k hk <;> interval_cases k <;> simp [padByte, byteOf_valueWindow, hv]

/-- **A `chain` row hashes the prefix and the previous output's value**. -/
theorem keccakInput_chain {f : KeccakFlags} (hs : f.chain = true) (he : f.enc = false)
    {cells : Fin 9 → E} {imm : K} {pre : List UInt8} (hp : RowPrefix f cells imm pre)
    (ht : OddTail cells (2 ^ 16) 0) (prev : KeccakState) (v : List UInt8) :
    keccakInput f cells imm prev v =
      some (xorRate zeroState (padBlock (pre ++ outputValue prev))) := by
  obtain ⟨hodd, hcont, hst, hl, hr, hd⟩ := flags_of_chain hs
  have hB := belowPayload_prefixState hodd hp ht
  have hh := fun l (h : 5 ≤ l) ↦ lane_prefixState_high (f := f) (imm := imm) hodd ht h
  rw [keccakInput_stages]
  generalize prefixState f cells imm = S at hB hh
  unfold valueStage
  simp only [hs, he, hcont, hst, hl, hr, hd, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    ]
  simp [lane_vset, hh 5 (by norm_num), hh 6 (by norm_num), hh 7 (by norm_num), K.ofBits]
  refine payload3 hB hp.length (by simp) (by simpa [K.ofBits] using hh 8 (by norm_num))
    (by simpa [K.ofBits] using hh 9 (by norm_num)) ?_ ?_ ?_ ?_ ?_ _ _ _ <;>
    intro k hk <;> interval_cases k <;> simp [padByte, byteOf_valueWindow]

theorem guard_enc (u : List UInt8) :
    (0x1000000000000 ^^^ valueWindow u 16) >>> 16 &&& 4294967295 = 0 := by
  apply eq_of_bytes
  intro k hk
  interval_cases k <;> simp [byteOf_shiftRight', byteOf_valueWindow]

theorem guard_nodeR (u : List UInt8) : valueWindow u (-2) &&& 65535 = 0 := by
  apply eq_of_bytes
  intro k hk
  interval_cases k <;> simp [byteOf_valueWindow]

/-- **An encoding row hashes the prefix, the previous output's value and the hinted counter**: a
`chain` row with `enc`, the padding `0x01` at byte `62` (cell `4`), hashes `pre ‖ value ‖ c` with
`c` the hinted value's first four bytes. -/
theorem keccakInput_enc {f : KeccakFlags} (hs : f.chain = true) (he : f.enc = true)
    {cells : Fin 9 → E} {imm : K} {pre : List UInt8} (hp : RowPrefix f cells imm pre)
    (ht : OddTail cells (2 ^ 48) 0) (prev : KeccakState) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm prev v =
      some (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v.take 4)))) := by
  obtain ⟨hodd, hcont, hst, hl, hr, hd⟩ := flags_of_chain hs
  have hB := belowPayload_prefixState hodd hp ht
  have hh := fun l (h : 5 ≤ l) ↦ lane_prefixState_high (f := f) (imm := imm) hodd ht h
  rw [keccakInput_stages]
  generalize prefixState f cells imm = S at hB hh
  unfold valueStage
  simp only [hs, he, hcont, hst, hl, hr, hd, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    ]
  simp [lane_vset, hh 5 (by norm_num), hh 6 (by norm_num), hh 7 (by norm_num), K.ofBits, guard,
    guard_enc]
  refine payload3 hB hp.length (by simp [hv]) (by simpa [K.ofBits] using hh 8 (by norm_num))
    (by simpa [K.ofBits] using hh 9 (by norm_num)) ?_ ?_ ?_ ?_ ?_ _ _ _ <;>
    intro k hk <;> interval_cases k <;>
    simp [padByte, byteOf_valueWindow, byteOf_shiftLeft', hv,
      List.getD_eq_getElem?_getD]

/-- **A `nodeL` row hashes the prefix, the previous output's value, then the hinted sibling**. -/
theorem keccakInput_nodeL {f : KeccakFlags} (hs : f.nodeL = true) {cells : Fin 9 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) (ht : OddTail cells 0 (2 ^ 32))
    (prev : KeccakState) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm prev v =
      some (xorRate zeroState (padBlock (pre ++ (outputValue prev ++ v)))) := by
  obtain ⟨hodd, hcont, hst, hch, hr, hd, he⟩ := flags_of_nodeL hs
  have hB := belowPayload_prefixState hodd hp ht
  have hh := fun l (h : 5 ≤ l) ↦ lane_prefixState_high (f := f) (imm := imm) hodd ht h
  rw [keccakInput_stages]
  generalize prefixState f cells imm = S at hB hh
  unfold valueStage
  simp only [hs, hcont, hst, hch, hr, hd, Bool.false_eq_true, ↓reduceIte,
    Bool.or_true]
  simp [hh 5 (by norm_num), hh 6 (by norm_num), ht.cell5, K.ofBits, guard]
  refine payload5 hB hp.length (by simp [hv]) ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ <;>
    intro k hk <;> interval_cases k <;>
    simp [padByte, byteOf_valueWindow, hv,
      ]

/-- **A `nodeR` row hashes the prefix, the hinted sibling, then the previous output's value**. -/
theorem keccakInput_nodeR {f : KeccakFlags} (hs : f.nodeR = true) {cells : Fin 9 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) (ht : OddTail cells 0 (2 ^ 32))
    (prev : KeccakState) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm prev v =
      some (xorRate zeroState (padBlock (pre ++ (v ++ outputValue prev)))) := by
  obtain ⟨hodd, hcont, hst, hch, hl, hd, he⟩ := flags_of_nodeR hs
  have hB := belowPayload_prefixState hodd hp ht
  have hh := fun l (h : 5 ≤ l) ↦ lane_prefixState_high (f := f) (imm := imm) hodd ht h
  rw [keccakInput_stages]
  generalize prefixState f cells imm = S at hB hh
  unfold valueStage
  simp only [hs, hcont, hst, hch, hl, hd, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    ]
  simp [hh 7 (by norm_num), hh 8 (by norm_num), hh 9 (by norm_num), K.ofBits, guard,
    guard_nodeR]
  refine payload5 hB hp.length (by simp [hv]) ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ <;>
    intro k hk <;> interval_cases k <;>
    simp [padByte, byteOf_valueWindow, hv,
      ]

end
end LeanVM.Guest.B1.Sig
