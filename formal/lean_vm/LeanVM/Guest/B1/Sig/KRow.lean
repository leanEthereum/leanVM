/-
  LeanVM.Guest.B1.Sig.KRow

  A signature scheme's addressed hash as one `KECCAK` row: a fresh odd row over a 40-byte prefix
  and a value from a slot or the hinted value has the hash input's padded block as its input state.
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
lanes read big endian under `kp` and `shift` (`lane3`, `lane4`); a value from a slot, message cells
`3` and `4`, the two cells a row before wrote with `w0`, `w1` and `trunc` (`SlotOf`,
`slotOf_output`: `chain`, `enc`, `nodeL`, `nodeR`), or from the hinted value (`start`, `nodeL`,
`nodeR`, `enc`); the padding from constant cells; the capacity cells zero. Given the prefix's lanes,
the row's input state is the hash input's padded block XORed into the zero state, so its output is
that block's permutation: `keccakInput_start`, `keccakInput_chain`, `keccakInput_enc`,
`keccakInput_nodeL`, `keccakInput_nodeR`.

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

/-! ## The odd layout -/

/-- Lane `l < 25` of the state thirteen cells hold in the odd layout: limb `(l + 1) mod 2` of cell
`(l + 1) / 2`. -/
theorem lane_stateOfCells_odd (cells : Fin 13 → E) {l : ℕ} (hl : l < 25) :
    Keccak.lane (stateOfCells cells true) l =
      ((cells ⟨(l + 1) / 2, by omega⟩).limb ⟨(l + 1) % 2, by omega⟩).lane := by
  simpa [laneCell, laneCellIdx, laneLimb, laneLimbIdx] using lane_stateOfCells cells true ⟨l, hl⟩

/-! ## The address lanes -/

/-- Lane `3` of a fresh odd row: cell `2`'s low limb, read big endian under `kp`. -/
def lane3 (f : KeccakFlags) (cells : Fin 13 → E) : UInt64 :=
  if f.kp then byteSwap ((cells 2).limb 0).lane else ((cells 2).limb 0).lane

/-- Lane `4` of a fresh odd row: cell `2`'s high limb plus the immediate, under `shift` `s` divided
by `x^(8 - s)` and read big endian. -/
def lane4 (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) : UInt64 :=
  match f.shift with
  | some s => byteSwap ((((cells 2).limb 1 + imm) * K.inv (g ^ (8 - s.val))).lane)
  | none => ((cells 2).limb 1 + imm).lane

/-- The prefix of a fresh odd row: lanes `0` to `4` are the 40 bytes `pre`'s, and cell `0`'s low
limb, which holds no lane, is zero. -/
structure RowPrefix (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) (pre : List UInt8) : Prop where
  length : pre.length = 40
  low0 : (cells 0).limb 0 = 0
  lane0 : ((cells 0).limb 1).lane = littleEndianLane pre 0
  lane1 : ((cells 1).limb 0).lane = littleEndianLane pre 1
  lane2 : ((cells 1).limb 1).lane = littleEndianLane pre 2
  lane3 : lane3 f cells = littleEndianLane pre 3
  lane4 : lane4 f cells imm = littleEndianLane pre 4

/-- The cells past the prefix of a fresh odd row: cells `3` and `4` the words `a` and `b` (lanes `5`
to `8`), cell `5` the number `c5` (lane `9`), cells `6` and `7` zero, cell `8` the closing `0x80`, the
capacity cells zero. -/
structure OddTail (cells : Fin 13 → E) (a b : E) (c5 : ℕ) : Prop where
  cell3 : cells 3 = a
  cell4 : cells 4 = b
  cell5 : cells 5 = E.ofLimbs (K.ofBits c5) 0
  cell6 : cells 6 = 0
  cell7 : cells 7 = 0
  cell8 : cells 8 = E.ofLimbs 0 (K.ofBits (2 ^ 63))
  cap : ∀ c : Fin 13, 9 ≤ c.val → cells c = 0

/-- **The 18-byte value `u` in a slot's two cells** `a`, `b`, as a row with `w0`, `w1` and `trunc`
writes its output's value (`slotOf_output`): `a` its bytes `0` to `15`, `b`'s low limb its last two,
`b`'s high limb zero. A row that reads the slot as its message cells `3` and `4` reads `u`. -/
structure SlotOf (a b : E) (u : List UInt8) : Prop where
  length : u.length = 18
  lo : (a.limb 0).lane = valueWindow u 0
  hi : (a.limb 1).lane = valueWindow u 8
  last : (b.limb 0).lane = valueWindow u 16
  zero : b.limb 1 = 0

/-! ## The flags -/

@[simp] theorem limb_zero_E (i : Fin 2) : (0 : E).limb i = 0 := by
  fin_cases i <;> rfl

theorem flags_of_start {f : KeccakFlags} (h : f.start = true) :
    f.odd = true ∧ f.chain = false ∧ f.nodeL = false ∧ f.nodeR = false ∧ f.dig = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.chain <;> cases hl : f.nodeL <;> cases hr : f.nodeR <;> simp_all

theorem flags_of_chain {f : KeccakFlags} (h : f.chain = true) :
    f.odd = true ∧ f.start = false ∧ f.nodeL = false ∧ f.nodeR = false ∧ f.dig = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.start <;> cases hl : f.nodeL <;> cases hr : f.nodeR <;> cases he : f.enc <;> simp_all

theorem flags_of_enc {f : KeccakFlags} (h : f.enc = true) :
    f.odd = true ∧ f.start = false ∧ f.chain = false ∧ f.nodeL = false ∧ f.nodeR = false ∧ f.dig = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.start <;> cases hl : f.nodeL <;> cases hr : f.nodeR <;> cases hch : f.chain <;> simp_all

theorem flags_of_nodeL {f : KeccakFlags} (h : f.nodeL = true) :
    f.odd = true ∧ f.start = false ∧ f.chain = false ∧ f.nodeR = false ∧ f.dig = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.start <;> cases hl : f.chain <;> cases hr : f.nodeR <;> simp_all

theorem flags_of_nodeR {f : KeccakFlags} (h : f.nodeR = true) :
    f.odd = true ∧ f.start = false ∧ f.chain = false ∧ f.nodeL = false ∧ f.dig = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases hc : f.start <;> cases hl : f.chain <;> cases hr : f.nodeL <;> simp_all

/-- Cell `c`'s low limb with the immediate added: cell `c`'s. -/
@[simp] theorem withImmediate_limb0 (cells : Fin 13 → E) (imm : K) (c : Fin 13) :
    (withImmediate cells imm c).limb 0 = (cells c).limb 0 := by
  unfold withImmediate
  split
  · exact add_zero _
  · rfl

/-- Cell `c`'s high limb with the immediate added: plus the immediate at cell `2`. -/
@[simp] theorem withImmediate_limb1 (cells : Fin 13 → E) (imm : K) (c : Fin 13) :
    (withImmediate cells imm c).limb 1 = (cells c).limb 1 + if c.val = 2 then imm else 0 := by
  unfold withImmediate
  split
  · rfl
  · exact (add_zero _).symm

/-! ## The two stages of a row's input

`keccakInput` first forms the prefix (the cells' state with the address lanes, `prefixState`),
then the value lanes from the hinted value and the padding (`valueStage`). -/

/-- The cells' state with lane `3` under `kp` and lane `4` under `shift`. -/
def prefixState (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) : KeccakState :=
  let s := stateOfCells (withImmediate cells imm) f.odd
  let s := if f.kp then s.set 3 (byteSwap ((cells 2).limb 0).lane) else s
  match f.shift with
  | some sh => s.set 4 (byteSwap (((cells 2).limb 1 + imm) * K.inv (g ^ (8 - sh.val))).lane)
  | none => s

/-- `keccakInput` past the prefix, from the state `s0`. -/
def valueStage (f : KeccakFlags) (s0 : KeccakState) (v : List UInt8) : Option KeccakState := do
  let lane := Keccak.lane
  let freeW := valueWindow v
  let mut s := s0
  if f.start then
    guard (lane s 7 &&& 0xFFFF = 0)
    s := ((s.set 5 (freeW 0)).set 6 (freeW 8)).set 7 (lane s 7 ||| freeW 16)
  if f.chain then
    s := s.set 7 (lane s 7 ^^^ (1 : UInt64) <<< 16)
  if f.enc then
    let rest := lane s 7 ^^^ (1 : UInt64) <<< 48
    guard (rest &&& 0x0000FFFFFFFF0000 = 0)
    s := s.set 7 (rest ||| (freeW 0 &&& 0xFFFFFFFF) <<< 16)
  if f.nodeL || f.nodeR then
    guard (lane s 8 = 0)
    guard (lane s 9 &&& 0xFFFFFFFF = 0)
  if f.nodeL then
    guard (lane s 7 >>> 16 = 0)
    s := ((s.set 7 (lane s 7 ||| freeW (-2))).set 8 (freeW 6)).set 9 (lane s 9 ||| freeW 14)
  if f.nodeR then
    let (r0, r1, r2) := (lane s 5, lane s 6, lane s 7)
    guard (r2 >>> 16 = 0)
    s := ((((s.set 5 (freeW 0)).set 6 (freeW 8)).set 7 (r0 <<< 16 ||| freeW 16)).set 8
      (r0 >>> 48 ||| r1 <<< 16)).set 9 (lane s 9 ||| r1 >>> 48 ||| r2 <<< 16)
  if f.dig then
    guard (lane s 2 &&& 0xFFFF = 0)
    s := ((s.set 0 (freeW 0)).set 1 (freeW 8)).set 2 (lane s 2 ||| freeW 16)
  pure s

theorem keccakInput_stages (f : KeccakFlags) (cells : Fin 13 → E) (imm : K) (v : List UInt8)
    (h0 : (cells 0).limb 0 = 0) :
    keccakInput f cells imm v = valueStage f (prefixState f cells imm) v := by
  unfold keccakInput valueStage prefixState
  rcases f with ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw, enc⟩, hv⟩
  rw [h0]
  cases kp <;> cases shift <;> cases sw <;> rfl

/-! ## The payloads -/

/-- The lanes of a state below a payload: lanes `0` to `4` the prefix's, lanes `10` to `15` zero,
lane `16` the closing `0x80`, the capacity zero. -/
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

/-- **A payload in lanes `5` to `9`**: a state below a payload is the padded block of `pre ‖ x`
when the five lanes' bytes are its. -/
theorem payload {S : KeccakState} {pre x : List UInt8} (hS : BelowPayload S pre)
    (hpre : pre.length = 40) (hx : x.length < 40)
    (b : ∀ l, 5 ≤ l → l < 10 → ∀ k < 8, byteOf (Keccak.lane S l) k = padByte x (8 * l + k)) :
    S = xorRate zeroState (padBlock (pre ++ x)) := by
  apply eq_xorRate_zeroState
  · intro l hl
    by_cases hl5 : l < 5
    · rw [leLane_padBlock_prefix hpre (by omega) hl5, hS.pre l hl5]
    by_cases hl10 : 10 ≤ l
    · exact lane_high_padBlock hS hpre hx hl10 hl
    apply eq_of_bytes
    intro k hk
    rw [byteOf_leLane_padBlock hpre hx (by omega) hl hk]
    exact b l (by omega) (by omega) k hk
  · exact hS.cap

/-! ## The prefix stage of a fresh odd row -/

theorem lane_prefixState_low {f : KeccakFlags} (hodd : f.odd = true) {cells : Fin 13 → E} {imm : K}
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
    simp [lane_vset, lane_stateOfCells_odd, h3, h4, hp.lane0, hp.lane1, hp.lane2]

/-- A fresh odd row's lanes past the prefix (`OddTail`): cells `3` and `4` the words `a`, `b`, lane
`9` the number `c5`, lane `16` the closing `0x80`, the rest zero. -/
def highLane (a b : E) (c5 : ℕ) (l : ℕ) : UInt64 :=
  if l = 5 then (a.limb 0).lane else if l = 6 then (a.limb 1).lane
  else if l = 7 then (b.limb 0).lane else if l = 8 then (b.limb 1).lane
  else if l = 9 then (K.ofBits c5).lane else if l = 16 then 0x8000000000000000 else 0

/-- The lanes of a fresh odd row's prefix stage: the prefix's below `5`, `highLane` from `5`. -/
structure PrefixLanes (S : KeccakState) (pre : List UInt8) (a b : E) (c5 : ℕ) : Prop where
  low : ∀ l < 5, Keccak.lane S l = littleEndianLane pre l
  high : ∀ l, 5 ≤ l → Keccak.lane S l = highLane a b c5 l

theorem lane_prefixState_high {f : KeccakFlags} (hodd : f.odd = true) {cells : Fin 13 → E}
    {imm : K} {a b : E} {c5 : ℕ} (ht : OddTail cells a b c5) {l : ℕ} (hl : 5 ≤ l) :
    Keccak.lane (prefixState f cells imm) l = highLane a b c5 l := by
  have e : Keccak.lane (prefixState f cells imm) l =
      Keccak.lane (stateOfCells (withImmediate cells imm) true) l := by
    unfold prefixState
    rcases f.kp with _ | _ <;> rcases f.shift with _ | sh <;>
      simp [lane_vset, hodd, show l ≠ 3 ∧ l ≠ 4 by omega]
  rw [e]
  unfold highLane
  by_cases h25 : l < 25
  · rw [lane_stateOfCells_odd _ h25]
    have h9 : cells 9 = 0 := ht.cap 9 (by decide)
    have h10 : cells 10 = 0 := ht.cap 10 (by decide)
    have h11 : cells 11 = 0 := ht.cap 11 (by decide)
    have h12 : cells 12 = 0 := ht.cap 12 (by decide)
    interval_cases l <;>
      simp [ht.cell3, ht.cell4, ht.cell5, ht.cell6, ht.cell7, ht.cell8, K.ofBits, h9, h10, h11, h12]
  · simp [Keccak.lane, Array.getD_eq_getD_getElem?, show ¬ l < 25 from h25,
      show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 8 ∧ l ≠ 9 ∧ l ≠ 16 by omega]

theorem prefixLanes_prefixState {f : KeccakFlags} (hodd : f.odd = true) {cells : Fin 13 → E}
    {imm : K} {pre : List UInt8} (hp : RowPrefix f cells imm pre) {a b : E} {c5 : ℕ}
    (ht : OddTail cells a b c5) : PrefixLanes (prefixState f cells imm) pre a b c5 :=
  ⟨fun _ hl => lane_prefixState_low hodd hp hl, fun _ hl => lane_prefixState_high hodd ht hl⟩

/-- A state below a payload: a prefix stage's lanes below `5` and from `10` on. -/
theorem belowPayload_set {S T : KeccakState} {pre : List UInt8} {a b : E} {c5 : ℕ}
    (hS : PrefixLanes S pre a b c5) (hT : ∀ l, (l < 5 ∨ 10 ≤ l) → Keccak.lane T l = Keccak.lane S l) :
    BelowPayload T pre where
  pre l hl := by rw [hT l (Or.inl hl)]; exact hS.low l hl
  zero l hl hl' := by
    rw [hT l (Or.inr hl), hS.high l (by omega), highLane]
    simp [show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 8 ∧ l ≠ 9 ∧ l ≠ 16 by omega]
  last := by rw [hT 16 (Or.inr (by omega)), hS.high 16 (by omega)]; rfl
  cap l hl hl' := by
    rw [hT l (Or.inr (by omega)), hS.high l (by omega), highLane]
    simp [show l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 8 ∧ l ≠ 9 ∧ l ≠ 16 by omega]

/-! ## A slot -/

/-- The bytes of an output's value: its lanes' bytes. -/
theorem getD_outputValue (o : KeccakState) {i : ℕ} (hi : i < 18) :
    (outputValue o).getD i 0 = byteOf (Keccak.lane o (i / 8)) (i % 8) := by
  unfold outputValue
  interval_cases i <;> rfl

theorem getElem_outputValue (o : KeccakState) (i : ℕ) (hi : i < (outputValue o).length) :
    (outputValue o)[i] = byteOf (Keccak.lane o (i / 8)) (i % 8) := by
  have h := getD_outputValue o (show i < 18 by simpa using hi)
  rwa [List.getD_eq_getElem _ _ hi] at h

/-- **A slot holds its producer's value**: a row's first output cell and its truncated second hold
its output's value (`outputValue`). -/
theorem slotOf_output (o : KeccakState) :
    SlotOf (firstOutputCell o) (secondOutputCell true o) (outputValue o) where
  length := length_outputValue o
  lo := by
    apply eq_of_bytes; intro k hk
    interval_cases k <;> simp [firstOutputCell, byteOf_valueWindow, getElem_outputValue]
  hi := by
    apply eq_of_bytes; intro k hk
    interval_cases k <;> simp [firstOutputCell, byteOf_valueWindow, getElem_outputValue]
  last := by
    apply eq_of_bytes; intro k hk
    interval_cases k <;> simp [secondOutputCell, byteOf_valueWindow, getElem_outputValue]
  zero := by simp [secondOutputCell]

/-! ## The rows

Each row lemma: the row's input is `valueStage` of its prefix stage (`keccakInput_stages`), whose
lanes `PrefixLanes` gives; the flags' writes leave the lanes below `5` and from `10` on as they are
(`belowPayload_set`), and set lanes `5` to `9` to the payload's bytes (`payload`). -/

/-- Lane writes outside lanes `5` to `9`: none. -/
macro "sets_out" : tactic =>
  `(tactic| (intro l hl; simp only [lane_vset]; split_ifs <;> first | rfl | omega))

/-- **A `start` row hashes the prefix and the hinted value**: the input state of a fresh odd row
with `start`, prefix `pre` and the padding `0x01` at byte `58` (cell `4`), is the padded block of
`pre ‖ v`. -/
theorem keccakInput_start {f : KeccakFlags} (hs : f.start = true) {cells : Fin 13 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre)
    (ht : OddTail cells 0 (E.ofLimbs (K.ofBits (2 ^ 16)) 0) 0) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm v = some (xorRate zeroState (padBlock (pre ++ v))) := by
  obtain ⟨hodd, hch, hl, hr, hd, he⟩ := flags_of_start hs
  have hP := prefixLanes_prefixState hodd hp ht
  rw [keccakInput_stages _ _ _ _ hp.low0]
  generalize prefixState f cells imm = S at hP
  have g7 : Keccak.lane S 7 &&& 0xFFFF = 0 := by rw [hP.high 7 (by omega)]; simp [highLane, K.ofBits]
  unfold valueStage
  simp only [hs, hch, hl, hr, hd, he, Bool.or_false, Bool.false_eq_true, ↓reduceIte, guard, g7,
    pure_bind]
  refine congrArg some (payload (belowPayload_set hP (by sets_out)) hp.length (by omega) ?_)
  intro l hl hl' k hk
  interval_cases l <;> interval_cases k <;>
    simp [lane_vset, hP.high, highLane, padByte, byteOf_valueWindow, hv, K.ofBits]

/-- **A `chain` row hashes the prefix and the slot's value**. -/
theorem keccakInput_chain {f : KeccakFlags} (hs : f.chain = true) {cells : Fin 13 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) {a b : E} {u : List UInt8} (hu : SlotOf a b u) (ht : OddTail cells a b 0) (v : List UInt8) :
    keccakInput f cells imm v = some (xorRate zeroState (padBlock (pre ++ u))) := by
  obtain ⟨hodd, hst, hl, hr, hd, he⟩ := flags_of_chain hs
  have hP := prefixLanes_prefixState hodd hp ht
  rw [keccakInput_stages _ _ _ _ hp.low0]
  generalize prefixState f cells imm = S at hP
  unfold valueStage
  simp only [hs, he, hst, hl, hr, hd, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  refine congrArg some (payload (belowPayload_set hP (by sets_out)) hp.length (by simp [hu.length]) ?_)
  intro l hl hl' k hk
  interval_cases l <;> interval_cases k <;>
    simp [lane_vset, hP.high, highLane, hu.lo, hu.hi, hu.last, hu.zero, padByte, byteOf_valueWindow,
      hu.length, K.ofBits]

/-- **An encoding row hashes the prefix, the slot's value and the hinted counter**: with `enc`, the
padding `0x01` at byte `62`, it hashes `pre ‖ u ‖ c` with `c` the hinted value's first four bytes. -/
theorem keccakInput_enc {f : KeccakFlags} (he : f.enc = true) {cells : Fin 13 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) {a b : E} {u : List UInt8} (hu : SlotOf a b u)
    (ht : OddTail cells a b 0) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm v = some (xorRate zeroState (padBlock (pre ++ (u ++ v.take 4)))) := by
  obtain ⟨hodd, hst, hch, hl, hr, hd⟩ := flags_of_enc he
  have hP := prefixLanes_prefixState hodd hp ht
  rw [keccakInput_stages _ _ _ _ hp.low0]
  generalize prefixState f cells imm = S at hP
  have g : (Keccak.lane S 7 ^^^ (1 : UInt64) <<< 48) &&& 0x0000FFFFFFFF0000 = 0 := by
    apply eq_of_bytes; intro k hk
    rw [hP.high 7 (by omega)]
    interval_cases k <;> simp [highLane, hu.last, byteOf_valueWindow]
  unfold valueStage
  simp only [he, hst, hch, hl, hr, hd, Bool.or_false, Bool.false_eq_true, ↓reduceIte, guard, g,
    pure_bind]
  refine congrArg some (payload (belowPayload_set hP (by sets_out)) hp.length (by simp [hu.length, hv]) ?_)
  intro l hl hl' k hk
  interval_cases l <;> interval_cases k <;>
    simp [lane_vset, hP.high, highLane, hu.lo, hu.hi, hu.last, hu.zero, padByte, byteOf_valueWindow,
      hu.length, hv, byteOf_shiftLeft', K.ofBits, List.getD_eq_getElem?_getD]

/-- Under `nodeL` or `nodeR`, the guards on lanes `8` and `9`. -/
theorem node_guards {S : KeccakState} {pre : List UInt8} {a b : E} {u : List UInt8}
    (hP : PrefixLanes S pre a b (2 ^ 32)) (hu : SlotOf a b u) :
    Keccak.lane S 8 = 0 ∧ Keccak.lane S 9 &&& 0xFFFFFFFF = 0 ∧ Keccak.lane S 7 >>> 16 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hP.high 8 (by omega)]; simp [highLane, hu.zero]
  · rw [hP.high 9 (by omega)]; simp [highLane, K.ofBits]
  · apply eq_of_bytes; intro k hk
    rw [hP.high 7 (by omega)]
    interval_cases k <;> simp [highLane, hu.last, byteOf_shiftRight', byteOf_valueWindow]

/-- **A `nodeL` row hashes the prefix, the slot's value, then the hinted sibling**. -/
theorem keccakInput_nodeL {f : KeccakFlags} (hs : f.nodeL = true) {cells : Fin 13 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) {a b : E} {u : List UInt8} (hu : SlotOf a b u)
    (ht : OddTail cells a b (2 ^ 32)) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm v = some (xorRate zeroState (padBlock (pre ++ (u ++ v)))) := by
  obtain ⟨hodd, hst, hch, hr, hd, he⟩ := flags_of_nodeL hs
  have hP := prefixLanes_prefixState hodd hp ht
  rw [keccakInput_stages _ _ _ _ hp.low0]
  generalize prefixState f cells imm = S at hP
  obtain ⟨g8, g9, g7⟩ := node_guards hP hu
  unfold valueStage
  simp only [hs, hst, hch, hr, hd, he, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    guard, g8, g9, g7, pure_bind]
  refine congrArg some (payload (belowPayload_set hP (by sets_out)) hp.length (by simp [hu.length, hv]) ?_)
  intro l hl hl' k hk
  interval_cases l <;> interval_cases k <;>
    simp [lane_vset, hP.high, highLane, hu.lo, hu.hi, hu.last, padByte, byteOf_valueWindow,
      hu.length, hv, K.ofBits, List.getD_eq_getElem?_getD]

/-- **A `nodeR` row hashes the prefix, the hinted sibling, then the slot's value**. -/
theorem keccakInput_nodeR {f : KeccakFlags} (hs : f.nodeR = true) {cells : Fin 13 → E} {imm : K}
    {pre : List UInt8} (hp : RowPrefix f cells imm pre) {a b : E} {u : List UInt8} (hu : SlotOf a b u)
    (ht : OddTail cells a b (2 ^ 32)) {v : List UInt8} (hv : v.length = 18) :
    keccakInput f cells imm v = some (xorRate zeroState (padBlock (pre ++ (v ++ u)))) := by
  obtain ⟨hodd, hst, hch, hl, hd, he⟩ := flags_of_nodeR hs
  have hP := prefixLanes_prefixState hodd hp ht
  rw [keccakInput_stages _ _ _ _ hp.low0]
  generalize prefixState f cells imm = S at hP
  obtain ⟨g8, g9, g7⟩ := node_guards hP hu
  unfold valueStage
  simp only [hs, hst, hch, hl, hd, he, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
    guard, g8, g9, g7, pure_bind]
  refine congrArg some (payload (belowPayload_set hP (by sets_out)) hp.length (by simp [hu.length, hv]) ?_)
  intro l hl hl' k hk
  interval_cases l <;> interval_cases k <;>
    simp [lane_vset, hP.high, highLane, hu.lo, hu.hi, hu.last, padByte, byteOf_valueWindow,
      hu.length, hv, byteOf_shiftLeft', byteOf_shiftRight', K.ofBits, List.getD_eq_getElem?_getD]

end
end LeanVM.Guest.B1.Sig
