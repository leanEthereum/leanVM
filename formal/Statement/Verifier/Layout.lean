module

public import Statement.Verifier.Multilinear
public import Statement.LeanIsa
public import Statement.LeanVmVerifier

/-!
# The verifier's layout

The bus's constants, the instruction tables (their columns, bus flushes and constraints,
`doc/leanvm`, `sec:tables`), and the layout the verifier derives from the bytecode and the
announced sizes (`buildLayout`): each side's bus blocks and every column's place in the stack.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics

/-! ### Constants -/

/-- The bus communicates tuples of `2^busBits` field elements. -/
def busBits : Nat := 4

/-- The columns no instruction table owns, first in the global numbering. -/
def globalColumnCount : Nat := 6

/-- Global column `memory0`, the memory's limb `0`; then `memory1` and `memory2`, its limbs `1`
and `2`, `memoryFinalCounters` and `bytecodeFinalCounters`. -/
def memory0 : Nat := 0
def memory1 : Nat := 1
def memory2 : Nat := 2
def memoryFinalCounters : Nat := 3
def bytecodeFinalCounters : Nat := 4
/-- Global column `QKECCAK`, the Keccak reduction's committed column: per step, its input state's
lanes and the state after every `keccakDepth` rounds but the last, a lane per slot, and in the
slots left over the `KECCAK` table's own first committed columns (`keccakSlot`). -/
def qkeccak : Nat := 5

def kBits : Nat := 64

/-- The Keccak reduction commits a step's state every `12` rounds. -/
def keccakDepth : Nat := 12

/-- The segments of a permutation's `24` rounds, `keccakDepth` rounds each. -/
def keccakSegments : Nat := 24 / keccakDepth

def keccakSegmentBits : Nat := log2Ceil keccakSegments

/-- The bits of a `q_keccak` slot index, for `25` lanes in each of `keccakSegments` states: lane
`l` of the state after `keccakDepth · m` rounds is slot `25m + l`; the `2^6 - 50` slots above the
states carry `KECCAK` columns (`keccakSlot`). -/
def qkeccakSlotBits : Nat := log2Ceil (25 * keccakSegments)

/-- The slots of `q_keccak` the states take, `25` lanes per segment. -/
def qkeccakSlots : Nat := 25 * keccakSegments

/-- The Keccak reduction is sized for at least one block of `512` steps. -/
def keccakMinStepsLog : Nat := 9

def keccakBits : Nat := 1600

/-- A bit position is `z + 64 · lane`, in a cube of `2^11`. -/
def keccakLocalBits : Nat := 11

/-- The domain separator of the state tuples on the bus; `sepMem` and `sepBytecode` are the
memory's and the bytecode's (`doc/leanvm`, `sec:m3`). -/
def sepState : E := 1
def sepMem : E := gen
def sepBytecode : E := gen ^ 2

def opXor : Nat := 0
def opMul : Nat := 1
def opSet : Nat := 2
def opDeref : Nat := 3
def opJump : Nat := 4
def opKeccak : Nat := 5

/-! ### Placements -/

/-- Where something sits in the stacked cube: a claim's point fills the low `variableCount`
coordinates, the bits of the selector `index` fixing the rest. -/
structure Placement where
  /-- The coordinates the claim's point fills. -/
  variableCount : Nat
  /-- The selector whose bits fix the other coordinates. -/
  index : Nat
  deriving Inhabited, DecidableEq

/-- The point on the stacked cube: `point`, then the selector's bits above the window. -/
def Placement.stackPoint (p : Placement) (point : List E) (stackLog : Nat) : List E :=
  point ++ selectorPoint (p.index >>> p.variableCount) (stackLog - p.variableCount)

/-- The equality weight of the coordinates above the window. -/
def Placement.eqAbove (p : Placement) (point : List E) : E :=
  eqEval (selectorPoint (p.index >>> p.variableCount) (point.length - p.variableCount))
    (point.drop p.variableCount)

/-- Blocks of `2^size` laid end to end, largest first, ties by index; their offsets, and the
log-size of the total. -/
def stackOffsets (sizes : List Nat) : List Nat × Nat :=
  let size := fun i ↦ sizes.getD i 0
  let order := (List.range sizes.length).mergeSort fun i j ↦
    decide (size j < size i) || (decide (size i = size j) && decide (i ≤ j))
  let placed := order.foldl (fun (acc : List Nat × Nat) i ↦
    (acc.1.set i acc.2, acc.2 + 2 ^ size i)) (List.replicate sizes.length 0, 0)
  (placed.1, log2Ceil placed.2)

/-! ### Forms -/

/-- A polynomial of degree at most two in a table's columns: monomial (sorted column indices) to
coefficient, in insertion order (a form's value does not depend on the order). -/
structure Form where
  terms : List (List Nat × E) := []
  deriving Inhabited

def addTerm : List (List Nat × E) → List Nat → E → List (List Nat × E)
  | [], m, c => [(m, 0 + c)]
  | (m', c') :: rest, m, c =>
    if m' = m then (m', c' + c) :: rest else (m', c') :: addTerm rest m c

def Form.addScaled (f other : Form) (weight : E) : Form :=
  ⟨other.terms.foldl (fun acc t ↦ addTerm acc t.1 (weight * t.2)) f.terms⟩

def Form.add (f g : Form) : Form := f.addScaled g 1

def Form.sum (forms : List Form) : Form := forms.foldl Form.add {}

def Form.evaluate (f : Form) (column : Nat → E) : E :=
  sumE (f.terms.map fun t ↦ t.1.foldl (fun acc i ↦ acc * column i) t.2)

def Form.const (value : E) : Form := ⟨[([], value)]⟩

def Form.col (index : Nat) (exponent : Nat := 0) : Form := ⟨[([index], gpow exponent)]⟩

def Form.prod (a b : Nat) (exponent : Nat := 0) : Form := ⟨[([min a b, max a b], gpow exponent)]⟩

/-! ### The `KECCAK` table's words -/

/-- A word's run of bits: `len` bits of `slot` (a lane, or a committed slot of `q_keccak`) from bit
`fromBit`, placed at bit `toBit` of the word. -/
structure Window where
  slot : Nat
  fromBit : Nat
  len : Nat
  toBit : Nat
  deriving Inhabited, DecidableEq

/-- The windows of state bytes `[fromByte, toByte)`, a run over at most two lanes, placed from byte
`atByte` of a word: a window per lane the run meets. -/
def byteWindows (fromByte toByte atByte : Nat) : List Window :=
  if fromByte < toByte then
    let laneEnd := (fromByte / 8 + 1) * 8
    let stop := min laneEnd toByte
    let first : Window := ⟨fromByte / 8, 8 * (fromByte % 8), 8 * (stop - fromByte), 8 * atByte⟩
    if stop < toByte then
      [first, ⟨stop / 8, 0, 8 * (toByte - stop), 8 * (atByte + stop - fromByte)⟩]
    else [first]
  else []

/-- The value's windows at `s`, its bytes `[s, s + 8)` placed at the same bytes of a word, a byte
outside `0…19` zero: the value is the output's first `keccakValueBytes` bytes, lanes `0` and `1`
then the piece. -/
def valueWindows (s : Int) : List Window :=
  let fromByte := max s 0
  let toByte := min (s + 8) keccakValueBytes
  byteWindows fromByte.toNat toByte.toNat (fromByte - s).toNat

/-- The output words' value windows past the piece, by their byte offset `s`: limb `k` of a placed
write at byte `o` is window `8k - o`, for every even `o` below `16`. -/
def windowOffsets : List Int := [-6, -4, -2, 2, 4, 6, 10, 12, 14, 18]

/-- The words a claim on the output weighs: its `25` lanes, the piece (its bytes `16` to `19`), then
the value windows. -/
def keccakOutputWords : Nat := 25 + 1 + windowOffsets.length

/-- The output word of value window `s` (`W_s`): `W_0` is lane `0`, `W_8` lane `1`, `W_16` the
piece. -/
def windowWord (s : Int) : Nat :=
  if s = 0 then 0 else if s = 8 then 1 else if s = 16 then 25 else 26 + windowOffsets.idxOf s

/-- Output word `w`'s windows over the output's lanes. -/
def outputWordWindows (w : Nat) : List Window :=
  if w < 25 then [⟨w, 0, 64, 0⟩]
  else if w = 25 then [⟨2, 0, 8 * (keccakValueBytes - 16), 0⟩]
  else valueWindows (windowOffsets.getD (w - 26) 0)

/-- The value of a word of windows over `slots`. -/
def wordOf (windows : List Window) (slots : Nat → UInt64) : UInt64 :=
  windows.foldl (fun acc w ↦
    let bits := slots w.slot >>> w.fromBit.toUInt64
    let bits := if w.len < 64 then bits &&& (((1 : UInt64) <<< w.len.toUInt64) - 1) else bits
    acc ^^^ (bits <<< w.toBit.toUInt64)) 0

/-- A step's output words. -/
def outputWords (output : KeccakState) : List UInt64 :=
  (List.range keccakOutputWords).map fun w ↦ wordOf (outputWordWindows w) (Keccak.lane output)

/-- The index of a column by name (every name the tables use is in its list). -/
def columnIndexByName (columns : List String) (name : String) : Nat := columns.idxOf name

/-- The `KECCAK` table's head: the state, the flag word `F`, a placed write's partial fills `part_b`
and `part_a`, the offsets (`o_m0` to `o_m3`, `o_tail`, `o_b8`, `o_cap`, `o_out`, `o_x0`, `o_x1`),
the fill `fill` of a read limb that holds no lane, and a placed write's whole fills `fill_b` and
`fill_a`. A placed write's other bytes are `fill_b` and `part_b` below the value, `part_a` and
`fill_a` past it (`keccakPlaceLimb`). Its first `qkeccakSpare` (`14`) columns, `pc` through `o_x0`,
ride `q_keccak`'s spare slots `50…63`, `F` slot `flagSlot`, `part_b` slot `partBSlot` and `part_a`
slot `partASlot` (`keccakSlotOf`). -/
def keccakHead : List String :=
  ["pc", "fp", "F", "part_b", "part_a", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_b8", "o_cap",
    "o_out", "o_x0", "o_x1", "fill", "fill_b", "fill_a"]

/-- `q_keccak`'s slot holding the `KECCAK` flag word `F`, and the ones holding a placed write's
partial fills `part_b` and `part_a`: the spare slots carry the head's columns in order. -/
def flagSlot : Nat := qkeccakSlots + columnIndexByName keccakHead "F"
def partBSlot : Nat := qkeccakSlots + columnIndexByName keccakHead "part_b"
def partASlot : Nat := qkeccakSlots + columnIndexByName keccakHead "part_a"

/-- The flags, each a bit of `F`. -/
def keccakFlagCount : Nat := 13

/-- Under `val`, slot `x_s` gives the input's bytes `valueAt s` to `valueAt s + 19`, one run over
both slots, after a hash's `20`-byte parameter and `22`-byte address. -/
def valueAt (s : Nat) : Nat := 42 + keccakValueBytes * s

/-- The input words holding value bytes, as runs `(from, to, at)` of the input's bytes `[from, to)`
no lane holds whole, placed from byte `at` of the word: the value bytes of the lanes the values
start and end in, where their lanes hold them, then the three limbs of the value in slot `x0`, then
in `x1`, from byte `0`. -/
def valueWords : List (Nat × Nat × Nat) :=
  let x0 := valueAt 0
  let x1 := valueAt 1
  let stop := valueAt 1 + keccakValueBytes
  [(x0, x0 / 8 * 8 + 8, x0 % 8), (stop / 8 * 8, stop, 0), (x0, x0 + 8, 0), (x0 + 8, x0 + 16, 0),
    (x0 + 16, x1, 0), (x1, x1 + 8, 0), (x1 + 8, x1 + 16, 0), (x1 + 16, stop, 0)]

/-- `lo_(16 b)(part_b)` for `b = 1, 2, 3` at `iwPartLo + b - 1`, then `part_a`'s at
`iwPartLo + 2 + b`. -/
def iwPartLo : Nat := keccakFlagCount + valueWords.length

/-- The input words: the flags, bits of `F`, then the value words (`valueWords`), then `lo16`,
`lo32`, `lo48` of `part_b`, then of `part_a` (a placed write's partial fills). -/
def keccakInputWords : Nat := iwPartLo + 6

/-- The input word holding the input's bytes `[fromByte, toByte)` from its byte `atByte`, one of the
values' runs no lane holds whole (`valueWords`). -/
def valueWord (fromByte toByte atByte : Nat) : Nat :=
  keccakFlagCount + valueWords.idxOf (fromByte, toByte, atByte)

/-- Input word `v`'s windows over `q_keccak`'s slots. -/
def inputWordWindows (v : Nat) : List Window :=
  if v < keccakFlagCount then [⟨flagSlot, v, 1, 0⟩]
  else if v < iwPartLo then
    let (fromByte, toByte, atByte) := valueWords.getD (v - keccakFlagCount) (0, 0, 0)
    byteWindows fromByte toByte atByte
  else if v < iwPartLo + 3 then [⟨partBSlot, 0, 16 * (v - iwPartLo + 1), 0⟩]
  else [⟨partASlot, 0, 16 * (v - iwPartLo - 2), 0⟩]

/-- A row's input words, from its input lanes, its flag word and its partial fills `part_b` and
`part_a`. -/
def inputWords (lanes : KeccakState) (flags partB partA : UInt64) : List UInt64 :=
  let slot := fun s ↦
    if s = flagSlot then flags else if s = partBSlot then partB
    else if s = partASlot then partA else Keccak.lane lanes s
  (List.range keccakInputWords).map fun v ↦ wordOf (inputWordWindows v) slot

/-- `KECCAK`'s flags, bit `k` of its flag word `F` (`keccakFlagWord`, `LeanIsa.lean`): the message
cells' layout, the written state's, the value slots read, then the write mode, exactly one: the
state, its first two cells (`two`), or one of the eight placed writes, `place = 2c` at
`keccakFlagPlace + c`. -/
def keccakFlagOdd : Nat := 0
def keccakFlagOutOdd : Nat := 1
/-- The input's bytes `42…61` and `62…81` are the values in the slots `o_x0` and `o_x1`. -/
def keccakFlagVal : Nat := 2
def keccakFlagState : Nat := 3
def keccakFlagTwo : Nat := 4
def keccakFlagPlace : Nat := 5

/-- The message cells a `KECCAK` reads, a block's nine; the capacity cells it reads, lanes
`17…24` two to a cell; the cells a state takes in memory, which it writes under `state`: its rate
in a layout, then its capacity. -/
def keccakReads : Nat := 9
def keccakCapCells : Nat := 4
def keccakStateCells : Nat := keccakReads + keccakCapCells

/-- The cells of a `KECCAK`'s two value slots, two each; the cells it reads, a state's then the
value slots'. -/
def keccakSlotCells : Nat := 4
def keccakReadCells : Nat := keccakStateCells + keccakSlotCells

/-- The read counts: the cells read (the message cells, the capacity cells, the value slots'),
then a state's cells written. -/
def keccakCounts : Nat := keccakReadCells + keccakStateCells

/-! ### Flushes -/

/-- A table's bus flushes: the tuples it pushes and pulls, in pairs. -/
structure Flushes where
  push : List (List Form) := []
  /-- The tuples pulled, each paired with the push at its position. -/
  pull : List (List Form) := []
  deriving Inhabited

namespace Flushes

def pair (f : Flushes) (push pull : List Form) : Flushes := ⟨f.push ++ [push], f.pull ++ [pull]⟩

/-- The state flush: pull the state `(pc, fp)`, push the next state `(npc, nfp)`. -/
def stateDerived (f : Flushes) (pc fp : Nat) (npc nfp : Form) : Flushes :=
  f.pair [Form.const sepState, npc, nfp] [Form.const sepState, Form.col pc, Form.col fp]

/-- The state flush of a step to `(g·pc, fp)`. -/
def stateStep (f : Flushes) (pc fp : Nat) : Flushes :=
  f.stateDerived pc fp (Form.col pc 1) (Form.col fp)

/-- A pull with the column `count` and a push with `counter` in its place, the same otherwise. -/
def counted (f : Flushes) (pre : List Form) (counter : Form) (count : Nat) (suffix : List Form) :
    Flushes :=
  f.pair (pre ++ [counter] ++ suffix) (pre ++ [Form.col count] ++ suffix)

/-- The bytecode read at `pc`: the opcode and its operands, counted at `count`. -/
def bytecode (f : Flushes) (pc count opcode : Nat) (operands : List Form) : Flushes :=
  f.counted [Form.const sepBytecode, Form.col pc] (Form.col count 1) count
    (Form.const (gpow opcode) :: operands)

/-- The memory cell at `address` holding `values`, counted at `count`. -/
def memory (f : Flushes) (address : Form) (count : Nat) (values : List Form) : Flushes :=
  f.counted [Form.const sepMem, address] (Form.col count 1) count values

/-- `memory` when one of the columns `flags`, at most one of which is `1`, is. The push's counter
is `count·(1 + Σ flag·(g + 1))`: `g·count` at `1`, and the pull's `count` at `0`, so the pair
cancels and touches no cell. -/
def memoryIfAny (f : Flushes) (flags : List Nat) (address : Form) (count : Nat)
    (values : List Form) : Flushes :=
  f.counted [Form.const sepMem, address]
    (Form.sum (Form.col count :: flags.flatMap fun flag ↦
      [Form.prod flag count 1, Form.prod flag count])) count values

/-- `memory` holding the columns, the missing high limbs zero. -/
def memoryCols (f : Flushes) (address : Form) (count : Nat) (columns : List Nat) : Flushes :=
  f.memory address count
    (columns.map (Form.col ·) ++ List.replicate (3 - columns.length) (Form.const 0))

end Flushes

/-! ### The instruction tables -/

/-- The columns of the `XOR` and `MUL` tables. -/
def arithColumns : List String :=
  ["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "va_2", "vb_0", "vb_1", "vb_2", "cnt_a",
    "cnt_b", "cnt_c", "cnt_bc"]

def setColumns : List String := ["pc", "fp", "o", "k_0", "k_1", "k_2", "cnt", "cnt_bc"]

def derefColumns : List String :=
  ["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr", "v3_0", "v3_1", "v3_2", "cnt_ptr",
    "cnt_target", "cnt_local", "cnt_bc"]

def jumpColumns : List String :=
  ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f", "cnt_bc",
    "w", "b"]

/-- The decimal numeral of `n`: its digits below `100`, the column names' numbers (`toString`
past them). -/
def decimalNumeral (n : Nat) : String :=
  if n < 10 then (Char.ofNat (48 + n)).toString
  else if n < 100 then (Char.ofNat (48 + n / 10)).toString ++ (Char.ofNat (48 + n % 10)).toString
  else toString n

def laneNames (namePrefix : String) : List String :=
  (List.range 25).map fun l ↦ namePrefix ++ "_" ++ decimalNumeral l

/-- The `KECCAK` table's columns: the head (`keccakHead`), the input lanes (`in_l`, one of
`q_keccak`'s slots each), the output words (`out_w`, `outputWords`), the input words (`inw_v`,
`inputWords`), the read counts (`keccakCounts`), then `cnt_bc`. The words are committed nowhere:
their claims go to the Keccak reduction (`keccakClaims`). -/
def keccakColumns : List String :=
  keccakHead ++ laneNames "in" ++
    (List.range keccakOutputWords).map (fun w ↦ "out_" ++ decimalNumeral w) ++
    (List.range keccakInputWords).map (fun v ↦ "inw_" ++ decimalNumeral v) ++
    (List.range keccakCounts).map (fun c ↦ "cnt_" ++ decimalNumeral c) ++ ["cnt_bc"]

def keccakIn : Nat := columnIndexByName keccakColumns "in_0"

def keccakOut : Nat := columnIndexByName keccakColumns "out_0"

def keccakInw : Nat := columnIndexByName keccakColumns "inw_0"

def keccakCnt : Nat := columnIndexByName keccakColumns "cnt_0"

/-- The slots of `q_keccak` left over, `2^qkeccakSlotBits - qkeccakSlots`, which carry
`KECCAK` columns. -/
def qkeccakSpare : Nat := 2 ^ qkeccakSlotBits - qkeccakSlots

/-- The local `KECCAK` columns outside the input lanes and the words (`keccakIn ≤ l < keccakCnt`),
in order. -/
def keccakCommitted : List Nat :=
  (List.range keccakColumns.length).filter fun l ↦ ¬ (keccakIn ≤ l ∧ l < keccakCnt)

/-- The `q_keccak` slot of a local `KECCAK` column (past the table's base), if it has one: input
lane `l` (local column `keccakIn + l`) is slot `l`, and the first `qkeccakSpare` committed columns
take the slots from `qkeccakSlots` on, in order. The two parts have disjoint keys
(`keccakSlotOf_disjoint`), so the order in which they are tried does not matter. -/
def keccakSlotOf (l : Nat) : Option Nat :=
  if keccakIn ≤ l ∧ l < keccakIn + 25 then some (l - keccakIn)
  else ((keccakCommitted.take qkeccakSpare).idxOf? l).map (qkeccakSlots + ·)

/-- Each limb of an `E` product, its terms `va_j · vb_k` as `(j, k)`, folded by `y^3 = y + 1`
and `y^4 = y^2 + y`. -/
def towerLanes : List (List (Nat × Nat)) :=
  [[(0, 0), (1, 2), (2, 1)], [(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)],
    [(0, 2), (1, 1), (2, 0), (2, 2)]]

/-- The flushes of the `XOR` table (`multiply` false) and the `MUL` table: the state step, the
bytecode read, the operands' cells at `fp·o_a` and `fp·o_b`, and the cell at `fp·o_c` holding the
result (the limbs' sums, or the product by `towerLanes`). -/
def flushesArith (opcode : Nat) (multiply : Bool) : Flushes :=
  let c := columnIndexByName arithColumns
  let va := [c "va_0", c "va_1", c "va_2"]
  let vb := [c "vb_0", c "vb_1", c "vb_2"]
  let result : List Form :=
    if multiply then
      towerLanes.map fun lane ↦
        Form.sum (lane.map fun (j, k) ↦ Form.prod (va.getD j 0) (vb.getD k 0))
    else (List.range 3).map fun i ↦ (Form.col (va.getD i 0)).add (Form.col (vb.getD i 0))
  let f : Flushes := {}
  let f := f.stateStep (c "pc") (c "fp")
  let f := f.bytecode (c "pc") (c "cnt_bc") opcode
    [Form.col (c "o_a"), Form.col (c "o_b"), Form.col (c "o_c"), Form.const 0, Form.const 0]
  let f := f.memoryCols (Form.prod (c "fp") (c "o_a")) (c "cnt_a") va
  let f := f.memoryCols (Form.prod (c "fp") (c "o_b")) (c "cnt_b") vb
  f.memory (Form.prod (c "fp") (c "o_c")) (c "cnt_c") result

/-- The `SET` table's flushes: the state step, the bytecode read, and the cell at `fp·o`
holding the constant `k`. -/
def flushesSet : Flushes :=
  let c := columnIndexByName setColumns
  let k := [c "k_0", c "k_1", c "k_2"]
  let f : Flushes := {}
  let f := f.stateStep (c "pc") (c "fp")
  let f := f.bytecode (c "pc") (c "cnt_bc") opSet
    (Form.col (c "o") :: k.map (Form.col ·) ++ [Form.const 0])
  f.memoryCols (Form.prod (c "fp") (c "o")) (c "cnt") k

/-- The `DEREF` table's flushes: the state step, the bytecode read, the cell at `fp·o1` holding
the pointer, the cell at `ptr·o2` holding the local word, the return address or `fp`, as the
flags `f_pc` and `f_fp` select, and the cell at `fp·o3` holding the local word. -/
def flushesDeref : Flushes :=
  let c := columnIndexByName derefColumns
  let pc := c "pc"
  let fp := c "fp"
  let fPc := c "f_pc"
  let fFp := c "f_fp"
  let v3 := [c "v3_0", c "v3_1", c "v3_2"]
  let gated := fun lane ↦ [Form.col lane, Form.prod fPc lane, Form.prod fFp lane]
  let store : List Form :=
    [Form.sum (gated (v3.getD 0 0) ++ [Form.prod fPc pc 2, Form.prod fFp fp]),
      Form.sum (gated (v3.getD 1 0)), Form.sum (gated (v3.getD 2 0))]
  let f : Flushes := {}
  let f := f.stateStep pc fp
  let f := f.bytecode pc (c "cnt_bc") opDeref
    [Form.col (c "o1"), Form.col (c "o2"), Form.col (c "o3"), Form.col fPc, Form.col fFp]
  let f := f.memoryCols (Form.prod fp (c "o1")) (c "cnt_ptr") [c "ptr"]
  let f := f.memory (Form.prod (c "ptr") (c "o2")) (c "cnt_target") store
  f.memoryCols (Form.prod fp (c "o3")) (c "cnt_local") v3

/-- The `JUMP` table's flushes: `next_pc = b·dest + (b + 1)·g·pc`,
`next_fp = b·frame + (b + 1)·fp`. -/
def flushesJump : Flushes :=
  let c := columnIndexByName jumpColumns
  let pc := c "pc"
  let fp := c "fp"
  let b := c "b"
  let f : Flushes := {}
  let f := f.stateDerived pc fp
    (((Form.prod b (c "v_pc")).add (Form.prod b pc 1)).add (Form.col pc 1))
    (((Form.prod b (c "v_fp")).add (Form.prod b fp)).add (Form.col fp))
  let f := f.bytecode pc (c "cnt_bc") opJump
    [Form.col (c "o_c"), Form.col (c "o_d"), Form.col (c "o_f"), Form.const 0, Form.const 0]
  let f := f.memoryCols (Form.prod fp (c "o_c")) (c "cnt_c") [c "v_cond"]
  let f := f.memoryCols (Form.prod fp (c "o_d")) (c "cnt_d") [c "v_pc"]
  f.memoryCols (Form.prod fp (c "o_f")) (c "cnt_f") [c "v_fp"]

/-- The `JUMP` table's constraints, `b + v_cond·w` and `v_cond·(b + 1)`: together they force
`b = [v_cond ≠ 0]` (`doc/leanvm`, `sec:tab-jump`). -/
def jumpConstraints (columns : List E) : List E :=
  let c := columnIndexByName jumpColumns
  let condition := columns.getD (c "v_cond") 0
  let inverse := columns.getD (c "w") 0
  let flag := columns.getD (c "b") 0
  [flag + condition * inverse, condition * (flag + 1)]

/-- A cell limb holding the column `even` in the even layout and `odd` in the odd one, as the
column `flag` selects, `a + flag·(a + b)`; a missing column is `missing`. -/
def layoutLimb (even odd : Option Nat) (flag : Nat) (missing : Option Nat) : Form :=
  let a := even.orElse fun _ ↦ missing
  let b := odd.orElse fun _ ↦ missing
  if a = b then
    match a with
    | none => Form.const 0
    | some a => Form.col a
  else
    Form.sum ((match a with
      | some a => [Form.col a, Form.prod flag a]
      | none => []) ++
      (match b with
      | some b => [Form.prod flag b]
      | none => []))

/-- The local column holding the input's bytes `[fromByte, toByte)` under `val` from its byte
`atByte`: the input lane if it is the whole lane, else a value word (`valueWord`); `none` for an
empty run. -/
def valueColumn (fromByte toByte atByte : Nat) : Option Nat :=
  if toByte ≤ fromByte then none
  else if fromByte % 8 = 0 ∧ toByte = fromByte + 8 ∧ atByte = 0 then
    some (keccakIn + fromByte / 8)
  else some (keccakInw + valueWord fromByte toByte atByte)

/-- What limb `high` of message cell `cell` adds under `val` to the lane its even layout puts there:
the column of the lane's value bytes (`valueAt`), which cancel, so memory holds zero there. `val`
is only on even rows. -/
def keccakLimbTerms (cell : Nat) (high : Bool) : Option Nat :=
  let lanes := cellLanes false cell
  match if high then lanes.2 else lanes.1 with
  | none => none
  | some lane =>
    let fromByte := max (8 * lane) (valueAt 0)
    let toByte := min (8 * lane + 8) (valueAt 1 + keccakValueBytes)
    valueColumn fromByte toByte (fromByte % 8)

/-- The columns cell `k` of the two value slots holds under `val`, its two limbs, a missing one
zero: slot `x_s` (cells `2s`, `2s + 1`) the input's bytes `valueAt s` to `valueAt s + 19` at its
bytes `0` to `19`, zero from there to byte `32`. -/
def keccakSlotLimbs (k : Nat) : List (Option Nat) :=
  let start := valueAt (k / 2) + 16 * (k % 2)
  let stop := valueAt (k / 2) + keccakValueBytes
  [0, 1].map fun j ↦ valueColumn (start + 8 * j) (min (start + 8 * j + 8) stop) 0

/-- The cells a placed write at byte `o` writes, those holding its bytes `o` to `o + 19`. -/
def placedCellsAt (o : Nat) : Nat := (o + keccakValueBytes + 15) / 16

/-- Under the placed write `place = 2c`, the local columns whose sum is limb `k` of the cells
written, value byte `j` at their byte `2c + j`: the output's window over the limb (`windowWord`),
and its other bytes: below the value `fill_b` (a whole limb) or `part_b`'s low bytes (`lo_b`, the
input words of `iwPartLo`), past it `part_a` less its low bytes (`part_a + lo_b(part_a)`, its bytes
from `b` on) or `fill_a` (a whole limb). -/
def keccakPlaceLimb (c k : Nat) : List Nat :=
  let o := 2 * c
  let fromByte := 8 * k
  let toByte := 8 * k + 8
  let lo := fun (part bytes : Nat) ↦
    if bytes = 0 then [] else [keccakInw + iwPartLo + 3 * part + bytes / 2 - 1]
  if toByte ≤ o then [columnIndexByName keccakHead "fill_b"]
  else if o + keccakValueBytes ≤ fromByte then [columnIndexByName keccakHead "fill_a"]
  else
    let below := o - fromByte
    let past := toByte - (o + keccakValueBytes)
    (keccakOut + windowWord ((fromByte : Int) - o)) :: (lo 0 below ++
      if past = 0 then [] else columnIndexByName keccakHead "part_a" :: lo 1 (8 - past))

/-- The `KECCAK` table's flushes: the state step; the bytecode read (the ten offsets and the flag
word `F`); the thirteen cells read (four addressed ones, the tail run, `b8`, the cap run), each
holding its lanes in the layout `odd` names (`cellLanes`, `LeanIsa.lean`), a limb that holds no lane
`fill`, plus `keccakLimbTerms`; the two value slots' four cells (`keccakSlotLimbs`, each times
`val`); then the cells written from `o_out`, one mode: the output state's cells in the layout
`outOdd` names, a limb with no lane zero, all thirteen under `state` and the first two under `two`;
else a placed write `place = 2c`, in the even layout, of the output's `20` bytes at byte `2c` and the
cells' other bytes, the fills': limb `k` leaves its default, output lane `k`, for
`keccakPlaceLimb`'s. Cells `0` and `1` always, cell `2` under `state` or a placed write of three
cells (`memoryIfAny`), the rest under `state`. Every cell's limb `2` is zero. -/
def flushesKeccak : Flushes :=
  let c := columnIndexByName keccakColumns
  let oM := ["o_m0", "o_m1", "o_m2", "o_m3"].map c
  let oX := ["o_x0", "o_x1"].map c
  let fp := c "fp"
  let flag := fun (k : Nat) ↦ keccakInw + k
  let val := flag keccakFlagVal
  let place := (List.range 8).map fun j ↦ flag (keccakFlagPlace + j)
  let input := fun (lane : Nat) ↦ keccakIn + lane
  let out := fun (w : Nat) ↦ keccakOut + w
  let f : Flushes := {}
  let f := f.stateStep (c "pc") fp
  let f := f.bytecode (c "pc") (c "cnt_bc") opKeccak
    ((oM ++ ["o_tail", "o_b8", "o_cap", "o_out"].map c ++ oX).map (Form.col ·) ++
      [Form.col (c "F")])
  let address := fun (cell : Nat) ↦
    if cell < 4 then Form.prod fp (oM.getD cell 0)
    else if cell < 8 then Form.prod fp (c "o_tail") (cell - 4)
    else if cell = 8 then Form.prod fp (c "o_b8")
    else Form.prod fp (c "o_cap") (cell - keccakReads)
  let pick := fun (h : Nat) (p : Option Nat × Option Nat) ↦ if h = 0 then p.1 else p.2
  let f := (List.range keccakStateCells).foldl (fun f cell ↦
    let lane := fun (l : Option Nat) ↦ l.map input
    let values := ([0, 1] : List Nat).map fun h ↦
      Form.sum (layoutLimb (lane (pick h (cellLanes false cell)))
          (lane (pick h (cellLanes true cell))) (flag keccakFlagOdd) (some (c "fill")) ::
        (keccakLimbTerms cell (h = 1)).toList.map (Form.prod val ·))
    f.memory (address cell) (keccakCnt + cell) (values ++ [Form.const 0])) f
  let f := (List.range keccakSlotCells).foldl (fun f k ↦
    let values := (keccakSlotLimbs k).map fun
      | some col => Form.prod val col
      | none => Form.const 0
    f.memory (Form.prod fp (oX.getD (k / 2) 0) (k % 2)) (keccakCnt + keccakStateCells + k)
      (values ++ [Form.const 0])) f
  let placed := fun (base : Form) (k : Nat) ↦
    (place.zipIdx.filter fun (_, j) ↦ k < 2 * placedCellsAt (2 * j)).foldl (fun form (fl, j) ↦
      (form.add (Form.prod fl (out k))).add
        (Form.sum ((keccakPlaceLimb j k).map fun col ↦ Form.prod fl col))) base
  let three := flag keccakFlagState ::
    (place.zipIdx.filter fun (_, j) ↦ placedCellsAt (2 * j) = 3).map (·.1)
  let base := keccakCnt + keccakReadCells
  (List.range keccakStateCells).foldl (fun f cell ↦
    let lane := fun (l : Option Nat) ↦ l.map out
    let lo := placed (layoutLimb (lane (cellLanes false cell).1) (lane (cellLanes true cell).1)
      (flag keccakFlagOutOdd) none) (2 * cell)
    let hi := placed (layoutLimb (lane (cellLanes false cell).2) (lane (cellLanes true cell).2)
      (flag keccakFlagOutOdd) none) (2 * cell + 1)
    let address := Form.prod fp (c "o_out") cell
    if cell < 2 then f.memory address (base + cell) [lo, hi, Form.const 0]
    else if cell = 2 then f.memoryIfAny three address (base + cell) [lo, hi, Form.const 0]
    else f.memoryIfAny [flag keccakFlagState] address (base + cell) [lo, hi, Form.const 0]) f

/-- One instruction's table: its columns, its bus flushes, its constraints. -/
structure Table where
  /-- Its opcode, also its index in `tables`. -/
  opcode : Nat
  columns : List String
  flushes : Flushes
  /-- Its constraints, as a function of a row's evaluations. -/
  constraints : List E → List E := fun _ ↦ []
  deriving Inhabited

def Table.width (t : Table) : Nat := t.columns.length

/-- The number of constraints, read off the zero row. -/
def Table.nConstraints (t : Table) : Nat := (t.constraints (List.replicate t.width 0)).length

def Table.countColumns (t : Table) : List Nat :=
  (t.columns.zipIdx.filter fun (name, _) ↦ name.startsWith "cnt").map (·.2)

/-- The instruction tables, in opcode order. -/
def tables : List Table :=
  [⟨opXor, arithColumns, flushesArith opXor false, fun _ ↦ []⟩,
    ⟨opMul, arithColumns, flushesArith opMul true, fun _ ↦ []⟩,
    ⟨opSet, setColumns, flushesSet, fun _ ↦ []⟩,
    ⟨opDeref, derefColumns, flushesDeref, fun _ ↦ []⟩,
    ⟨opJump, jumpColumns, flushesJump, jumpConstraints⟩,
    ⟨opKeccak, keccakColumns, flushesKeccak, fun _ ↦ []⟩]

/-- The row a padding row holds, zero but for `KECCAK`'s output words from `keccakOut` on, a
padding row permuting zeros (`keccakF1600` of the zero state). -/
def Table.padding (t : Table) : List E :=
  let output := outputWords (keccakF1600 (Vector.replicate 25 0))
  (List.range t.width).map fun i ↦
    if t.opcode = opKeccak ∧ keccakOut ≤ i ∧ i < keccakOut + keccakOutputWords then
      eOfNat (output.getD (i - keccakOut) 0).toNat
    else 0

def tableWidths : List Nat := tables.map Table.width

/-- Each table's first global column. -/
def globalColumnBases : List Nat :=
  (List.range tables.length).map fun t ↦ globalColumnCount + (tableWidths.take t).sum

/-- Each table's least log-height, `0` but for `KECCAK`, the Keccak reduction's block of
steps. -/
def tableLogFloors : List Nat := [0, 0, 0, 0, 0, keccakMinStepsLog]

/-! ### The bus layout -/

/-- One block of a bus side, owned by a table. -/
structure BusBlock where
  /-- The owner's log-height: the block spans `2 ^ logRows` rows. -/
  logRows : Nat
  /-- The owner's row count: the first `rows` rows flush, the others are padding rows, whose
  leaves are `1`. -/
  rows : Nat
  /-- The tuple flushed, over the owner's local columns. -/
  coordinates : List Form
  /-- The owner's opcode. -/
  owner : Nat
  deriving Inhabited

/-- Where a side's blocks sit in the stacked leaf cube: its log-size, the framework blocks'
placements, and the table blocks', in the side's block order. -/
structure BusLayout where
  /-- The log-size of the stacked leaf cube. -/
  depth : Nat
  framework : List Placement
  tables : List Placement

/-- A side's layout: its framework blocks, of log-sizes `frameworkLogRows`, and its table
blocks, stacked by `stackOffsets`. -/
def busLayout (frameworkLogRows : List Nat) (blocks : List BusBlock) : BusLayout :=
  let sizes := frameworkLogRows ++ blocks.map (·.logRows)
  let (offsets, depth) := stackOffsets sizes
  let placements := List.zipWith (fun size offset ↦ ({ variableCount := size, index := offset } :
    Placement)) sizes offsets
  ⟨depth, placements.take frameworkLogRows.length, placements.drop frameworkLogRows.length⟩

/-- A column claim: the global column's multilinear extension at `point` (over the column's own
variables) is `value`. -/
structure ColumnClaim where
  /-- The global column. -/
  column : Nat
  /-- The point, over the column's own variables. -/
  point : List E
  value : E
  deriving Inhabited

/-- A claim on the stack: the weight it puts on the stack, and the value it claims for it. -/
abbrev StackClaim : Type := (List E → E) × E

/-! ### The layout -/

/-- The layout the verifier derives from the bytecode and the announced sizes. -/
structure Layout where
  /-- The memory's log-size, `κ`. -/
  logMemory : Nat
  /-- The bytecode's log-size, in tuples of `2^busBits` words. -/
  logBytecode : Nat
  bytecode : List K
  push : List BusBlock
  pull : List BusBlock
  count : List BusBlock
  /-- Every global column's placement; `none` for a `KECCAK` virtual column. -/
  placements : List (Option Placement)
  /-- The stack's log-size: the committed columns stacked in one cube. -/
  stackLog : Nat
  /-- The level-0 lanes the stack's commitment encodes (`committedLanes`). -/
  stackLanes : Nat
  /-- The tables' log-heights, each the least `h` with `rows ≤ 2 ^ h`, at least its floor. -/
  tableLogHeights : List Nat

/-- The placement of a committed column, which the verifier reads of `memory0` and
`qkeccak`. -/
def Layout.placement (layout : Layout) (column : Nat) : Placement :=
  (layout.placements.getD column none).getD default

/-- The claim as an equality weight on the stack; `none` for a column nothing commits (a `KECCAK`
virtual column), whose claim never reaches the stack. -/
def ColumnClaim.onStack (c : ColumnClaim) (layout : Layout) : Option StackClaim :=
  (layout.placements.getD c.column none).map fun placement ↦
    (fun x ↦ eqEval (placement.stackPoint c.point layout.stackLog) x, c.value)

/-- The bus blocks of every table, side by side: pushes, pulls, counts, each block at its
table's log-height and row count. -/
def busBlocks (tableLogHeights tableRows : List Nat) :
    List BusBlock × List BusBlock × List BusBlock :=
  let rows := List.zip tables (List.zip tableLogHeights tableRows)
  (rows.flatMap fun (t, h, n) ↦ t.flushes.push.map fun c ↦ ⟨h, n, c, t.opcode⟩,
    rows.flatMap fun (t, h, n) ↦ t.flushes.pull.map fun c ↦ ⟨h, n, c, t.opcode⟩,
    rows.flatMap fun (t, h, n) ↦ t.countColumns.map fun l ↦ ⟨h, n, [Form.col l], t.opcode⟩)

/-- The `q_keccak` slot of a global column: a `KECCAK` input lane's, or a spare slot's
column's; `none` for every other column, those of the other tables (below the `KECCAK` base)
among them. -/
def keccakSlot (column : Nat) : Option Nat :=
  if globalColumnBases.getD opKeccak 0 ≤ column then
    keccakSlotOf (column - globalColumnBases.getD opKeccak 0)
  else none

/-- The `KECCAK` columns committed nowhere: the output words and the input words. -/
def keccakVirtualColumns : List Nat :=
  (List.range (keccakCnt - keccakOut)).map (globalColumnBases.getD opKeccak 0 + keccakOut + ·)

/-- Every column's log-size, in global order: the framework's, `q_keccak`'s, then each table's
block. -/
def columnKappas (logMemory logBytecode : Nat) (tableLogHeights : List Nat) : List Nat :=
  let qkeccakKappa := tableLogHeights.getD opKeccak 0 + qkeccakSlotBits
  [logMemory, logMemory, logMemory, logMemory, logBytecode, qkeccakKappa] ++
    tables.flatMap fun t ↦ List.replicate t.width (tableLogHeights.getD t.opcode 0)

/-- The level-0 lanes a commitment to the first `placed` words of a `2^stackLog`-word stack
encodes (`doc/leanvm`, `sec:pcs-opt`): lane `l` holds the `2^(stackLog − ℓ_0)` words from
`l·2^(stackLog − ℓ_0)` on, and the lanes past the placed words are zero. -/
def committedLanes (placed stackLog : Nat) : Nat :=
  (placed + 2 ^ (stackLog - Whir.initialFold) - 1) / 2 ^ (stackLog - Whir.initialFold)

/-- The placements of every column, the stack's log-size and its committed lanes: the committed
columns (every column but those with a `q_keccak` slot, the `KECCAK` input lanes and the table's
first fourteen committed columns, and the `KECCAK` virtual columns) stacked by `stackOffsets`, a
column with a slot at `q_keccak`'s offset plus its slot's `2^κ` words, a virtual column
nowhere. -/
def placementsOf (kappas : List Nat) : List (Option Placement) × Nat × Nat :=
  let blockCols := (List.range kappas.length).filter fun c ↦
    (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns
  let (blockOffsets, totalLog) := stackOffsets (blockCols.map (kappas.getD · 0))
  let offsetOf := fun c ↦ blockOffsets.getD (blockCols.idxOf c) 0
  let placements := kappas.zipIdx.map fun (kappa, column) ↦
    match keccakSlot column with
    | some slot =>
      some ({ variableCount := kappa, index := offsetOf qkeccak + slot * 2 ^ kappa } : Placement)
    | none =>
      if column ∈ keccakVirtualColumns then none
      else some { variableCount := kappa, index := offsetOf column }
  let stackLog := max Whir.minLogStack totalLog
  (placements, stackLog,
    committedLanes (blockCols.map fun c ↦ 2 ^ kappas.getD c 0).sum stackLog)

/-- The layout of a bytecode, the memory's log-size and the tables' row counts; `none`, as the
deployed verifier rejects them, on a bytecode whose length is not a power of two (`log2Strict`)
or whose log-length is outside `busBits ≤ ℓ ≤ 30 + busBits`, and on sizes outside the window. It
is also `none` on row counts not one per table, which the verifier never passes (it reads one per
table). A table's log-height is the least `h` with `rows ≤ 2^h` (`log2Ceil`), and at least its
floor (`tableLogFloors`). -/
def buildLayout (bytecode : List K) (logMemory : Nat) (tableRows : List Nat) : Option Layout :=
  match log2Strict bytecode.length with
  | none => none
  | some logLength =>
    if busBits ≤ logLength ∧ minLogMem ≤ logMemory ∧ logMemory ≤ maxLogMem ∧
        tableRows.all (· ≤ 2 ^ 30) ∧ logLength - busBits ≤ 30 ∧
        tableRows.length = tables.length then
      let logBytecode := logLength - busBits
      let tableLogHeights := List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows
        tableLogFloors
      let (push, pull, count) := busBlocks tableLogHeights tableRows
      let (placements, stackLog, stackLanes) :=
        placementsOf (columnKappas logMemory logBytecode tableLogHeights)
      some ⟨logMemory, logBytecode, bytecode, push, pull, count, placements, stackLog, stackLanes,
        tableLogHeights⟩
    else none

end LeanVM.Protocol.Verifier

end
