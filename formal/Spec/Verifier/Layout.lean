module

public import Spec.Verifier.Multilinear
public import Spec.LeanIsa
public import Spec.Verifier.Parameters

/-!
# The verifier's layout

The bus's constants, the instruction tables (their columns and bus flushes,
`doc/leanvm`, `sec:tables`), and the layout the verifier derives from the bytecode and the
announced sizes (`buildLayout`): each side's bus blocks and every column's place in the stack.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Arithmetization (flagBitOfRead flagBitOfWrite)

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
slots left over the `KECCAK` table's first head columns (`keccakHead`). -/
def qkeccak : Nat := 5

def kBits : Nat := 64

/-- The Keccak reduction commits a step's state every `12` rounds. -/
def keccakDepth : Nat := 12

/-- The segments of a permutation's `24` rounds, `keccakDepth` rounds each. -/
def keccakSegments : Nat := 24 / keccakDepth

def keccakSegmentBits : Nat := log2Ceil keccakSegments

/-- The bits of a `q_keccak` slot index, for `25` lanes in each of `keccakSegments` states: lane
`l` of the state after `keccakDepth · m` rounds is slot `25m + l`; the `2^6 - 50` slots above the
states carry `KECCAK` columns (`keccakHead`). -/
def qkeccakSlotBits : Nat := log2Ceil (25 * keccakSegments)

/-- The slots of `q_keccak` the states take, `25` lanes per segment. -/
def qkeccakSlots : Nat := 25 * keccakSegments

/-- The slots of `q_keccak` left over, `2^qkeccakSlotBits - qkeccakSlots`, which carry
`KECCAK` columns. -/
def qkeccakSpare : Nat := 2 ^ qkeccakSlotBits - qkeccakSlots

/-- The Keccak reduction is sized for at least one block of `512` steps. -/
def keccakMinStepsLog : Nat := 9

def keccakBits : Nat := 1600

/-- A bit position is `z + 64 · lane`, in a cube of `2^11`. -/
def keccakLocalBits : Nat := 11

/-- The domain separator of the state tuples on the bus; `sepMem`, `sepBytecode` and
`sepConstraint` are the memory's, the bytecode's and the constraints' (`doc/leanvm`, `sec:m3`). -/
def sepState : E := 1
def sepMem : E := gen
def sepBytecode : E := gen ^ 2
def sepConstraint : E := gen ^ 3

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

/-! ### The words a `KECCAK` reads and writes -/

/-- The layouts a `KECCAK`'s message words are read in, in the order of their flags
(`flagBitOfRead`). -/
def keccakLayouts : List KeccakLayout :=
  [.even, .odd, .head] ++ (List.finRange 5).map .packed

/-- A `KECCAK`'s write modes, in the order of their flags (`flagBitOfWrite`). -/
def keccakWrites : List KeccakWrite :=
  [.state .even, .state .odd] ++ (List.finRange 5).map (fun p ↦ .state (.packed p)) ++
    [.two, .value] ++ (List.finRange 5).map .cut

/-- The flags, each a bit of the flag word `F`: one a read layout, one a write mode. -/
def keccakFlagCount : Nat := keccakLayouts.length + keccakWrites.length

/-- The bytes `[a, b)` of the output state, at most eight, that limb `i < 3` of written word `k`
holds from its byte `0` on, zero beyond, under a write mode that writes word `k`
(`KeccakWrite.words`), but for a written state's capacity words, `k ≥ 9`; `none` for a fill limb,
which is written zero. The words are `keccakWritten`'s. -/
def writtenLimb (write : KeccakWrite) (k i : Nat) : Option (Nat × Nat) :=
  let limbOf := fun (a b : Nat) ↦ some (min (a + 8 * i) b, min (a + 8 * i + 8) b)
  match write with
  | .state out => out.layout.limb k i
  | .two => limbOf (16 * k) (16 * k + 16)
  | .value => limbOf 0 keccakValueBytes
  | .cut p => if k = 0 then limbOf 0 (packOffset p) else limbOf (packOffset p) keccakValueBytes

/-! ### The `KECCAK` table's words -/

/-- A word's run of bits: `len` bits of `slot` (a lane, or a committed slot of `q_keccak`) from bit
`fromBit`, placed at bit `toBit` of the word. -/
structure Window where
  slot : Nat
  fromBit : Nat
  len : Nat
  toBit : Nat
  deriving Inhabited, DecidableEq

/-- The windows of the state's bytes `[fromByte, toByte)`, a run over at most two lanes, placed from
byte `0` of a word: a window per lane the run meets. -/
def byteWindows (fromByte toByte : Nat) : List Window :=
  let stop := min ((fromByte / 8 + 1) * 8) toByte
  let first : Window := ⟨fromByte / 8, 8 * (fromByte % 8), 8 * (stop - fromByte), 0⟩
  if stop < toByte then [first, ⟨stop / 8, 0, 8 * (toByte - stop), 8 * (stop - fromByte)⟩]
  else [first]

/-- The bytes of the rate, lanes `0` to `16`. -/
def keccakRateBytes : Nat := 136

/-- The chunks of the rate, runs `[a, b)` of its bytes: chunk `i` is `[2 + 4i, 6 + 4i)`, the last
one cut at the rate's end. A `20`-byte word of a layout starts at a byte that is `2` modulo `4`, so
each of its limbs is one or two chunks (`sec:tab-keccak`, "Limbs"). -/
def keccakChunks : List (Nat × Nat) :=
  (List.range ((keccakRateBytes - 2 + 3) / 4)).map fun i ↦
    (2 + 4 * i, min (6 + 4 * i) keccakRateBytes)

/-- The runs `[a, b)` of the input's bytes that are input words: the chunks, then the heads, two
bytes each, which complete a limb that starts or ends at another byte. -/
def inputRuns : List (Nat × Nat) := keccakChunks ++ [(0, 2), (8, 10), (16, 18), (32, 34)]

/-- The runs `[a, b)` of the output's bytes that are output words: the chunks, the heads, then the
tail, a value's last two bytes. -/
def outputRuns : List (Nat × Nat) := keccakChunks ++ [(0, 2), (8, 10), (16, 18), (18, 20)]

/-- The words a claim on the output weighs: its `25` lanes, then its runs of bytes
(`outputRuns`). -/
def keccakOutputWords : Nat := 25 + outputRuns.length

/-- Output word `w`'s windows over the output's lanes. -/
def outputWordWindows (w : Nat) : List Window :=
  if w < 25 then [⟨w, 0, 64, 0⟩]
  else
    let (fromByte, toByte) := outputRuns.getD (w - 25) (0, 0)
    byteWindows fromByte toByte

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

/-- The `KECCAK` table's head: the state, the flag word `F`, the offsets of the nine message words,
of the capacity words and of the words written, and `fill`, the fill limb of a half word read
(`KeccakLayout.limb`). Its first `qkeccakSpare` (`14`) columns, all but `fill`, ride `q_keccak`'s
spare slots `50…63`, `F` slot `flagSlot`: each is an input word, its slot whole
(`inputWordWindows`). -/
def keccakHead : List String :=
  ["pc", "fp", "F", "o_0", "o_1", "o_2", "o_3", "o_4", "o_5", "o_6", "o_7", "o_8", "o_cap",
    "o_out", "fill"]

/-- `q_keccak`'s slot holding the `KECCAK` flag word `F`: the spare slots carry the head's columns
in order. -/
def flagSlot : Nat := qkeccakSlots + columnIndexByName keccakHead "F"

/-- The run words, the input words of runs of a slot's bits: the flags, bits of `F`, then the
input's runs of bytes (`inputRuns`). -/
def keccakRunWords : Nat := keccakFlagCount + inputRuns.length

/-- The input words: the run words, then the whole slots, the input lanes and the spare slots
(`wholeSlot`). -/
def keccakInputWords : Nat := keccakRunWords + 25 + qkeccakSpare

/-- The slot input word `v` is whole, past the run words: input lane `l` is slot `l`, and spare
slot `k` slot `qkeccakSlots + k`. -/
def wholeSlot (v : Nat) : Nat :=
  if v - keccakRunWords < 25 then v - keccakRunWords else qkeccakSlots + (v - keccakRunWords - 25)

/-- Input word `v`'s windows over `q_keccak`'s slots. -/
def inputWordWindows (v : Nat) : List Window :=
  if v < keccakFlagCount then [⟨flagSlot, v, 1, 0⟩]
  else if v < keccakRunWords then
    let (fromByte, toByte) := inputRuns.getD (v - keccakFlagCount) (0, 0)
    byteWindows fromByte toByte
  else [⟨wholeSlot v, 0, 64, 0⟩]

/-- A row's run words, from its input lanes and its flag word. -/
def runWords (lanes : KeccakState) (flags : UInt64) : List UInt64 :=
  let slot := fun s ↦ if s = flagSlot then flags else Keccak.lane lanes s
  (List.range keccakRunWords).map fun v ↦ wordOf (inputWordWindows v) slot

/-- The message words a `KECCAK` reads, the capacity words it reads, and the words a state takes in
memory, which it reads, and writes under `state`: its rate in a layout, then its capacity. -/
def keccakReads : Nat := 9
def keccakCapCells : Nat := 4
def keccakStateCells : Nat := keccakReads + keccakCapCells

/-- The read counts: the words read (the message words, the capacity words), then a state's words
written. -/
def keccakCounts : Nat := 2 * keccakStateCells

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

/-- A push of `constraints` and a pull of as many zeros, under `sepConstraint`: the bus balances
only if every constraint vanishes on every executed row (`sec:constraints`). -/
def constraints (f : Flushes) (constraints : List Form) : Flushes :=
  f.pair (Form.const sepConstraint :: constraints)
    (Form.const sepConstraint :: constraints.map fun _ ↦ Form.const 0)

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
  ["pc", "fp", "o1", "o2", "o3", "ptr", "v3_0", "v3_1", "v3_2", "cnt_ptr", "cnt_target",
    "cnt_local", "cnt_bc"]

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

/-- The `KECCAK` table's columns: the output words (`out_w`, `outputWords`), the input words (the
run words `inw_v`, `runWords`, then the input lanes `in_l` and the head's first `qkeccakSpare`
columns, each a whole slot of `q_keccak`), the rest of the head (`keccakHead`), the read counts
(`keccakCounts`), then `cnt_bc`. The output and input words are committed nowhere: their claims go
to the Keccak reduction (`keccakClaims`). -/
def keccakColumns : List String :=
  (List.range keccakOutputWords).map (fun w ↦ "out_" ++ decimalNumeral w) ++
    (List.range keccakRunWords).map (fun v ↦ "inw_" ++ decimalNumeral v) ++
    laneNames "in" ++ keccakHead ++
    (List.range keccakCounts).map (fun c ↦ "cnt_" ++ decimalNumeral c) ++ ["cnt_bc"]

def keccakOut : Nat := 0

def keccakInw : Nat := keccakOut + keccakOutputWords

def keccakIn : Nat := keccakInw + keccakRunWords

def keccakHeadAt : Nat := keccakIn + 25

def keccakCnt : Nat := keccakHeadAt + keccakHead.length

/-- The first committed column: the virtual ones are the output and input words before it. -/
def keccakCommitted : Nat := keccakInw + keccakInputWords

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
the pointer, and the cells at `ptr·o2` and at `fp·o3`, both holding the local word. -/
def flushesDeref : Flushes :=
  let c := columnIndexByName derefColumns
  let pc := c "pc"
  let fp := c "fp"
  let v3 := [c "v3_0", c "v3_1", c "v3_2"]
  let f : Flushes := {}
  let f := f.stateStep pc fp
  let f := f.bytecode pc (c "cnt_bc") opDeref
    [Form.col (c "o1"), Form.col (c "o2"), Form.col (c "o3"), Form.const 0, Form.const 0]
  let f := f.memoryCols (Form.prod fp (c "o1")) (c "cnt_ptr") [c "ptr"]
  let f := f.memoryCols (Form.prod (c "ptr") (c "o2")) (c "cnt_target") v3
  f.memoryCols (Form.prod fp (c "o3")) (c "cnt_local") v3

/-- The `JUMP` table's flushes: `next_pc = b·dest + (b + 1)·g·pc`,
`next_fp = b·frame + (b + 1)·fp`, and the constraints `b + v_cond·w` and `v_cond·(b + 1)`, which
force `b = [v_cond ≠ 0]` (`sec:tab-jump`). -/
def flushesJump : Flushes :=
  let c := columnIndexByName jumpColumns
  let pc := c "pc"
  let fp := c "fp"
  let b := c "b"
  let cond := c "v_cond"
  let f : Flushes := {}
  let f := f.stateDerived pc fp
    (((Form.prod b (c "v_pc")).add (Form.prod b pc 1)).add (Form.col pc 1))
    (((Form.prod b (c "v_fp")).add (Form.prod b fp)).add (Form.col fp))
  let f := f.bytecode pc (c "cnt_bc") opJump
    [Form.col (c "o_c"), Form.col (c "o_d"), Form.col (c "o_f"), Form.const 0, Form.const 0]
  let f := f.memoryCols (Form.prod fp (c "o_c")) (c "cnt_c") [cond]
  let f := f.memoryCols (Form.prod fp (c "o_d")) (c "cnt_d") [c "v_pc"]
  let f := f.memoryCols (Form.prod fp (c "o_f")) (c "cnt_f") [c "v_fp"]
  f.constraints [(Form.col b).add (Form.prod cond (c "w")), (Form.prod cond b).add (Form.col cond)]

/-- The columns whose sum, each times `x^shift`, is the state's bytes `[fromByte, toByte)`, at most
eight, from byte `0` of a limb, as pairs `(column, shift)`: the lane that they are, the lanes'
columns starting at `lanesAt`; else the longest of `runs`, whose columns start at `runsAt`, that
starts there, then the one of the bytes left, if any. Every limb of a word that a `KECCAK` reads or
writes is so made of one or two columns of the input (`inputLimb`) or of the output
(`outputLimb`), so the case of no run starting there never arises. -/
def limbColumns (lanesAt runsAt : Nat) (runs : List (Nat × Nat)) (fromByte toByte : Nat) :
    List (Nat × Nat) :=
  let column := fun run ↦ runsAt + runs.idxOf run
  if toByte ≤ fromByte then []
  else if fromByte % 8 = 0 ∧ toByte = fromByte + 8 then [(lanesAt + fromByte / 8, 0)]
  else
    match runs.find? fun run ↦ run.1 = fromByte ∧ run.2 ≤ toByte with
    | none => []
    | some (a, b) =>
      (column (a, b), 0) :: if b < toByte then [(column (b, toByte), 8 * (b - a))] else []

/-- The columns (`limbColumns`) of a limb read, which holds bytes `[a, b)` of the input state, or of
a fill limb, the column `fill`. -/
def inputLimb : Option (Nat × Nat) → List (Nat × Nat)
  | some (a, b) => limbColumns keccakIn (keccakInw + keccakFlagCount) inputRuns a b
  | none => [(keccakHeadAt + columnIndexByName keccakHead "fill", 0)]

/-- The columns (`limbColumns`) of a limb written, which holds bytes `[a, b)` of the output state; a
fill limb is zero. -/
def outputLimb : Option (Nat × Nat) → List (Nat × Nat)
  | some (a, b) => limbColumns keccakOut (keccakOut + 25) outputRuns a b
  | none => []

/-- `Σ flag · limb` over pairs of a flag's column and the columns of the limb under it
(`limbColumns`): with exactly one flag set, that flag's limb. -/
def selectedLimb (limbs : List (Nat × List (Nat × Nat))) : Form :=
  Form.sum (limbs.flatMap fun (flag, columns) ↦
    columns.map fun (column, shift) ↦ Form.prod flag column shift)

/-- The `KECCAK` table's flushes (`sec:tab-keccak`): the state step; the bytecode read (the eleven
offsets and the flag word `F`); the thirteen words read, message word `c` at `fp·o_c`, each of its
limbs `Σ_L F_L·m^L` over the read layouts `L`, `m^L` what the limb holds in `L` and `F_L` the flag
of `L`, then capacity word `k` at `g^k·fp·o_cap`; the words written, word `k` at `g^k·fp·o_out`,
each of its limbs `Σ_M F_M·d^M` over the write modes `M` that write word `k`, a capacity word its
two lanes. The write of word `0` is not gated, every write mode writing it; that of word `k ≥ 1` is,
by the flags of the write modes that write it (`memoryIfAny`). The bytecode sets one read layout's
flag and one write mode's (`keccakFlagWord`), so each sum is the limb under that flag. -/
def flushesKeccak : Flushes :=
  let c := fun name ↦ keccakHeadAt + columnIndexByName keccakHead name
  let fp := c "fp"
  let flag := fun (bit : Nat) ↦ keccakInw + bit
  let capacity := fun (lanesAt k : Nat) ↦
    [Form.col (lanesAt + 17 + 2 * k), Form.col (lanesAt + 18 + 2 * k), Form.const 0]
  let f : Flushes := {}
  let f := f.stateStep (c "pc") fp
  let f := f.bytecode (c "pc") (keccakCnt + keccakCounts) opKeccak
    ((List.range keccakReads).map (fun w ↦ Form.col (c "o_0" + w)) ++
      [Form.col (c "o_cap"), Form.col (c "o_out"), Form.col (c "F")])
  let f := (List.range keccakReads).foldl (fun f w ↦
    f.memory (Form.prod fp (c "o_0" + w)) (keccakCnt + w)
      ((List.range 3).map fun i ↦ selectedLimb (keccakLayouts.map fun layout ↦
        (flag (flagBitOfRead layout), inputLimb (layout.limb w i))))) f
  let f := (List.range keccakCapCells).foldl (fun f k ↦
    f.memory (Form.prod fp (c "o_cap") k) (keccakCnt + keccakReads + k) (capacity keccakIn k)) f
  (List.range keccakStateCells).foldl (fun f k ↦
    let modes := keccakWrites.filter (k < ·.words)
    let address := Form.prod fp (c "o_out") k
    let count := keccakCnt + keccakStateCells + k
    let values :=
      if k < keccakReads then
        (List.range 3).map fun i ↦ selectedLimb (modes.map fun mode ↦
          (flag (flagBitOfWrite mode), outputLimb (writtenLimb mode k i)))
      else capacity keccakOut (k - keccakReads)
    if k = 0 then f.memory address count values
    else f.memoryIfAny (modes.map fun mode ↦ flag (flagBitOfWrite mode)) address count values) f

/-- One instruction's table: its columns and its bus flushes. -/
structure Table where
  /-- Its opcode, also its index in `tables`. -/
  opcode : Nat
  columns : List String
  flushes : Flushes
  deriving Inhabited

def Table.width (t : Table) : Nat := t.columns.length

def Table.countColumns (t : Table) : List Nat :=
  (t.columns.zipIdx.filter fun (name, _) ↦ name.startsWith "cnt").map (·.2)

/-- The instruction tables, in opcode order. -/
def tables : List Table :=
  [⟨opXor, arithColumns, flushesArith opXor false⟩,
    ⟨opMul, arithColumns, flushesArith opMul true⟩,
    ⟨opSet, setColumns, flushesSet⟩,
    ⟨opDeref, derefColumns, flushesDeref⟩,
    ⟨opJump, jumpColumns, flushesJump⟩,
    ⟨opKeccak, keccakColumns, flushesKeccak⟩]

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

/-- The `KECCAK` columns committed nowhere: the output words and the input words. -/
def keccakVirtualColumns : List Nat :=
  (List.range (keccakCommitted - keccakOut)).map (globalColumnBases.getD opKeccak 0 + keccakOut + ·)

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
columns (every column but the `KECCAK` virtual columns) stacked by `stackOffsets`, a virtual column
nowhere. -/
def placementsOf (kappas : List Nat) : List (Option Placement) × Nat × Nat :=
  let blockCols := (List.range kappas.length).filter fun c ↦ c ∉ keccakVirtualColumns
  let (blockOffsets, totalLog) := stackOffsets (blockCols.map (kappas.getD · 0))
  let offsetOf := fun c ↦ blockOffsets.getD (blockCols.idxOf c) 0
  let placements := kappas.zipIdx.map fun (kappa, column) ↦
    if column ∈ keccakVirtualColumns then none
    else some ({ variableCount := kappa, index := offsetOf column } : Placement)
  let stackLog := max Whir.minLogStack totalLog
  (placements, stackLog,
    committedLanes (blockCols.map fun c ↦ 2 ^ kappas.getD c 0).sum stackLog)

/-- The layout of a bytecode, the memory's log-size and the tables' row counts; `none`, as the
deployed verifier rejects them, on a bytecode whose length is not a power of two (`log2Strict`)
or whose log-length is outside `busBits ≤ ℓ ≤ maxLogBytecode + busBits`, and on sizes outside the
window. It is also `none` on row counts not one per table, which the verifier never passes (it
reads one per table). A table's log-height is the least `h` with `rows ≤ 2^h` (`log2Ceil`), and at
least its floor (`tableLogFloors`). -/
def buildLayout (bytecode : List K) (logMemory : Nat) (tableRows : List Nat) : Option Layout :=
  match log2Strict bytecode.length with
  | none => none
  | some logLength =>
    if busBits ≤ logLength ∧ minLogMem ≤ logMemory ∧ logMemory ≤ maxLogMem ∧
        tableRows.all (· ≤ 2 ^ maxLogRows) ∧ logLength - busBits ≤ maxLogBytecode ∧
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
