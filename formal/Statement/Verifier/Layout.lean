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
def globalColumnCount : Nat := 5

/-- Global column `memory0`, the memory's low limb; then `memory1`, its high limb,
`memoryFinalCounters` and `bytecodeFinalCounters`. -/
def memory0 : Nat := 0
def memory1 : Nat := 1
def memoryFinalCounters : Nat := 2
def bytecodeFinalCounters : Nat := 3
/-- Global column `QKECCAK`, the Keccak reduction's committed column: per step, its input state's
lanes, a lane per slot, and in the slots left over the `KECCAK` table's own first committed columns
(`keccakSlot`). -/
def qkeccak : Nat := 4

def kBits : Nat := 64

/-- The Keccak reduction is sized for at least one block of `512` steps. -/
def keccakMinStepsLog : Nat := 9

def keccakBits : Nat := 1600

/-- A bit position is `z + 64 · lane`, in a cube of `2^11`. -/
def keccakLocalBits : Nat := 11

/-- The bits of a lane index, `25 ≤ 2^5`, and of a `q_keccak` slot: lane `l` of a step's input is
slot `l`, and the `2^5 - 25` slots above the lanes carry `KECCAK` columns (`keccakSlot`). -/
def keccakLaneBits : Nat := 5

/-- The `18`-byte values a `KECCAK` window writes (`keccakValueOffsets`, `windowCells`). -/
def keccakValues : Nat := 6

/-- A value's pieces, sixteen bits each. -/
def keccakValuePieces : Nat := 9

/-- The values' pieces: piece `9v + q` is the sixteen bits of the output from `keccakPieceBit` on. -/
def keccakPieces : Nat := keccakValuePieces * keccakValues

/-- The words a claim on the output weighs: its `25` lanes, then its `keccakPieces` pieces. -/
def keccakOutputWords : Nat := 25 + keccakPieces

/-- The bits of an output word's index, `keccakOutputWords ≤ 2^7`. -/
def keccakOutputWordBits : Nat := 7

/-- The output bit piece `p` starts at: bit `16q` of value `v`, `p = 9v + q`. -/
def keccakPieceBit (p : Nat) : Nat :=
  8 * keccakValueOffsets.getD (p / keccakValuePieces) 0 + 16 * (p % keccakValuePieces)

/-- The piece output bit `j` lies in, if any. -/
def keccakPieceOfBit (j : Nat) : Option Nat :=
  (List.range keccakValues).findSome? fun v ↦
    let first := 8 * keccakValueOffsets.getD v 0
    if first ≤ j ∧ j - first < 16 * keccakValuePieces then
      some (keccakValuePieces * v + (j - first) / 16)
    else none

/-- A step's output word `w < keccakOutputWords`, as a number: lane `w`, or for `w = 25 + p` the
piece `p`, the sixteen bits from `keccakPieceBit p` on. -/
def keccakOutputWord (output : KeccakState) (w : Nat) : Nat :=
  if w < 25 then (Keccak.lane output w).toNat
  else
    let b := keccakPieceBit (w - 25)
    (Keccak.lane output (b / 64)).toNat / 2 ^ (b % 64) % 2 ^ 16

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

/-- `memory` when the column `flag` is `1`. The push's counter is
`count·(1 + flag·(g + 1))`: `g·count` at `1`, and the pull's `count` at `0`, so the pair cancels
and touches no cell. -/
def memoryIf (f : Flushes) (flag : Nat) (address : Form) (count : Nat) (values : List Form) :
    Flushes :=
  f.counted [Form.const sepMem, address]
    (Form.sum [Form.col count, Form.prod flag count 1, Form.prod flag count]) count values

/-- `memory` holding the columns, a missing high limb zero. -/
def memoryCols (f : Flushes) (address : Form) (count : Nat) (columns : List Nat) : Flushes :=
  f.memory address count
    (columns.map (Form.col ·) ++ List.replicate (2 - columns.length) (Form.const 0))

end Flushes

/-! ### The instruction tables -/

/-- The index of a column by name (every name the tables use is in its list). -/
def columnIndexByName (columns : List String) (name : String) : Nat := columns.idxOf name

/-- The columns of the `XOR` and `MUL` tables. -/
def arithColumns : List String :=
  ["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "vb_0", "vb_1", "cnt_a", "cnt_b", "cnt_c",
    "cnt_bc"]

def setColumns : List String := ["pc", "fp", "o", "k_0", "k_1", "cnt", "cnt_bc"]

def derefColumns : List String :=
  ["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr", "v3_0", "v3_1", "cnt_ptr", "cnt_target",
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

/-- The `KECCAK` table's columns: the operands, its fourteen flags in the order of their bits in
the bytecode (`KeccakMode.flags`: the layout flags, the output flags `out_two` for cell `1` and
`out_all` for cells `2…12`, place mode `read_out`, the window flags `win_0 … win_14`, the padding
flag `pad`), the read limb that holds no lane (`free`), the input lanes (`in_l`, one of
`q_keccak`'s slots each), the output words (the lanes `out_l`, then the pieces `piece_p`, claimed
by the Keccak reduction, committed nowhere), then the read counts. The first `qkeccakSpare` (`7`)
committed columns, `pc` through `o_tail`, ride `q_keccak`'s spare slots `25…31`
(`keccakSlotOf`). -/
def keccakColumns : List String :=
  ["pc", "fp", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_b8", "o_cap", "o_out", "odd_in",
    "odd_out", "out_two", "out_all", "read_out"] ++
    (List.range 8).map (fun k ↦ "win_" ++ decimalNumeral (2 * k)) ++ ["pad", "free"] ++
    laneNames "in" ++ laneNames "out" ++
    (List.range keccakPieces).map (fun i ↦ "piece_" ++ decimalNumeral i) ++
    (List.range 26).map (fun c ↦ "cnt_" ++ decimalNumeral c) ++ ["cnt_bc"]

def keccakIn : Nat := columnIndexByName keccakColumns "in_0"

def keccakOut : Nat := columnIndexByName keccakColumns "out_0"

def keccakPiece : Nat := columnIndexByName keccakColumns "piece_0"

def keccakCnt : Nat := columnIndexByName keccakColumns "cnt_0"

/-- The first of the fourteen flag columns, `odd_in`: flag `k` (`KeccakMode.flags`) is the column
`keccakFlag + k`. -/
def keccakFlag : Nat := columnIndexByName keccakColumns "odd_in"

/-- The slots of `q_keccak` the input lanes take. -/
def qkeccakSlots : Nat := 25

/-- The slots of `q_keccak` left over, `2^keccakLaneBits - qkeccakSlots`, which carry `KECCAK`
columns. -/
def qkeccakSpare : Nat := 2 ^ keccakLaneBits - qkeccakSlots

/-- The local `KECCAK` columns outside the value lanes (`keccakIn ≤ l < keccakCnt`), in
order. -/
def keccakCommitted : List Nat :=
  (List.range keccakColumns.length).filter fun l ↦ ¬ (keccakIn ≤ l ∧ l < keccakCnt)

/-- The `q_keccak` slot of a local `KECCAK` column (past the table's base), if it has one: input
lane `l` (local column `keccakIn + l`) is slot `l`, and the first `qkeccakSpare` committed columns
take the slots from `qkeccakSlots` on, in order. The two parts have disjoint keys
(`keccakSlotOf_disjoint`), so the order in which they are tried does not matter. -/
def keccakSlotOf (l : Nat) : Option Nat :=
  if keccakIn ≤ l ∧ l < keccakIn + 25 then some (l - keccakIn)
  else ((keccakCommitted.take qkeccakSpare).idxOf? l).map (qkeccakSlots + ·)

/-- Each limb of an `E` product, its terms `g^e · va_j · vb_k` as `(j, k, e)`, folded by
`y² = x·y + 1` and `x = g`. -/
def towerLanes : List (List (Nat × Nat × Nat)) :=
  [[(0, 0, 0), (1, 1, 0)], [(0, 1, 0), (1, 0, 0), (1, 1, 1)]]

/-- The flushes of the `XOR` table (`multiply` false) and the `MUL` table: the state step, the
bytecode read, the operands' cells at `fp·o_a` and `fp·o_b`, and the cell at `fp·o_c` holding the
result (the limbs' sums, or the product by `towerLanes`). -/
def flushesArith (opcode : Nat) (multiply : Bool) : Flushes :=
  let c := columnIndexByName arithColumns
  let va := [c "va_0", c "va_1"]
  let vb := [c "vb_0", c "vb_1"]
  let result : List Form :=
    if multiply then
      towerLanes.map fun lane ↦
        Form.sum (lane.map fun (j, k, e) ↦ Form.prod (va.getD j 0) (vb.getD k 0) e)
    else (List.range 2).map fun i ↦ (Form.col (va.getD i 0)).add (Form.col (vb.getD i 0))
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
  let k := [c "k_0", c "k_1"]
  let f : Flushes := {}
  let f := f.stateStep (c "pc") (c "fp")
  let f := f.bytecode (c "pc") (c "cnt_bc") opSet
    (Form.col (c "o") :: k.map (Form.col ·) ++ [Form.const 0, Form.const 0])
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
  let v3 := [c "v3_0", c "v3_1"]
  let gated := fun lane ↦ [Form.col lane, Form.prod fPc lane, Form.prod fFp lane]
  let store : List Form :=
    [Form.sum (gated (v3.getD 0 0) ++ [Form.prod fPc pc 2, Form.prod fFp fp]),
      Form.sum (gated (v3.getD 1 0))]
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

/-- The pieces in limb `t < 4` of a `KECCAK` window at byte `2k` of value `v`, as `(piece, m)`:
piece `piece` at bit `16m` of the limb. The window holds the value's `2 · keccakValuePieces` bytes
from byte `2k` of the four limbs on. -/
def windowPieces (v t k : Nat) : List (Nat × Nat) :=
  (List.range 4).filterMap fun m ↦
    if k ≤ 4 * t + m ∧ 4 * t + m - k < keccakValuePieces then
      some (keccakValuePieces * v + (4 * t + m - k), m)
    else none

/-- The windows a padding byte fits after, at byte `2k ≤ 12`. -/
def padWindows : Nat := 7

/-- The padding byte of a window at byte `2k` in limb `t < 4` of its pair, as the bit it is at, if
there: byte `2k + 2 · keccakValuePieces`, right after the value. -/
def padBit (t k : Nat) : Option Nat :=
  let byte := 2 * k + 2 * keccakValuePieces
  if k < padWindows ∧ byte / 8 = t then some (8 * (byte % 8)) else none

/-- The `KECCAK` table's flushes: the state step, the bytecode read (the offsets, then the flags
in one slot, flag `k` as `g^k`, which the constraints make bits), then the thirteen cells read
(four addressed ones, the tail run, `b8`, the cap run) and the thirteen written, each holding its
lanes in the layout its flag names (`cellLanes`, `LeanIsa.lean`): a read cell's free limb is the
column `free`, a written one's zero. In place mode a read limb holding lane `e` in the even layout
adds `read_out · (in_e + out_e)`: the output lane. Under the window flag `win_{2k}` written limb
`t` of value `v`'s cell pair (`keccakValueOfCell`), which holds lane `e` in the even layout, adds
`win_{2k} · (out_e + w)`, `w` the window's limb, its pieces at their bits (`windowPieces`), and
`pad · win_{2k}` times the padding byte where it falls (`padBit`). Output cell `0` is always
written, cell `1` when `out_two` is `1`, and cells `2…12` when `out_all` is `1` (`memoryIf`). -/
def flushesKeccak : Flushes :=
  let c := columnIndexByName keccakColumns
  let oM := ["o_m0", "o_m1", "o_m2", "o_m3"].map c
  let fp := c "fp"
  let readOut := c "read_out"
  let f : Flushes := {}
  let f := f.stateStep (c "pc") fp
  let flags := Form.sum ((List.range 14).map fun k ↦ Form.col (keccakFlag + k) k)
  let f := f.bytecode (c "pc") (c "cnt_bc") opKeccak
    ((oM ++ ["o_tail", "o_b8", "o_cap", "o_out"].map c).map (Form.col ·) ++ [flags])
  let address := fun (cell : Nat) ↦
    if cell < 4 then Form.prod fp (oM.getD cell 0)
    else if cell < 8 then Form.prod fp (c "o_tail") (cell - 4)
    else if cell = 8 then Form.prod fp (c "o_b8")
    else Form.prod fp (c "o_cap") (cell - 9)
  let pad := c "pad"
  let window := fun (v t : Nat) (lane : Option Nat) ↦ Form.sum ((List.range 8).flatMap fun k ↦
    let win := keccakFlag + 5 + k
    (windowPieces v t k).map (fun (piece, m) ↦ Form.prod win (keccakPiece + piece) (16 * m)) ++
      (lane.map fun l ↦ Form.prod win (keccakOut + l)).toList ++
      (padBit t k).toList.map fun bit ↦ Form.prod pad win bit)
  let pick := fun (h : Nat) (p : Option Nat × Option Nat) ↦ if h = 0 then p.1 else p.2
  let lane := fun (base : Nat) (l : Option Nat) ↦ l.map (base + ·)
  let f := (List.range 13).foldl (fun f cell ↦
    let values := ([0, 1] : List Nat).map fun h ↦
      let e := pick h (cellLanes false cell)
      let limb := layoutLimb (lane keccakIn e) (lane keccakIn (pick h (cellLanes true cell)))
        (c "odd_in") (some (c "free"))
      match e with
      | some e => (limb.add (Form.prod readOut (keccakIn + e))).add
          (Form.prod readOut (keccakOut + e))
      | none => limb
    f.memory (address cell) (keccakCnt + cell) values) f
  (List.range 13).foldl (fun f cell ↦
    let values := ([0, 1] : List Nat).map fun h ↦
      let e := pick h (cellLanes false cell)
      let layout := layoutLimb (lane keccakOut e) (lane keccakOut (pick h (cellLanes true cell)))
        (c "odd_out") none
      match keccakValueOfCell cell with
      | some (v, t) => layout.add (window v (2 * t + h) e)
      | none => layout
    let count := keccakCnt + 13 + cell
    if cell = 0 then f.memory (Form.prod fp (c "o_out")) count values
    else f.memoryIf (if cell = 1 then c "out_two" else c "out_all")
      (Form.prod fp (c "o_out") cell) count values) f

/-- The `KECCAK` table's constraints, `f·(f + 1)` for each of its fourteen flags `f`: the flags are
bits. The bytecode read binds only their combination `Σ_k g^k f_k`, which pins bits alone, as
`1, g, …, g^13` are independent over `GF(2)` (`doc/leanvm`, `sec:tab-keccak`). -/
def keccakConstraints (columns : List E) : List E :=
  (List.range 14).map fun k ↦
    let flag := columns.getD (keccakFlag + k) 0
    flag * flag + flag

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
    ⟨opKeccak, keccakColumns, flushesKeccak, keccakConstraints⟩]

/-- The row a padding row holds, zero but for `KECCAK`'s output words from `keccakOut` on, a
padding row permuting zeros (`keccakF1600` of the zero state). -/
def Table.padding (t : Table) : List E :=
  let output := keccakF1600 (Vector.replicate 25 0)
  (List.range t.width).map fun i ↦
    if t.opcode = opKeccak ∧ keccakOut ≤ i ∧ i < keccakOut + keccakOutputWords then
      eOfNat (keccakOutputWord output (i - keccakOut))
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
  /-- Every global column's placement; `none` for a `KECCAK` output word. -/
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

/-- The claim as an equality weight on the stack; `none` for a column nothing commits (a
`KECCAK` output word), whose claim never reaches the stack. -/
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

/-- The `KECCAK` output words' global columns. -/
def keccakOutputColumns : List Nat :=
  (List.range keccakOutputWords).map (globalColumnBases.getD opKeccak 0 + keccakOut + ·)

/-- Every column's log-size, in global order: the framework's, `q_keccak`'s, then each table's
block. -/
def columnKappas (logMemory logBytecode : Nat) (tableLogHeights : List Nat) : List Nat :=
  let qkeccakKappa := tableLogHeights.getD opKeccak 0 + keccakLaneBits
  [logMemory, logMemory, logMemory, logBytecode, qkeccakKappa] ++
    tables.flatMap fun t ↦ List.replicate t.width (tableLogHeights.getD t.opcode 0)

/-- The level-0 lanes a commitment to the first `placed` words of a `2^stackLog`-word stack
encodes (`doc/leanvm`, `sec:pcs-opt`): lane `l` holds the `2^(stackLog − ℓ_0)` words from
`l·2^(stackLog − ℓ_0)` on, and the lanes past the placed words are zero. -/
def committedLanes (placed stackLog : Nat) : Nat :=
  (placed + 2 ^ (stackLog - Whir.initialFold) - 1) / 2 ^ (stackLog - Whir.initialFold)

/-- The placements of every column, the stack's log-size and its committed lanes: the committed
columns (every column but those with a `q_keccak` slot, the `KECCAK` input lanes and the table's
first seven committed columns, and the `KECCAK` output words) stacked by `stackOffsets`, a column
with a slot at `q_keccak`'s offset plus its slot's `2^κ` words, an output word nowhere. -/
def placementsOf (kappas : List Nat) : List (Option Placement) × Nat × Nat :=
  let blockCols := (List.range kappas.length).filter fun c ↦
    (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns
  let (blockOffsets, totalLog) := stackOffsets (blockCols.map (kappas.getD · 0))
  let offsetOf := fun c ↦ blockOffsets.getD (blockCols.idxOf c) 0
  let placements := kappas.zipIdx.map fun (kappa, column) ↦
    match keccakSlot column with
    | some slot =>
      some ({ variableCount := kappa, index := offsetOf qkeccak + slot * 2 ^ kappa } : Placement)
    | none =>
      if column ∈ keccakOutputColumns then none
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
