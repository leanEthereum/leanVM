import LeanVM.Prover.Fast.Prover
import Spec.LeanIsa

/-!
# Tests: the `KECCAK` step

`executeWith` on a `KECCAK` (`Spec/LeanIsa.lean`), evaluated: the reader is a list of words by
index, so every check is a compiled `#guard`.

* The flags: every combination the guest's and the compiler's `KECCAK`s write is valid
  (`KeccakFlagBits.valid`), and the combinations the instruction set excludes are not.
* Two permutations computed outside Lean: Keccak-256 of the empty message, its digest written in
  the even layout, and the first permutation of the executor test `keccak_permutes_in_both_layouts`
  (leanVM `990b9352`), its state written in either layout, one, two or thirteen cells.
* The value slots: the input `keccakInput` forms under `val`, against the state written by hand
  from bytes, and its failures, a message cell holding a value bit or a slot holding a byte from
  `18` on; without `val`, a nonzero slot.
* The rows of the executor test `value_and_placed_rows_prove` (leanVM `f944f5b3c2`), their
  Keccak-256 values computed outside Lean, and the test's forgeries; a placed write at every byte.
-/

namespace LeanVMTests.Semantics.Keccak

open LeanVM.Parameters LeanVM.Semantics

/-! ## The flags -/

/-- The guest's and the compiler's flag combinations, a placed write's byte `2c` any: the sponge's
blocks and the duplex (`keccak`), and the signature rows (`keccak_row`). -/
def guestFlags (c : Fin 8) : List KeccakFlagBits :=
  [{}, { odd := true }, { outTwo := true }, { odd := true, outTwo := true }, { outAll := true },
    { odd := true, outAll := true }, { outAll := true, outOdd := true },
    { outTwo := true, place := some c }, { odd := true, outTwo := true, place := some c },
    { val := true, outTwo := true, place := some c }]

#guard (List.finRange 8).all fun c ↦ (guestFlags c).all (·.valid)

/-- Combinations the instruction set excludes: both outputs, a placed write without the two-cell
write, with all thirteen cells or in the odd output layout, the value slots in the odd layout. -/
def rejectedFlags : List KeccakFlagBits :=
  [{ outTwo := true, outAll := true }, { place := some 0 }, { outAll := true, place := some 3 },
    { outTwo := true, outOdd := true, place := some 7 }, { odd := true, val := true },
    { odd := true, val := true, outTwo := true, place := some 0 }]

#guard rejectedFlags.all fun f ↦ !f.valid

#guard [({} : KeccakFlagBits).written, ({ outTwo := true } : KeccakFlagBits).written,
  ({ outAll := true } : KeccakFlagBits).written] = [1, 2, 13]

/-! ## The step on a memory

The `KECCAK` under test reads its seventeen cells at `g^2, …, g^18` (cell `c` at `g^(2 + c)`: the
four `o_m`, the tail from `g^6`, `o_b8 = g^10`, the capacity from `g^11`, the slots `g^15` and
`g^17`) and writes its output from `g^20`; the frame is `1`. A memory is a list of words by
index. -/

/-- A word from its limbs' lanes. -/
def w (lo hi : UInt64) : E := E.ofLimbs (K.ofLane lo) (K.ofLane hi) 0

/-- The memory of the words `words`, word `(i, x)` at `g^i`. -/
def memoryOf (words : List (Nat × E)) (a : K) : Option E :=
  (words.find? fun p ↦ addressOfIndex p.1 = a).map (·.2)

/-- The `KECCAK` with the flags `f`. -/
def ins (f : KeccakFlags) : LeanIsaInstruction :=
  .keccak (fun i ↦ addressOfIndex (2 + i.val)) (addressOfIndex 6) (addressOfIndex 10)
    (addressOfIndex 11) (addressOfIndex 20) (pair (addressOfIndex 15) (addressOfIndex 17)) f

/-- The seventeen cells: thirteen state cells, then the slots' four cells, zero past `slots`'s
end. -/
def cells17 (state : Fin 13 → E) (slots : List E := []) (c : Fin 17) : E :=
  if h : c.val < 13 then state ⟨c.val, h⟩ else slots.getD (c.val - 13) 0

/-- The memory of the cells `cells`, but the cells `skip` names, and the output cells `out`. -/
def memory (cells : Fin 17 → E) (out : List E) (skip : List Nat) : K → Option E :=
  memoryOf ((((List.finRange 17).filter fun c ↦ c.val ∉ skip).map fun c ↦ (2 + c.val, cells c)) ++
    ((List.range out.length).zip out).map fun (i, x) ↦ (20 + i, x))

/-- The step at the registers `(1, 1)`: `some (g, 1)` when it holds. -/
def run1 (f : KeccakFlags) (cells : Fin 17 → E) (out : List E) (skip : List Nat := []) :
    Option (Registers K) :=
  executeWith (memory cells out skip) ⟨1, 1⟩ (ins f)

/-! ### The layouts, the bytes and the outputs, by hand -/

/-- A cell's lane: its high limb's if `hi`, else its low limb's. -/
def limbOf (x : E) (hi : Bool) : UInt64 := (x.limb (if hi then 1 else 0)).lane

/-- The state thirteen cells hold in the even layout: lanes `2c` and `2c + 1` in cell `c < 8`, lane
`16` in cell `8`'s low limb, lanes `2c − 1` and `2c` in cell `c ≥ 9`. -/
def evenLanes (cells : Fin 13 → E) : KeccakState :=
  Vector.ofFn fun l ↦
    if l.val < 17 then limbOf (cells ⟨l.val / 2, by have := l.isLt; omega⟩) (l.val % 2 = 1)
    else limbOf (cells ⟨(l.val + 1) / 2, by have := l.isLt; omega⟩) (l.val % 2 = 0)

/-- The state thirteen cells hold in the odd layout: lane `0` in cell `0`'s high limb, lanes
`2c − 1` and `2c` in cell `c ≥ 1`. -/
def oddLanes (cells : Fin 13 → E) : KeccakState :=
  Vector.ofFn fun l ↦
    if l.val = 0 then limbOf (cells 0) true
    else limbOf (cells ⟨(l.val + 1) / 2, by have := l.isLt; omega⟩) (l.val % 2 = 0)

/-- The thirteen cells holding the state `s` in the even layout, cell `8`'s high limb zero. -/
def evenCells (s : KeccakState) (c : Fin 13) : E :=
  if c.val < 8 then w s[2 * c.val]! s[2 * c.val + 1]!
  else if c.val = 8 then w s[16] 0
  else w s[2 * c.val - 1]! s[2 * c.val]!

/-- The eight little-endian bytes of a lane. -/
def bytes (x : UInt64) : List UInt8 := (List.range 8).map fun i ↦ (x >>> (8 * i).toUInt64).toUInt8

/-- The lane of eight little-endian bytes. -/
def wordOf (bs : List UInt8) : UInt64 := bs.foldr (fun b acc ↦ acc <<< 8 ||| b.toUInt64) 0

/-- The `200` bytes of a state, lane by lane. -/
def bytesOf (s : KeccakState) : List UInt8 := s.toList.flatMap bytes

/-- The state of `200` bytes. -/
def stateOf (bs : List UInt8) : KeccakState := Vector.ofFn fun l ↦ wordOf ((bs.drop (8 * l)).take 8)

/-- Cells holding `bs`, sixteen bytes to a cell. -/
def cellsOfBytes (bs : List UInt8) : List E :=
  (List.range (bs.length / 16)).map fun k ↦
    w (wordOf ((bs.drop (16 * k)).take 8)) (wordOf ((bs.drop (16 * k + 8)).take 8))

/-- A value slot holding `v`: its bytes from `0`, zero to byte `32`. -/
def slot (v : List UInt8) : List E := cellsOfBytes (v ++ List.replicate (32 - v.length) 0)

/-- An output's value: lanes `0`, `1`, then lane `2`'s low two bytes. -/
def valueOf (s : KeccakState) : List UInt8 := bytes s[0] ++ bytes s[1] ++ (bytes s[2]).take 2

/-- A placed write's two cells: the value at byte `2c` of their `32` bytes, the others `fill`'s. -/
def placedOut (c : Nat) (fill value : List UInt8) : List E :=
  cellsOfBytes (fill.take (2 * c) ++ value ++ fill.drop (2 * c + 18))

/-- Two fills of a placed write's other bytes. -/
def fill : List UInt8 := (List.range 32).map fun i ↦ (0x40 + i).toUInt8
def fill' : List UInt8 := List.replicate 32 0xEE

/-- The bytes `v` with byte `k`'s top bit flipped. -/
def flipByte (k : Nat) (v : List UInt8) : List UInt8 :=
  v.mapIdx fun i b ↦ if i = k then b ^^^ 0x80 else b

/-- The output cells with the first cell's lowest bit flipped. -/
def flip (out : List E) : List E := out.modifyHead (· + w 1 0)

/-- The cells of a list, zero past its end. -/
def cellsOf (l : List E) (c : Fin 13) : E := l.getD c.val 0

/-- The cells `cells` with cell `c` set to `x`. -/
def upd {n : Nat} (cells : Fin n → E) (c : Nat) (x : E) : Fin n → E := fun c' ↦
  if c'.val = c then x else cells c'

/-! ## Keccak-256 of the empty message

The block in the even layout: the padding byte `0x01` at byte `0`, its last bit in cell `8`. The
digest `c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`, little endian by lane. -/

def emptyCells : Fin 13 → E := fun c ↦
  if c.val = 0 then w 1 0 else if c.val = 8 then w 0x8000000000000000 0 else 0

def emptyDigest : List E := [w 0x3c23f7860146d2c5 0xc003c7dcb27d7e92,
  w 0x3b2782ca53b600e5 0x70a4855d04d8fa7b]

#guard evenLanes emptyCells = Vector.ofFn fun l ↦ if l.val = 0 then 1 else
  if l.val = 16 then 0x8000000000000000 else 0
#guard keccakInput {} (cells17 emptyCells) = some (evenLanes emptyCells)

-- Both digest cells.
#guard run1 { outTwo := true } (cells17 emptyCells) emptyDigest = some ⟨g, 1⟩
-- Cell `8`'s high limb holds no lane in the even layout: it is ignored.
#guard run1 { outTwo := true } (cells17 (upd emptyCells 8 (w 0x8000000000000000 0x5555)))
  emptyDigest = some ⟨g, 1⟩
-- A wrong digest cell, a message cell missing, a slot cell missing, the second cell missing.
#guard run1 { outTwo := true } (cells17 emptyCells) (flip emptyDigest) = none
#guard run1 { outTwo := true } (cells17 emptyCells) emptyDigest [5] = none
#guard run1 { outTwo := true } (cells17 emptyCells) emptyDigest [16] = none
#guard run1 { outTwo := true } (cells17 emptyCells) (emptyDigest.take 1) = none
-- The first cell alone: the second is not read.
#guard run1 {} (cells17 emptyCells) (emptyDigest.take 1) = some ⟨g, 1⟩
-- Without `val`, every slot cell must be zero.
#guard (List.range 4).all fun k ↦
  run1 { outTwo := true } (cells17 emptyCells ((List.replicate 4 0).set k (w 0 1))) emptyDigest ==
    none

/-! ## One, two or thirteen cells, in either layout (`keccak_permutes_in_both_layouts`)

The executor test's cells: the words `a, b` twice, the padding's first byte in cell `4`, its last
bit in cell `8`, whose high limb `0x5555` holds no lane, a zero capacity; the thirteen output cells
in the odd layout as leanVM's verifier computes them (their first four lanes the Keccak-256 digest
`456db617edafbf8d35b9f83bbe63fd305a2a1a857a7d16775e00d9e0374917d9` of the `64` message bytes). -/

def kA : E := w 0x0123456789abcdef 0xfedcba9876543210
def kB : E := w 0xdeadbeefcafebabe 0x0badf00d0badf00d

def kIn : Fin 13 → E := cellsOf [kA, kB, kA, kB, w 1 0, 0, 0, 0, w 0x8000000000000000 0x5555]

def kOut : Fin 13 → E :=
  cellsOf [w 0x0 0x8dbfafed17b66d45, w 0x30fd63be3bf8b935 0x77167d7a851a2a5a,
    w 0xd9174937e0d9005e 0xa6a08643e0752e62, w 0x96fa9d5eb49e3867 0xd3075d1a22781d5,
    w 0x81ae728bf7328686 0xf51da81b6f1b6499, w 0xdaf2a8af5b43dbf9 0xdbf85b3cc1312641,
    w 0x993d35c56291827e 0x47fd59ac60e225e2, w 0x36607d1d9e6abed 0x6cee5561314ca0f3,
    w 0x3e20ee955c09012e 0x8a928dc9e22c3dcf, w 0x7f24a1dac6837929 0xd22b33eacce5fcd2,
    w 0x2b1e71fdcd52b881 0x427618061608ac91, w 0x44c480aa40bfdbf9 0x7a29ee993739ddb0,
    w 0xf7f9aa87f90247d1 0xe5177d767bf6bd92]

/-- The output in the even layout. -/
def kOutEven : List E := (List.finRange 13).map (evenCells (oddLanes kOut))

#guard keccakF1600 (evenLanes kIn) = oddLanes kOut

-- Thirteen cells in the odd layout, then in the even layout.
#guard run1 { outAll := true, outOdd := true } (cells17 kIn) (List.ofFn kOut) = some ⟨g, 1⟩
#guard run1 { outAll := true } (cells17 kIn) kOutEven = some ⟨g, 1⟩
-- Output cell `0`'s low limb holds no lane in the odd layout: it is written zero.
#guard run1 { outAll := true, outOdd := true } (cells17 kIn) (flip (List.ofFn kOut)) = none
-- The state in the other layout, a capacity cell wrong, the last cell missing.
#guard run1 { outAll := true } (cells17 kIn) (List.ofFn kOut) = none
#guard run1 { outAll := true, outOdd := true } (cells17 kIn) ((List.ofFn kOut).set 11 0) = none
#guard run1 { outAll := true, outOdd := true } (cells17 kIn) ((List.ofFn kOut).take 12) = none
-- Two cells and one cell, in either layout; the cells past them are not read.
#guard run1 { outTwo := true, outOdd := true } (cells17 kIn) ((List.ofFn kOut).take 2) =
  some ⟨g, 1⟩
#guard run1 { outTwo := true } (cells17 kIn) (kOutEven.take 2) = some ⟨g, 1⟩
#guard run1 { outOdd := true } (cells17 kIn) [kOut 0] = some ⟨g, 1⟩
#guard run1 {} (cells17 kIn) (kOutEven.take 1) = some ⟨g, 1⟩
#guard run1 { outTwo := true } (cells17 kIn) ((List.ofFn kOut).take 2) = none
#guard run1 {} (cells17 kIn) [kOut 0] = none

-- The output read back as the next block's input in the odd layout: cell `0`'s low limb, which
-- holds no lane, is ignored.
#guard keccakInput { odd := true } (cells17 kOut) = some (oddLanes kOut)
#guard keccakInput { odd := true } (cells17 (upd kOut 0 (w 7 (kOut 0 |>.limb 1).lane))) =
  some (oddLanes kOut)

/-! ## The value slots

Cells in the even layout, every limb nonzero but the value bytes `40` to `75`: lanes `5` to `8` and
lane `9`'s low half, in cells `2` to `4`. Under `val` the input is the cells' state with bytes `40`
to `57` the first slot's value and bytes `58` to `75` the second's. -/

/-- A sample lane. -/
def P (n : Nat) : UInt64 := (n.toUInt64 + 1) * 0x0101010101010101

def cVal : Fin 13 → E := fun c ↦
  if c.val = 2 then w (P 4) 0 else if c.val = 3 then 0
  else if c.val = 4 then w 0 (P 9 &&& 0xFFFFFFFF00000000)
  else w (P (2 * c.val)) (P (2 * c.val + 1))

/-- Two values. -/
def v0 : List UInt8 := (List.range 18).map fun i ↦ (0xA0 + i).toUInt8
def v1 : List UInt8 := (List.range 18).map fun i ↦ (0xC0 + i).toUInt8

/-- The state `s` with its bytes `40` to `75` the values `a` and `b`. -/
def withValues (s : KeccakState) (a b : List UInt8) : KeccakState :=
  stateOf ((bytesOf s).take 40 ++ a ++ b ++ (bytesOf s).drop 76)

#guard keccakInput { val := true } (cells17 cVal (slot v0 ++ slot v1)) =
  some (withValues (evenLanes cVal) v0 v1)
#guard run1 { val := true, outTwo := true } (cells17 cVal (slot v0 ++ slot v1))
  ((List.finRange 13).map (evenCells (keccakF1600 (withValues (evenLanes cVal) v0 v1))) |>.take 2) =
  some ⟨g, 1⟩
-- Without `val` the slots are not read as values: nonzero, they fail.
#guard keccakInput {} (cells17 cVal (slot v0 ++ slot v1)) = none
-- A value bit in a message cell: lanes `5` to `8`, lane `9`'s bits `0` and `31` (its high half,
-- set in `cVal`, is no value's).
#guard [upd cVal 2 (w (P 4) 1), upd cVal 3 (w 1 0), upd cVal 3 (w 0 1), upd cVal 4 (w 1 0),
    upd cVal 4 (w 0 (P 9 &&& 0xFFFFFFFF00000000 ||| 1)),
    upd cVal 4 (w 0 (P 9 &&& 0xFFFFFFFF00000000 ||| 0x80000000))].all fun c ↦
  keccakInput { val := true } (cells17 c (slot v0 ++ slot v1)) == none
-- A slot holding a byte from `18` on: byte `18` and byte `24` of either slot.
#guard [(slot v0).set 1 (w 0x10000 0) ++ slot v1, (slot v0).set 1 (w 0 1) ++ slot v1,
    slot v0 ++ (slot v1).set 1 (w 0x10000 0), slot v0 ++ (slot v1).set 1 (w 0 1)].all fun s ↦
  keccakInput { val := true } (cells17 cVal s) == none

/-! ## `value_and_placed_rows_prove`

The executor test's four rows: two chain steps, each over `P` (`39` bytes and a tag) and a value,
the first's from a slot, the second's the first's output, byte `58`'s padding `0x01` in their second
slot; a node over a sibling and the second step's output; an even row without values. Each writes
its value, the first `18` bytes of its Keccak-256, computed outside Lean, at byte `0`, `0`, `4` and
`10` of two cells. -/

/-- The test's bytes: `n` of them, byte `i` the low byte of `i · seed + 5`. -/
def seq (n seed : Nat) : List UInt8 := (List.range n).map fun i ↦ (i * seed + 5).toUInt8

/-- `P` and the tag. -/
def pre (tag : UInt8) : List UInt8 := seq 39 13 ++ [tag]

/-- The message in one block of `144` bytes, padded. -/
def padded (msg : List UInt8) : List UInt8 :=
  (msg ++ List.replicate (144 - msg.length) 0).mapIdx fun i b ↦
    if i = msg.length then b ^^^ 0x01 else if i = 135 then b ^^^ 0x80 else b

/-- The block with its bytes `40` to `75`, the values', zero. -/
def zeroValues (block : List UInt8) : List UInt8 :=
  block.mapIdx fun i b ↦ if 40 ≤ i ∧ i < 76 then 0 else b

/-- The message cells of a block in the even layout, cell `8`'s high limb `fill`, a zero
capacity. -/
def messageCells (block : List UInt8) (fill : UInt64) : Fin 13 → E := fun c ↦
  if c.val < 8 then (cellsOfBytes block).getD c.val 0
  else if c.val = 8 then w (wordOf ((block.drop 128).take 8)) fill else 0

def x0 : List UInt8 := seq 18 29
def sib : List UInt8 := seq 18 31
def around : List UInt8 := seq 32 37
def evenMsg : List UInt8 := seq 120 41

/-- The four values: `th(P₁ ‖ x0)`, `th(P₂ ‖ s1)`, `th(P₃ ‖ sib ‖ s2)`, `th(evenMsg)`. -/
def s1 : List UInt8 :=
  [0x15, 0xEF, 0x18, 0x1A, 0x93, 0x32, 0x40, 0x24, 0xD3, 0xA6, 0xF9, 0xC8, 0xE9, 0x56, 0x1C, 0x32,
    0x05, 0x2E]
def s2 : List UInt8 :=
  [0x9C, 0x02, 0xB0, 0x28, 0x01, 0x06, 0x31, 0x27, 0x1A, 0x02, 0x27, 0x0C, 0xF9, 0xD7, 0x6C, 0x6F,
    0xC2, 0x18]
def node : List UInt8 :=
  [0x64, 0xF6, 0x88, 0x2C, 0xC3, 0xE3, 0x43, 0xAB, 0xB4, 0xC2, 0x89, 0x41, 0x0B, 0xE0, 0xF2, 0xB6,
    0x0B, 0x45]
def evenV : List UInt8 :=
  [0x99, 0x07, 0xEF, 0x38, 0xC5, 0xD3, 0xDD, 0xDE, 0x4D, 0xE8, 0x6D, 0x70, 0x03, 0xB4, 0x00, 0x03,
    0x63, 0xA0]

def c1 : Fin 13 → E := messageCells (zeroValues (padded (pre 1 ++ x0))) 0x5a5a
def c2 : Fin 13 → E := messageCells (zeroValues (padded (pre 2 ++ s1))) 0x5a5a
def c3 : Fin 13 → E := messageCells (zeroValues (padded (pre 3 ++ sib ++ s2))) 0x5a5a
def c4 : Fin 13 → E := messageCells (padded evenMsg) 0xdead

/-- The rows' seventeen cells. -/
def r1 : Fin 17 → E := cells17 c1 (slot x0 ++ slot [1])
def r2 : Fin 17 → E := cells17 c2 (slot s1 ++ slot [1])
def r3 : Fin 17 → E := cells17 c3 (slot sib ++ slot s2)
def r4 : Fin 17 → E := cells17 c4

/-- A placed write with or without `val`. -/
def placed (val : Bool) (c : Fin 8) : KeccakFlags :=
  KeccakFlags.mk { val, outTwo := true, place := some c } (by cases val <;> rfl)

-- The test's own checks on its cells: a step holds no value byte and no padding in its message
-- cells, a node's tail cell `4` holds byte `76`'s padding.
#guard (List.finRange 13).all fun c ↦ !(3 ≤ c.val && c.val < 8) || c1 c == 0
#guard (c1 2).limb 1 = 0
#guard c3 4 = w 0 0x100000000

#guard run1 (placed true 0) r1 (slot s1) = some ⟨g, 1⟩
#guard run1 (placed true 0) r2 (slot s2) = some ⟨g, 1⟩
#guard run1 (placed true 2) r3 (placedOut 2 (List.replicate 32 0) node) = some ⟨g, 1⟩
#guard run1 (placed false 5) r4 (placedOut 5 around evenV) = some ⟨g, 1⟩
-- A placed write leaves the cells' other bytes to memory: any fill holds, a wrong value byte not.
#guard run1 (placed true 0) r1 (placedOut 0 fill s1) = some ⟨g, 1⟩
#guard run1 (placed true 0) r1 (placedOut 0 fill (flipByte 0 s1)) = none
#guard run1 (placed true 0) r1 (placedOut 0 fill (flipByte 17 s1)) = none
#guard run1 (placed false 5) r4 (placedOut 5 fill' evenV) = some ⟨g, 1⟩
-- The other slot order: the node's sibling and child swapped is another input.
#guard run1 (placed true 2) (cells17 c3 (slot s2 ++ slot sib)) (placedOut 2 fill node) = none
-- The test's forgeries: a step's message cell `3` with a value byte set, a node's tail cell with
-- lane `9`'s low half set, the first step's slot `x0` with byte `18` or its second cell's high
-- limb set, the even row's zero slot set.
#guard run1 (placed true 0) (upd r1 3 (r1 3 + w 1 0)) (slot s1) = none
#guard run1 (placed true 2) (upd r3 4 (r3 4 + w 0 1)) (placedOut 2 fill node) = none
#guard run1 (placed true 0) (upd r1 14 (r1 14 + w 0x10000 0)) (slot s1) = none
#guard run1 (placed true 0) (upd r1 14 (r1 14 + w 0 1)) (slot s1) = none
#guard run1 (placed false 5) (upd r4 15 (w 1 0)) (placedOut 5 around evenV) = none

/-! ## A placed write at every byte

The even row's value at byte `2c` of two cells, for each `c`, under either fill; at another byte it
fails. A placed write in the odd input layout: the output `kOut` read back as the next block. -/

#guard (List.finRange 8).all fun c ↦
  run1 (placed false c) r4 (placedOut c fill evenV) == some ⟨g, 1⟩ &&
    run1 (placed false c) r4 (placedOut c fill' evenV) == some ⟨g, 1⟩ &&
    run1 (placed false c) r4 (placedOut c fill (flipByte 17 evenV)) == none
#guard (List.finRange 8).all fun c ↦ (List.finRange 8).all fun c' ↦
  c == c' || run1 (placed false c) r4 (placedOut c' fill' evenV) == none

#guard run1 (KeccakFlags.mk { odd := true, outTwo := true, place := some 0 }) (cells17 kOut)
  (placedOut 0 fill (valueOf (keccakF1600 (oddLanes kOut)))) = some ⟨g, 1⟩

end LeanVMTests.Semantics.Keccak
