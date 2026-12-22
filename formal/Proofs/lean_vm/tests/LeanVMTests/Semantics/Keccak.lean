import LeanVM.Prover.Fast.Prover
import Spec.LeanIsa

/-!
# Tests: the `KECCAK` step

`executeWith` on a `KECCAK` (`Spec/LeanIsa.lean`), evaluated: the reader is a list of words by
index, so every check is a compiled `#guard`.

* The flags: every combination the guest's and the compiler's `KECCAK`s write is valid
  (`KeccakFlagBits.valid`), and the combinations the instruction set excludes are not; the flag
  word and the cells a step writes.
* Two permutations computed outside Lean: Keccak-256 of the empty message, its digest written as
  two cells, and a permutation written as thirteen cells in either layout (its state read in
  either layout).
* The value slots: the input `keccakInput` forms under `val`, against the state written by hand
  from bytes, and its failures, a message cell holding a value bit or a slot holding a byte from
  `20` on; without `val`, a nonzero slot.
* The rows of the executor test `value_and_placed_rows_prove`, their Keccak-256 values computed
  outside Lean, and the test's forgeries; a placed write at every byte.
-/

namespace LeanVMTests.Semantics.Keccak

open LeanVM.Parameters LeanVM.Semantics

/-! ## The flags -/

/-- The guest's and the compiler's flag combinations, a placed write's byte `2c` any: the sponge's
blocks and the duplex, writing the state in either layout or two cells, and the rows that write a
value (`place`), with the value slots or in the odd layout. -/
def guestFlags (c : Fin 8) : List KeccakFlagBits :=
  [{ state := true }, { odd := true, state := true }, { state := true, outOdd := true },
    { odd := true, state := true, outOdd := true }, { two := true }, { odd := true, two := true },
    { place := some c }, { odd := true, place := some c }, { val := true, place := some c }]

#guard (List.finRange 8).all fun c ↦ (guestFlags c).all (·.valid)

/-- Combinations the instruction set excludes: no write mode, two write modes, the odd output
layout without the whole state, the value slots in the odd layout. -/
def rejectedFlags : List KeccakFlagBits :=
  [{}, { odd := true }, { val := true }, { state := true, two := true },
    { state := true, place := some 3 }, { two := true, place := some 0 },
    { two := true, outOdd := true }, { outOdd := true, place := some 7 },
    { odd := true, val := true, state := true }, { odd := true, val := true, place := some 0 }]

#guard rejectedFlags.all fun f ↦ !f.valid

-- The cells a step writes: thirteen, two, a placed write's two, or three at byte `14`.
#guard [({ state := true } : KeccakFlagBits).written, ({ two := true } : KeccakFlagBits).written] =
  [13, 2]
#guard (List.finRange 8).map (fun c ↦ ({ place := some c } : KeccakFlagBits).written) =
  [2, 2, 2, 2, 2, 2, 2, 3]

-- The flag word: bit `0` `odd`, `1` `outOdd`, `2` `val`, `3` `state`, `4` `two`, `5 + c` a placed
-- write at byte `2c`.
#guard ([{ state := true }, { odd := true, state := true, outOdd := true }, { two := true },
    { place := some 0 }, { val := true, place := some 7 }] : List KeccakFlags).map
    (fun f ↦ (LeanVM.Arithmetization.keccakFlagWord f).lane) = [8, 11, 16, 32, 4 + 4096]

/-! ## The step on a memory

The `KECCAK` under test reads its seventeen cells at `g^2, …, g^18` (cell `c` at `g^(2 + c)`: the
four `o_m`, the tail from `g^6`, `o_b8 = g^10`, the capacity from `g^11`, the two-cell slots at
`g^15` and `g^17`) and writes its output from `g^20`; the frame is `1`. A memory is a list of words by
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

/-- A value slot holding `v`: its two cells, its bytes from `0`, zero to byte `32`. -/
def slot (v : List UInt8) : List E := cellsOfBytes (v ++ List.replicate (32 - v.length) 0)

/-- An output's value: lanes `0`, `1`, then lane `2`'s low four bytes. -/
def valueOf (s : KeccakState) : List UInt8 := bytes s[0] ++ bytes s[1] ++ (bytes s[2]).take 4

/-- A placed write at byte `2c`: its cells, the value at byte `2c` of their bytes, the others
`fill`'s (`48` bytes, the most three cells hold). -/
def placedOut (c : Fin 8) (fill value : List UInt8) : List E :=
  cellsOfBytes ((fill.take (2 * c) ++ value ++ fill.drop (2 * c + 20)).take (16 * placedCells c))

/-- Two fills of a placed write's other bytes. -/
def fill : List UInt8 := (List.range 48).map fun i ↦ (0x40 + i).toUInt8
def fill' : List UInt8 := List.replicate 48 0xEE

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
#guard keccakInput { state := true } (cells17 emptyCells) = some (evenLanes emptyCells)

-- Both digest cells.
#guard run1 { two := true } (cells17 emptyCells) emptyDigest = some ⟨g, 1⟩
-- Cell `8`'s high limb holds no lane in the even layout: it is ignored.
#guard run1 { two := true } (cells17 (upd emptyCells 8 (w 0x8000000000000000 0x5555)))
  emptyDigest = some ⟨g, 1⟩
-- A wrong digest cell, a message cell missing, a slot cell missing, the second cell missing.
#guard run1 { two := true } (cells17 emptyCells) (flip emptyDigest) = none
#guard run1 { two := true } (cells17 emptyCells) emptyDigest [5] = none
#guard run1 { two := true } (cells17 emptyCells) emptyDigest [16] = none
#guard run1 { two := true } (cells17 emptyCells) (emptyDigest.take 1) = none
-- Without `val`, every slot cell must be zero.
#guard (List.range 4).all fun k ↦
  run1 { two := true } (cells17 emptyCells ((List.replicate 4 0).set k (w 0 1))) emptyDigest ==
    none

/-! ## Thirteen cells in either layout, or two

The cells: the words `a, b` twice, the padding's first byte in cell `4`, its last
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
#guard run1 { state := true, outOdd := true } (cells17 kIn) (List.ofFn kOut) = some ⟨g, 1⟩
#guard run1 { state := true } (cells17 kIn) kOutEven = some ⟨g, 1⟩
-- Output cell `0`'s low limb holds no lane in the odd layout: it is written zero.
#guard run1 { state := true, outOdd := true } (cells17 kIn) (flip (List.ofFn kOut)) = none
-- The state in the other layout, a capacity cell wrong, the last cell missing.
#guard run1 { state := true } (cells17 kIn) (List.ofFn kOut) = none
#guard run1 { state := true, outOdd := true } (cells17 kIn) ((List.ofFn kOut).set 11 0) = none
#guard run1 { state := true, outOdd := true } (cells17 kIn) ((List.ofFn kOut).take 12) = none
-- Two cells, in the even layout, the cells past them not read.
#guard run1 { two := true } (cells17 kIn) (kOutEven.take 2) = some ⟨g, 1⟩
#guard run1 { two := true } (cells17 kIn) ((List.ofFn kOut).take 2) = none

-- The output read back as the next block's input in the odd layout: cell `0`'s low limb, which
-- holds no lane, is ignored.
#guard keccakInput { odd := true, state := true } (cells17 kOut) = some (oddLanes kOut)
#guard keccakInput { odd := true, state := true } (cells17 (upd kOut 0 (w 7 (kOut 0 |>.limb 1).lane))) =
  some (oddLanes kOut)

/-! ## The value slots

Cells in the even layout, every limb nonzero but the value bytes `42` to `81`: lane `5`'s bytes `2`
to `7`, lanes `6` to `9` and lane `10`'s bytes `0` and `1`, in cells `2` to `5`. Under `val` the
input is the cells' state with bytes `42` to `61` the first slot's value and bytes `62` to `81` the
second's. -/

/-- A sample lane. -/
def P (n : Nat) : UInt64 := (n.toUInt64 + 1) * 0x0101010101010101

/-- Lane `5` and lane `10` as the cells hold them, their value bytes zero. -/
def lane5 : UInt64 := P 5 &&& 0xFFFF
def lane10 : UInt64 := P 10 &&& 0xFFFFFFFFFFFF0000

def cVal : Fin 13 → E := fun c ↦
  if c.val = 2 then w (P 4) lane5 else if c.val = 3 ∨ c.val = 4 then 0
  else if c.val = 5 then w lane10 (P 11)
  else w (P (2 * c.val)) (P (2 * c.val + 1))

/-- Two values. -/
def v0 : List UInt8 := (List.range 20).map fun i ↦ (0xA0 + i).toUInt8
def v1 : List UInt8 := (List.range 20).map fun i ↦ (0xC0 + i).toUInt8

/-- The state `s` with its bytes `42` to `81` the values `a` and `b`. -/
def withValues (s : KeccakState) (a b : List UInt8) : KeccakState :=
  stateOf ((bytesOf s).take 42 ++ a ++ b ++ (bytesOf s).drop 82)

#guard keccakInput { val := true, state := true } (cells17 cVal (slot v0 ++ slot v1)) =
  some (withValues (evenLanes cVal) v0 v1)
#guard run1 { val := true, two := true } (cells17 cVal (slot v0 ++ slot v1))
  ((List.finRange 13).map (evenCells (keccakF1600 (withValues (evenLanes cVal) v0 v1))) |>.take 2) =
  some ⟨g, 1⟩
-- Without `val` the slots are not read as values: nonzero, they fail.
#guard keccakInput { state := true } (cells17 cVal (slot v0 ++ slot v1)) = none
-- A value bit in a message cell: lane `5`'s bits `16` and `63`, lanes `6` to `9`'s bit `0`, lane
-- `10`'s bits `0` and `15`. The bits around them, set in `cVal`, are free.
#guard [upd cVal 2 (w (P 4) (lane5 ||| 0x10000)), upd cVal 2 (w (P 4) (lane5 ||| (1 : UInt64) <<< 63)),
    upd cVal 3 (w 1 0), upd cVal 3 (w 0 1), upd cVal 4 (w 1 0), upd cVal 4 (w 0 1),
    upd cVal 5 (w (lane10 ||| 1) (P 11)), upd cVal 5 (w (lane10 ||| 0x8000) (P 11))].all fun c ↦
  keccakInput { val := true, state := true } (cells17 c (slot v0 ++ slot v1)) == none
-- A slot holding a byte from `20` on: byte `20` and byte `24` of either slot.
#guard [(slot v0).set 1 (w 0x100000000 0) ++ slot v1, (slot v0).set 1 (w 0 1) ++ slot v1,
    slot v0 ++ (slot v1).set 1 (w 0x100000000 0), slot v0 ++ (slot v1).set 1 (w 0 1)].all fun s ↦
  keccakInput { val := true, state := true } (cells17 cVal s) == none

/-! ## `value_and_placed_rows_prove`

The executor test's four rows: two chain steps, each over `P` (`41` bytes and a tag) and a value,
the first's from a slot, the second's the first's output, byte `62`'s padding `0x01` in their second
slot; a node over a sibling and the second step's output; an even row without values. Each writes
its value, the first `20` bytes of its Keccak-256, computed outside Lean, at byte `0`, `0`, `6` and
`14` of two or three cells. -/

/-- The test's bytes: `n` of them, byte `i` the low byte of `i · seed + 5`. -/
def seq (n seed : Nat) : List UInt8 := (List.range n).map fun i ↦ (i * seed + 5).toUInt8

/-- `P` and the tag. -/
def pre (tag : UInt8) : List UInt8 := seq 41 13 ++ [tag]

/-- The message in one block of `144` bytes, padded. -/
def padded (msg : List UInt8) : List UInt8 :=
  (msg ++ List.replicate (144 - msg.length) 0).mapIdx fun i b ↦
    if i = msg.length then b ^^^ 0x01 else if i = 135 then b ^^^ 0x80 else b

/-- The block with its bytes `42` to `81`, the values', zero. -/
def zeroValues (block : List UInt8) : List UInt8 :=
  block.mapIdx fun i b ↦ if 42 ≤ i ∧ i < 82 then 0 else b

/-- The message cells of a block in the even layout, cell `8`'s high limb `fill`, a zero
capacity. -/
def messageCells (block : List UInt8) (fill : UInt64) : Fin 13 → E := fun c ↦
  if c.val < 8 then (cellsOfBytes block).getD c.val 0
  else if c.val = 8 then w (wordOf ((block.drop 128).take 8)) fill else 0

def x0 : List UInt8 := seq 20 29
def sib : List UInt8 := seq 20 31
def around : List UInt8 := seq 48 37
def evenMsg : List UInt8 := seq 120 41

/-- The four values: `th(P₁ ‖ x0)`, `th(P₂ ‖ s1)`, `th(P₃ ‖ sib ‖ s2)`, `th(evenMsg)`. -/
def s1 : List UInt8 :=
  [0x5A, 0x00, 0x05, 0xA4, 0xF3, 0xDF, 0xF3, 0xCE, 0x06, 0x12, 0xFB, 0x33, 0x87, 0xFC, 0xF3, 0x89,
    0xDE, 0xD5, 0xF2, 0xF1]
def s2 : List UInt8 :=
  [0xD9, 0xA8, 0x0D, 0xC8, 0xDF, 0xE8, 0x37, 0x99, 0x89, 0xBE, 0x44, 0xFC, 0x23, 0xBB, 0xBC, 0x39,
    0xA6, 0x5D, 0xB3, 0xA6]
def node : List UInt8 :=
  [0xD0, 0x03, 0x72, 0x03, 0x62, 0xA0, 0xA0, 0x02, 0x1A, 0xB6, 0x4E, 0x8E, 0x5A, 0x3B, 0x8A, 0xFD,
    0xD7, 0x8A, 0x69, 0xC6]
def evenV : List UInt8 :=
  [0x99, 0x07, 0xEF, 0x38, 0xC5, 0xD3, 0xDD, 0xDE, 0x4D, 0xE8, 0x6D, 0x70, 0x03, 0xB4, 0x00, 0x03,
    0x63, 0xA0, 0xFF, 0x65]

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
  KeccakFlags.mk { val, place := some c } (by cases val <;> rfl)

-- The test's own checks on its cells: a step holds no value byte and no padding in its message
-- cells, a node's cell `5` holds byte `82`'s padding.
#guard (List.finRange 13).all fun c ↦ !(3 ≤ c.val && c.val < 8) || c1 c == 0
#guard (c1 2).limb 1 = K.ofLane (wordOf ((pre 1).drop 40))
#guard c3 5 = w 0x10000 0

#guard run1 (placed true 0) r1 (slot s1) = some ⟨g, 1⟩
#guard run1 (placed true 0) r2 (slot s2) = some ⟨g, 1⟩
#guard run1 (placed true 3) r3 (placedOut 3 (List.replicate 48 0) node) = some ⟨g, 1⟩
#guard run1 (placed false 7) r4 (placedOut 7 around evenV) = some ⟨g, 1⟩
-- A placed write leaves the cells' other bytes to memory: any fill holds, a wrong value byte not.
#guard run1 (placed true 0) r1 (placedOut 0 fill s1) = some ⟨g, 1⟩
#guard run1 (placed true 0) r1 (placedOut 0 fill (flipByte 0 s1)) = none
#guard run1 (placed true 0) r1 (placedOut 0 fill (flipByte 19 s1)) = none
#guard run1 (placed false 7) r4 (placedOut 7 fill' evenV) = some ⟨g, 1⟩
-- The other slot order: the node's sibling and child swapped is another input.
#guard run1 (placed true 3) (cells17 c3 (slot s2 ++ slot sib)) (placedOut 3 fill node) = none
-- The test's forgeries: a step's message cell `3` with a value byte set, a node's cell `4` with
-- lane `9`'s low bit set, the first step's slot `x0` with byte `20` or its second cell's high
-- limb set, the even row's zero slot set.
#guard run1 (placed true 0) (upd r1 3 (r1 3 + w 1 0)) (slot s1) = none
#guard run1 (placed true 3) (upd r3 4 (r3 4 + w 0 1)) (placedOut 3 fill node) = none
#guard run1 (placed true 0) (upd r1 14 (r1 14 + w 0x100000000 0)) (slot s1) = none
#guard run1 (placed true 0) (upd r1 14 (r1 14 + w 0 1)) (slot s1) = none
#guard run1 (placed false 7) (upd r4 15 (w 1 0)) (placedOut 7 around evenV) = none

/-! ## A placed write at every byte

The even row's value at byte `2c` of its cells, for each `c`, under either fill; at another byte it
fails. A placed write in the odd input layout: the output `kOut` read back as the next block. -/

#guard (List.finRange 8).all fun c ↦
  run1 (placed false c) r4 (placedOut c fill evenV) == some ⟨g, 1⟩ &&
    run1 (placed false c) r4 (placedOut c fill' evenV) == some ⟨g, 1⟩ &&
    run1 (placed false c) r4 (placedOut c fill (flipByte 19 evenV)) == none
#guard (List.finRange 8).all fun c ↦ (List.finRange 8).all fun c' ↦
  c == c' || run1 (placed false c) r4 (placedOut c' fill' evenV) == none

#guard run1 (KeccakFlags.mk { odd := true, place := some 0 } (by native_decide)) (cells17 kOut)
  (placedOut 0 fill (valueOf (keccakF1600 (oddLanes kOut)))) = some ⟨g, 1⟩

end LeanVMTests.Semantics.Keccak
