import Statement.LeanIsa

/-!
# Tests: the `KECCAK` step

`executeWith` on a `KECCAK` (`Statement/LeanIsa.lean`), evaluated: the reader is a list of words by
index, the hinted value a constant, so every check is a compiled `#guard`.

* The flags: every combination the guest's and the compiler's `KECCAK`s write is valid
  (`KeccakFlagBits.valid`), and the combinations the instruction set excludes are not.
* Two vectors computed outside Lean: Keccak-256 of the empty message, its digest written in the
  even layout (`w0`, `w1`, `trunc`), and the first permutation of the executor test
  `keccak_permutes_in_both_layouts` (leanVM `990b9352`), its state written whole in either layout
  (`st`, `outOdd`).
* One step per kind of value a flag hints or moves (`start`, `chain`, `nodeL`, `nodeR`, `dig`,
  `enc`, a stream write after a node and after a chain): the input `keccakInput` forms from the
  cells, the immediate and the hinted value, against the state written by hand from the flags'
  meaning; the step on a memory holding the permutation's output; and its failures, a bit set
  where the input requires zero and a wrong output cell.
-/

namespace LeanVMTests.Semantics.Keccak

open LeanVM.Parameters LeanVM.Semantics

/-! ## The flags -/

/-- The guest's and the compiler's flag combinations, a node's or a `start`'s shift `s` and a stream
write's byte `c` any: the signature rows (`keccak_row`), the sponge's blocks (`keccak`,
`keccak_cells`) and the duplex (`keccak` with `state=`). -/
def guestFlags (s c : Fin 8) : List KeccakFlagBits :=
  [{ odd := true, w0 := true, w1 := true, kp := true, start := true, sw := some c },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, start := true },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, start := true,
      shift := some s },
    { odd := true, w0 := true, w1 := true, kp := true, chain := true, sw := some c },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, chain := true },
    { odd := true, w0 := true, w1 := true, nodeL := true, shift := some s, sw := some c },
    { odd := true, w0 := true, w1 := true, nodeR := true, shift := some s, sw := some c },
    { odd := true, w0 := true, w1 := true, trunc := true, nodeL := true, shift := some s },
    { odd := true, w0 := true, w1 := true, trunc := true, nodeR := true, shift := some s },
    { odd := true, w0 := true, w1 := true, kp := true, nodeL := true, shift := some s,
      sw := some c },
    { odd := true, w0 := true, w1 := true, kp := true, nodeR := true, shift := some s,
      sw := some c },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, nodeL := true,
      shift := some s },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, nodeR := true,
      shift := some s },
    { w0 := true, w1 := true, trunc := true, dig := true },
    { w0 := true, w1 := true, dig := true },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, enc := true },
    { odd := true, kp := true, st := true },
    { st := true },
    { st := true, outOdd := true },
    { odd := true, st := true },
    { w0 := true },
    { w0 := true, w1 := true },
    { w0 := true, w1 := true, trunc := true },
    { odd := true, w0 := true },
    { odd := true, w0 := true, w1 := true },
    { odd := true, w0 := true, w1 := true, trunc := true }]

#guard (List.finRange 8).all fun s ↦ (List.finRange 8).all fun c ↦ (guestFlags s c).all (·.valid)

/-- Combinations the instruction set excludes: two value sources, a source in the even layout, a
shift without a node or a `start`, a stream write with a truncated cell, without both cells or in
the even layout, the key pair word in the even layout, the digest in the odd layout or with a
source, a truncated cell not written, the state written with a digest cell, the odd output layout
without the state. -/
def rejectedFlags : List KeccakFlagBits :=
  [{ odd := true, nodeL := true, nodeR := true },
    { odd := true, start := true, chain := true },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, start := true, enc := true },
    { w0 := true, w1 := true, chain := true },
    { odd := true, w0 := true, w1 := true, chain := true, shift := some 1 },
    { odd := true, w0 := true, w1 := true, trunc := true, chain := true, sw := some 0 },
    { odd := true, w0 := true, chain := true, sw := some 0 },
    { w0 := true, w1 := true, sw := some 0 },
    { w0 := true, kp := true },
    { odd := true, w0 := true, w1 := true, dig := true },
    { odd := true, w0 := true, w1 := true, start := true, dig := true },
    { w0 := true, trunc := true },
    { w0 := true, st := true },
    { w0 := true, outOdd := true }]

#guard rejectedFlags.all fun f ↦
  !f.valid && (KeccakFlags.ofBits f).toKeccakFlagBits == ({} : KeccakFlagBits)

/-! ## The step on a memory

The `KECCAK` under test reads its thirteen cells at `g^2, …, g^14` (cell `c` at `g^(2 + c)`) and
writes its output from `g^16`; the frame is `1`. A memory is a list of words by index. -/

/-- A word from its limbs' lanes. -/
def w (lo hi : UInt64) : E := E.ofLimbs (K.ofLane lo) (K.ofLane hi)

/-- The memory of the words `words`, word `(i, x)` at `g^i`. -/
def memoryOf (words : List (Nat × E)) (a : K) : Option E :=
  (words.find? fun p ↦ addressOfIndex p.1 = a).map (·.2)

/-- The `KECCAK` with the immediate `imm` and the flags `f`. -/
def ins (imm : K) (f : KeccakFlags) : LeanIsaInstruction :=
  .keccak (Vector.ofFn fun i ↦ addressOfIndex (2 + i.val)) (addressOfIndex 8) (addressOfIndex 10)
    (addressOfIndex 11) (addressOfIndex 16) imm f

/-- The memory of the cells `cells`, but the cells `skip` names, and the output cells `out`. -/
def memory (cells : Fin 13 → E) (out : List E) (skip : List Nat) : K → Option E :=
  memoryOf ((((List.finRange 13).filter fun c ↦ c.val ∉ skip).map fun c ↦ (2 + c.val, cells c)) ++
    ((List.range out.length).zip out).map fun (i, x) ↦ (16 + i, x))

/-- The step at the registers `(1, 1)` with the hinted value `v`: `some (g, 1)` when it holds. -/
def run1 (f : KeccakFlags) (imm : K) (v : Vector UInt8 18) (cells : Fin 13 → E) (out : List E)
    (skip : List Nat := []) : Option (Registers K) :=
  executeWith (memory cells out skip) (fun _ ↦ v) ⟨1, 1⟩ (ins imm f)

/-! ### The layouts and the outputs, by hand -/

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

/-- The digest cells: lanes `0` and `1`, then `2` and `3`. -/
def digestOut (s : KeccakState) : List E := [w s[0] s[1], w s[2] s[3]]

/-- The digest cells, the second truncated to lane `2`'s low `16` bits. -/
def truncOut (s : KeccakState) : List E := [w s[0] s[1], w (s[2] &&& 0xFFFF) 0]

/-- The eight little-endian bytes of a lane. -/
def bytes (x : UInt64) : List UInt8 := (List.range 8).map fun i ↦ (x >>> (8 * i).toUInt64).toUInt8

/-- The lane of eight little-endian bytes. -/
def wordOf (bs : List UInt8) : UInt64 := bs.foldr (fun b acc ↦ acc <<< 8 ||| b.toUInt64) 0

/-- An output's value: lanes `0`, `1`, then lane `2`'s low two bytes. -/
def valueOf (s : KeccakState) : List UInt8 := bytes s[0] ++ bytes s[1] ++ (bytes s[2]).take 2

/-- A stream write's two cells: the value at byte `2c` of their `32` bytes, the others `fill`'s. -/
def streamOut (c : Nat) (fill value : List UInt8) : List E :=
  let bs := fill.take (2 * c) ++ value ++ fill.drop (2 * c + 18)
  [w (wordOf (bs.take 8)) (wordOf ((bs.drop 8).take 8)),
    w (wordOf ((bs.drop 16).take 8)) (wordOf ((bs.drop 24).take 8))]

/-- Two fills of a stream write's other bytes. -/
def fill : List UInt8 := (List.range 32).map fun i ↦ (0x40 + i).toUInt8
def fill' : List UInt8 := List.replicate 32 0xEE

/-- The output cells with the first cell's lowest bit flipped. -/
def flip (out : List E) : List E := out.modifyHead (· + w 1 0)

/-! ### The samples -/

/-- A sample lane. -/
def P (n : Nat) : UInt64 := (n.toUInt64 + 1) * 0x0101010101010101

/-- Sample cells, every limb nonzero. -/
def base : Fin 13 → E := fun c ↦ w (P (2 * c.val)) (P (2 * c.val + 1))

/-- The cells of a list, zero past its end. -/
def cellsOf (l : List E) (c : Fin 13) : E := l.getD c.val 0

/-- The cells `cells` with cell `c` set to `x`. -/
def upd (cells : Fin 13 → E) (c : Nat) (x : E) : Fin 13 → E := fun c' ↦
  if c'.val = c then x else cells c'

/-- The hinted value: bytes `0xA0` to `0xB1`. Its windows: `W_0 = 0xA7A6A5A4A3A2A1A0`,
`W_8 = 0xAFAEADACABAAA9A8`, `W_16 = 0xB1B0`, `W_{−2} = 0xA5A4A3A2A1A00000`,
`W_6 = 0xADACABAAA9A8A7A6`, `W_14 = 0xB1B0AFAE`; its first four bytes `0xA3A2A1A0`. -/
def hv : Vector UInt8 18 := Vector.ofFn fun i ↦ (0xA0 + i.val).toUInt8

/-- Another hinted value. -/
def hv' : Vector UInt8 18 := Vector.replicate 18 7

/-! ## Keccak-256 of the empty message

The block in the even layout: the padding byte `0x01` at byte `0`, its last bit in cell `8`. The
digest `c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`, little endian by lane. -/

def emptyCells : Fin 13 → E := fun c ↦
  if c.val = 0 then w 1 0 else if c.val = 8 then w 0x8000000000000000 0 else 0

def emptyDigest : List E := [w 0x3c23f7860146d2c5 0xc003c7dcb27d7e92,
  w 0x3b2782ca53b600e5 0x70a4855d04d8fa7b]

#guard evenLanes emptyCells = Vector.ofFn fun l ↦ if l.val = 0 then 1 else
  if l.val = 16 then 0x8000000000000000 else 0
#guard keccakInput {} emptyCells 0 hv.toList = some (evenLanes emptyCells)
#guard digestOut (keccakF1600 (evenLanes emptyCells)) = emptyDigest

-- Both digest cells.
#guard run1 { w0 := true, w1 := true } 0 hv emptyCells emptyDigest = some ⟨g, 1⟩
-- Cell `8`'s high limb holds no lane in the even layout: it is ignored.
#guard run1 { w0 := true, w1 := true } 0 hv (upd emptyCells 8 (w 0x8000000000000000 0x5555))
  emptyDigest = some ⟨g, 1⟩
-- The hinted value enters no step without a hinting flag.
#guard run1 { w0 := true, w1 := true } 0 hv' emptyCells emptyDigest = some ⟨g, 1⟩
-- A wrong digest cell, a message cell missing, the second cell missing.
#guard run1 { w0 := true, w1 := true } 0 hv emptyCells (flip emptyDigest) = none
#guard run1 { w0 := true, w1 := true } 0 hv emptyCells emptyDigest [5] = none
#guard run1 { w0 := true, w1 := true } 0 hv emptyCells (emptyDigest.take 1) = none
-- The first cell alone: the second is not read.
#guard run1 { w0 := true } 0 hv emptyCells (emptyDigest.take 1) = some ⟨g, 1⟩
-- The second cell truncated: lane `2`'s low `16` bits, then zero.
#guard run1 { w0 := true, w1 := true, trunc := true } 0 hv emptyCells
  [w 0x3c23f7860146d2c5 0xc003c7dcb27d7e92, w 0x00e5 0] = some ⟨g, 1⟩
#guard run1 { w0 := true, w1 := true, trunc := true } 0 hv emptyCells emptyDigest = none

/-! ## The state written whole (`keccak_permutes_in_both_layouts`)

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

#guard keccakF1600 (evenLanes kIn) = oddLanes kOut

-- The output in the odd layout, then in the even layout.
#guard run1 { st := true, outOdd := true } 0 hv kIn (List.ofFn kOut) = some ⟨g, 1⟩
#guard run1 { st := true } 0 hv kIn ((List.finRange 13).map (evenCells (oddLanes kOut))) =
  some ⟨g, 1⟩
-- Output cell `0`'s low limb holds no lane in the odd layout: it is written zero.
#guard run1 { st := true, outOdd := true } 0 hv kIn (List.ofFn kOut |>.modifyHead (· + w 1 0)) =
  none
-- The state in the other layout, a capacity cell wrong, the last cell missing.
#guard run1 { st := true } 0 hv kIn (List.ofFn kOut) = none
#guard run1 { st := true, outOdd := true } 0 hv kIn ((List.ofFn kOut).set 11 0) = none
#guard run1 { st := true, outOdd := true } 0 hv kIn ((List.ofFn kOut).take 12) = none

/-! ## `start`

A `start` with the key pair word and a node shift `5`: cell `3` unread, lanes `5`, `6` and lane
`7`'s low `16` bits the hinted value; lane `3` cell `2`'s low limb read big endian; lane `4` the word
`0x1234` read big endian from cell `2`'s high limb `imm + x^3 · 0x1234`. -/

def fStart : KeccakFlags :=
  { odd := true, w0 := true, w1 := true, trunc := true, kp := true, start := true, shift := some 5 }

def iStart : K := K.ofLane 0x77

def cStart : Fin 13 → E :=
  upd (upd base 2 (w 0x0102030405060708 (0x91A0 ^^^ 0x77))) 4 (w 0x1122334455660000 (P 9))

def xStart : KeccakState :=
  (oddLanes cStart).set 3 0x0807060504030201 |>.set 4 0x3412000000000000
    |>.set 5 0xA7A6A5A4A3A2A1A0 |>.set 6 0xAFAEADACABAAA9A8 |>.set 7 0x112233445566B1B0

#guard keccakInput fStart (upd cStart 3 0) iStart hv.toList = some xStart

-- Cell `3` is not read: absent or present, the step holds.
#guard run1 fStart iStart hv cStart (truncOut (keccakF1600 xStart)) [3] = some ⟨g, 1⟩
#guard run1 fStart iStart hv cStart (truncOut (keccakF1600 xStart)) = some ⟨g, 1⟩
-- Another hinted value, a wrong output cell.
#guard run1 fStart iStart hv' cStart (truncOut (keccakF1600 xStart)) = none
#guard run1 fStart iStart hv cStart (flip (truncOut (keccakF1600 xStart))) = none
-- Lane `7`'s low `16` bits are the hinted value's: a bit set there fails.
#guard keccakInput fStart (upd (upd cStart 3 0) 4 (w 0x1122334455660001 (P 9))) iStart hv.toList =
  none

/-! ## `chain`

The previous output's two cells in cells `3` and `4`, the padding byte at lane `7`'s bit `16`; the
immediate added to cell `2`'s high limb, lane `4`. -/

def fChain : KeccakFlags :=
  { odd := true, w0 := true, w1 := true, trunc := true, kp := true, chain := true }

def iChain : K := K.ofLane 0x0100000003000000

def cChain : Fin 13 → E :=
  upd (upd (upd base 2 (w 0x0102030405060708 (P 5))) 3 (w 0x1111222233334444 0x5555666677778888))
    4 (w 0x5E52 0)

def xChain : KeccakState :=
  (oddLanes cChain).set 3 0x0807060504030201 |>.set 4 (P 5 ^^^ 0x0100000003000000)
    |>.set 7 0x15E52

#guard keccakInput fChain cChain iChain hv.toList = some xChain

#guard run1 fChain iChain hv cChain (truncOut (keccakF1600 xChain)) = some ⟨g, 1⟩
-- No hinted value: another changes nothing.
#guard run1 fChain iChain hv' cChain (truncOut (keccakF1600 xChain)) = some ⟨g, 1⟩
-- Cell `0`'s low limb holds no lane in the odd layout: it is ignored.
#guard run1 fChain iChain hv (upd cChain 0 (w 0 (P 1))) (truncOut (keccakF1600 xChain)) =
  some ⟨g, 1⟩
-- A wrong output cell, another immediate, a message cell missing.
#guard run1 fChain iChain hv cChain (flip (truncOut (keccakF1600 xChain))) = none
#guard run1 fChain 0 hv cChain (truncOut (keccakF1600 xChain)) = none
#guard run1 fChain iChain hv cChain (truncOut (keccakF1600 xChain)) [5] = none

/-! ## A stream write after a chain

The chain's input, its value written at byte `14` of the two output cells, the cells' other bytes
any; cell `0`'s low limb, which holds no lane, zero. -/

def fSwChain : KeccakFlags :=
  { odd := true, w0 := true, w1 := true, kp := true, chain := true, sw := some 7 }

def cSwChain : Fin 13 → E := upd cChain 0 (w 0 (P 1))

#guard keccakInput fSwChain cSwChain iChain hv.toList = some xChain

#guard run1 fSwChain iChain hv cSwChain (streamOut 7 fill (valueOf (keccakF1600 xChain))) =
  some ⟨g, 1⟩
#guard run1 fSwChain iChain hv cSwChain (streamOut 7 fill' (valueOf (keccakF1600 xChain))) =
  some ⟨g, 1⟩
-- A value byte wrong; cell `0`'s low limb not zero.
#guard run1 fSwChain iChain hv cSwChain
  (streamOut 7 fill ((valueOf (keccakF1600 xChain)).modifyHead (· ^^^ 1))) = none
#guard run1 fSwChain iChain hv cChain (streamOut 7 fill (valueOf (keccakF1600 xChain))) = none

/-! ## `nodeL`

A left child with the key pair word and a node shift `3`: the current child, a truncated output,
in cells `3` and `4` (lane `8` zero), the padding constant in cell `5`'s low limb leaving lane `9`'s
low `32` bits zero; the sibling, the hinted value, at byte `58`: `W_{−2}` into lane `7`, `W_6` lane
`8`, `W_14` into lane `9`; lane `4` the word `0xABCD` from `imm + x^5 · 0xABCD`. -/

def fNodeL : KeccakFlags :=
  { odd := true, w0 := true, w1 := true, trunc := true, kp := true, nodeL := true,
    shift := some 3 }

def iNodeL : K := K.ofLane 0x55

def cNodeL : Fin 13 → E :=
  upd (upd (upd (upd base 2 (w 0x0102030405060708 (0x1579A0 ^^^ 0x55))) 3
    (w 0x1111222233334444 0x5555666677778888)) 4 (w 0x9999 0)) 5 (w 0x0000000100000000 (P 11))

def xNodeL : KeccakState :=
  (oddLanes cNodeL).set 3 0x0807060504030201 |>.set 4 0xCDAB000000000000
    |>.set 7 0xA5A4A3A2A1A09999 |>.set 8 0xADACABAAA9A8A7A6 |>.set 9 0x00000001B1B0AFAE

#guard keccakInput fNodeL cNodeL iNodeL hv.toList = some xNodeL

#guard run1 fNodeL iNodeL hv cNodeL (truncOut (keccakF1600 xNodeL)) = some ⟨g, 1⟩
#guard run1 fNodeL iNodeL hv' cNodeL (truncOut (keccakF1600 xNodeL)) = none
#guard run1 fNodeL iNodeL hv cNodeL (flip (truncOut (keccakF1600 xNodeL))) = none
-- Lane `8` not zero, lane `9`'s low bits not zero, the child past its `18` bytes.
#guard keccakInput fNodeL (upd cNodeL 4 (w 0x9999 1)) iNodeL hv.toList = none
#guard keccakInput fNodeL (upd cNodeL 5 (w 0x0000000100000001 (P 11))) iNodeL hv.toList = none
#guard keccakInput fNodeL (upd cNodeL 4 (w 0x19999 0)) iNodeL hv.toList = none

/-! ## `nodeR` with a stream write

A right child with the node shift `0` and no key pair word, its value written at byte `4`: the
sibling, the hinted value, at byte `40`; the current child `(r0, r1)`, `(r2, 0)` from cells `3` and
`4` moved to byte `58`: lane `7` `r0 << 16` and `W_16`, lane `8` `r0 >> 48 | r1 << 16`, lane `9`'s
low bits `r1 >> 48 | r2 << 16`; lane `4` the word `0x0102` from `imm + x^8 · 0x0102`. -/

def fNodeR : KeccakFlags :=
  { odd := true, w0 := true, w1 := true, nodeR := true, shift := some 0, sw := some 2 }

def iNodeR : K := K.ofLane 0x3

def cNodeR : Fin 13 → E :=
  upd (upd (upd (upd (upd base 0 (w 0 (P 1))) 2 (w 0x0102030405060708 (0x10200 ^^^ 0x3))) 3
    (w 0x1111222233334444 0x5555666677778888)) 4 (w 0x9999 0)) 5 (w 0x0000000100000000 (P 11))

def xNodeR : KeccakState :=
  (oddLanes cNodeR).set 4 0x0201000000000000 |>.set 5 0xA7A6A5A4A3A2A1A0
    |>.set 6 0xAFAEADACABAAA9A8 |>.set 7 0x222233334444B1B0 |>.set 8 0x6666777788881111
    |>.set 9 0x0000000199995555

#guard keccakInput fNodeR cNodeR iNodeR hv.toList = some xNodeR

#guard run1 fNodeR iNodeR hv cNodeR (streamOut 2 fill (valueOf (keccakF1600 xNodeR))) =
  some ⟨g, 1⟩
#guard run1 fNodeR iNodeR hv cNodeR (streamOut 2 fill' (valueOf (keccakF1600 xNodeR))) =
  some ⟨g, 1⟩
#guard run1 fNodeR iNodeR hv' cNodeR (streamOut 2 fill (valueOf (keccakF1600 xNodeR))) = none
#guard run1 fNodeR iNodeR hv cNodeR
  (streamOut 2 fill ((valueOf (keccakF1600 xNodeR)).modifyHead (· ^^^ 1))) = none
-- Cell `0`'s low limb not zero; the child past its `18` bytes.
#guard keccakInput fNodeR (upd cNodeR 0 (w 1 (P 1))) iNodeR hv.toList = none
#guard keccakInput fNodeR (upd cNodeR 4 (w 0x19999 0)) iNodeR hv.toList = none

/-! ## `dig`

A digest block in the even layout: cell `0` unread, lanes `0`, `1` and lane `2`'s low `16` bits the
hinted value. -/

def fDig : KeccakFlags := { w0 := true, w1 := true, trunc := true, dig := true }

def cDig : Fin 13 → E := upd base 1 (w 0x1122334455660000 (P 3))

def xDig : KeccakState :=
  (evenLanes cDig).set 0 0xA7A6A5A4A3A2A1A0 |>.set 1 0xAFAEADACABAAA9A8 |>.set 2 0x112233445566B1B0

#guard keccakInput fDig (upd cDig 0 0) 0 hv.toList = some xDig

#guard run1 fDig 0 hv cDig (truncOut (keccakF1600 xDig)) [0] = some ⟨g, 1⟩
#guard run1 fDig 0 hv' cDig (truncOut (keccakF1600 xDig)) [0] = none
#guard run1 fDig 0 hv cDig (flip (truncOut (keccakF1600 xDig))) [0] = none
-- Lane `2`'s low `16` bits are the hinted value's.
#guard run1 fDig 0 hv (upd cDig 1 (w 0x1122334455660001 (P 3))) (truncOut (keccakF1600 xDig)) [0] =
  none

/-! ## `enc`

An encoding block: the previous output's two cells in cells `3` and `4`, the padding byte at lane
`7`'s bit `48`, the counter, the hinted value's first four bytes, at lane `7`'s bits `16` to
`47`. -/

def fEnc : KeccakFlags :=
  { odd := true, w0 := true, w1 := true, trunc := true, kp := true, enc := true }

def cEnc : Fin 13 → E := upd (upd base 2 (w 0x0102030405060708 (P 5))) 4 (w 0x5E52 0)

def xEnc : KeccakState :=
  (oddLanes cEnc).set 3 0x0807060504030201 |>.set 7 0x0001A3A2A1A05E52

#guard keccakInput fEnc cEnc 0 hv.toList = some xEnc

#guard run1 fEnc 0 hv cEnc (truncOut (keccakF1600 xEnc)) = some ⟨g, 1⟩
#guard run1 fEnc 0 hv' cEnc (truncOut (keccakF1600 xEnc)) = none
#guard run1 fEnc 0 hv cEnc (flip (truncOut (keccakF1600 xEnc))) = none
-- The counter's bits are the hinted value's: a bit set there fails.
#guard keccakInput fEnc (upd cEnc 4 (w 0x10005E52 0)) 0 hv.toList = none

end LeanVMTests.Semantics.Keccak
