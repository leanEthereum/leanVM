import Fast.FieldCopy
import LeanVM.Facts.KeccakWords

/-!
# Tests: the `KECCAK` step

`KECCAK` (`Spec/LeanIsa.lean`), evaluated against a model written here on byte strings from the
specification's description (§2): a word is `24` bytes.

* The flag word of every layout and write mode.
* The bytes `[a, b)` that each word holds, the prefix sums of the statement's tables, in closed form
  (`closedRange`, `closedRanges`).
* Every layout: the words that hold a state read back as that state (`keccakInput`), and a byte set where
  the layout holds none, of any word, is refused. Read in another layout they are refused or another
  state.
* Every write mode: the words `keccakWritten` gives.
* The step (`executeWith`), its operands apart: Keccak-256 of the empty message and a permutation, both
  computed outside Lean, in every write mode; a word missing or wrong fails.
-/

namespace LeanVMTests.Semantics.Keccak

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

/-- The eight layouts. -/
def layouts : List KeccakLayout := [.even, .odd, .head] ++ (List.finRange 5).map .packed

/-- The fifteen write modes. -/
def writes : List KeccakWrite :=
  [.state .even, .state .odd, .state .head] ++ (List.finRange 5).map (.state <| .packed ·) ++ [.two, .value] ++
    (List.finRange 5).map .cut

/-! ## The flags -/

-- A layout's bit is its place in the table, a write mode's `8` more.
#guard layouts.length = 8 ∧ writes.length = 15
#guard layouts.zipIdx.all fun (read, i) ↦ writes.zipIdx.all fun (write, j) ↦
  (keccakFlagWord ⟨read, write⟩).lane.toNat == 2 ^ i + 2 ^ (8 + j)

/-! ## The bytes of each word -/

/-- The bytes `[a, b)` of the state that word `c < 13` holds in a layout, in closed form: message word `c`, or, from
`c = 9` on, capacity word `c − 9`. -/
def closedRange (l : KeccakLayout) (c : Nat) : Nat × Nat :=
  if 9 ≤ c then (16 * c - 8, 16 * c + 8) else
  match l with
  | .even => (16 * c, min (16 * c + 16) 136)
  | .odd => (16 * c - 8, 16 * c + 8)
  | .head =>
      if c = 0 then (0, 16) else if c = 1 then (16, 34) else if c = 2 then (34, 42)
      else (min (42 + 20 * (c - 3)) 136, min (62 + 20 * (c - 3)) 136)
  | packed =>
      let s := 2 + 4 * (packed.val - 3)
      if c = 0 then (0, s) else (min (s + 20 * (c - 1)) 136, min (s + 20 * c) 136)

/-- The bytes `[a, b)` of the output state that each word written holds, in closed form. -/
def closedRanges (w : KeccakWrite) : List (Nat × Nat) :=
  let state := fun l ↦ (List.range 13).map (closedRange l)
  match w with
  | 0 => state .even
  | 1 => state .odd
  | 2 => state .head
  | 8 => [(0, 16), (16, 32)]
  | 9 => [(0, 20)]
  | w =>
      if w.val < 8 then state (.packed ⟨(w.val - 3) % 5, Nat.mod_lt _ (by decide)⟩)
      else [(0, 2 + 4 * (w.val - 10)), (2 + 4 * (w.val - 10), 20)]

/-- **The tables' prefix sums are the closed forms**, for the eight layouts and the fifteen write modes. -/
theorem range_eq_closedRange : ∀ l : KeccakLayout, ∀ c < 13, l.range c = closedRange l c := by decide

theorem ranges_eq_closedRanges : ∀ w : KeccakWrite, w.ranges = closedRanges w := by decide

-- A row of the layouts' table has nine words, which hold the rate; a state is read whole.
example : ∀ row ∈ keccakLayouts, row.length = 9 ∧ row.sum = 136 := by decide
example : ∀ l : KeccakLayout, l.sizes.length = 13 ∧ l.sizes.sum = 200 := by decide

/-! ## The model -/

/-- The word of `24` bytes. -/
def wordOf (b : List UInt8) : E :=
  let limb := fun (i : Nat) ↦
    K.ofBits (((b.drop (8 * i)).take 8).foldr (fun x acc ↦ x.toNat + 2 ^ 8 * acc) 0)
  E.ofLimbs (limb 0) (limb 1) (limb 2)

/-- The `24` bytes of the word holding `b`. -/
def pad (b : List UInt8) : List UInt8 := b ++ List.replicate (24 - b.length) 0

/-- `bytes` cut into runs of the lengths `sizes`. -/
def cutInto (bytes : List UInt8) : List Nat → List (List UInt8)
  | [] => []
  | n :: ns => bytes.take n :: cutInto (bytes.drop n) ns

/-- The number of bytes that each of the thirteen words of a state holds. -/
def allSizes (l : KeccakLayout) : List Nat :=
  (List.range 13).map fun c ↦ (closedRange l c).2 - (closedRange l c).1

/-- The thirteen words that hold a state of bytes `s`, `24` bytes each. -/
def model (l : KeccakLayout) (s : List UInt8) : List (List UInt8) := (cutInto s (allSizes l)).map pad

/-- The words a write mode writes of an output of bytes `h`, `24` bytes each. -/
def modelWrites (h : List UInt8) (w : KeccakWrite) : List (List UInt8) :=
  (closedRanges w).map fun (a, b) ↦ pad ((h.take b).drop a)

def bytesOf (s : KeccakState) : List UInt8 :=
  s.toList.flatMap fun x ↦ (List.range 8).map fun i ↦ (x >>> (8 * i).toUInt64).toUInt8

def cells (ws : List E) (c : Fin 13) : E := ws.getD c.val 0

/-- A sample state. -/
def sample : KeccakState := Vector.ofFn fun l ↦ (l.val.toUInt64 + 1) * 0x9e3779b97f4a7c15

/-! ## The layouts -/

#guard layouts.all fun l ↦ keccakInput l (cells ((model l (bytesOf sample)).map wordOf)) == some sample

-- A byte set beyond those a word holds.
#guard layouts.all fun l ↦ (allSizes l).zipIdx.all fun (held, c) ↦ (List.range' held (24 - held)).all fun b ↦
  let ws := (model l (bytesOf sample)).modify c (·.set b 1)
  keccakInput l (cells (ws.map wordOf)) == none

-- Another layout does not read the same state.
#guard layouts.all fun l ↦ layouts.all fun l' ↦
  l == l' || keccakInput l' (cells ((model l (bytesOf sample)).map wordOf)) != some sample

/-! ## The write modes -/

#guard writes.all fun w ↦ keccakWritten w sample == (modelWrites (bytesOf sample) w).map wordOf
#guard writes.map (fun w ↦ (keccakWritten w sample).length) =
  List.replicate 7 13 ++ [2, 1] ++ List.replicate 5 2

/-! ## The step

The message words at `g^5, g^8, …, g^29`, the capacity from `g^40`, the output from `g^50`, read from
the frame `g^3`. A memory is a list of words by index. -/

def memoryOf (words : List (Nat × E)) (a : K) : Option E :=
  (words.find? fun p ↦ addressOfIndex p.1 = a).map (·.2)

/-- The step at the registers `(g, g^3)` on the words read `ins` and written `out`, without those at the
indices `skip`: `some (g^2, g^3)` when it holds. -/
def holds (f : KeccakFlags) (ins out : List E) (skip : List Nat := []) : Bool :=
  let memory := (ins.zipIdx.map fun (x, c) ↦ (if c < 9 then 5 + 3 * c else 31 + c, x)) ++
    out.zipIdx.map fun (x, k) ↦ (50 + k, x)
  let ins := LeanIsaInstruction.keccak (.ofFn fun c ↦ addressOfIndex (2 + 3 * c.val)) (addressOfIndex 37)
    (addressOfIndex 47) f
  match executeWith (memoryOf (memory.filter fun p ↦ p.1 ∉ skip)) ⟨g, addressOfIndex 3⟩ ins with
  | some r => r = ⟨addressOfIndex 2, addressOfIndex 3⟩
  | none => false

/-- A state from its lanes, the ones past the list zero. -/
def stateOf (lanes : List UInt64) : KeccakState := Vector.ofFn fun l ↦ lanes.getD l.val 0

/-- The empty message's block: the padding's first byte, and its last bit in lane `16`. -/
def emptyBlock : KeccakState := (stateOf [1]).set 16 0x8000000000000000

/-- Keccak-256 of the empty message, `c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470`,
its bytes from the first. -/
def emptyDigest : List UInt8 :=
  [0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c, 0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
    0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b, 0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70]

/-- The words written of the empty message's digest: under `two`, `value` or a cut. -/
def digestWords (w : KeccakWrite) : List E := (modelWrites emptyDigest w).map wordOf

-- The digest under every mode that writes it, the block read in every layout.
#guard layouts.all fun l ↦ (writes.drop 7).all fun w ↦
  holds ⟨l, w⟩ ((model l (bytesOf emptyBlock)).map wordOf) (digestWords w)

/-- A permutation's input and output computed outside Lean, by leanVM's verifier: a `64`-byte message's
block, and lanes whose first four are the message's Keccak-256,
`456db617edafbf8d35b9f83bbe63fd305a2a1a857a7d16775e00d9e0374917d9`. -/
def block : KeccakState :=
  (stateOf [0x0123456789abcdef, 0xfedcba9876543210, 0xdeadbeefcafebabe, 0x0badf00d0badf00d,
    0x0123456789abcdef, 0xfedcba9876543210, 0xdeadbeefcafebabe, 0x0badf00d0badf00d, 1]).set 16
    0x8000000000000000

def output : KeccakState :=
  stateOf [0x8dbfafed17b66d45, 0x30fd63be3bf8b935, 0x77167d7a851a2a5a, 0xd9174937e0d9005e,
    0xa6a08643e0752e62, 0x96fa9d5eb49e3867, 0xd3075d1a22781d5, 0x81ae728bf7328686, 0xf51da81b6f1b6499,
    0xdaf2a8af5b43dbf9, 0xdbf85b3cc1312641, 0x993d35c56291827e, 0x47fd59ac60e225e2, 0x36607d1d9e6abed,
    0x6cee5561314ca0f3, 0x3e20ee955c09012e, 0x8a928dc9e22c3dcf, 0x7f24a1dac6837929, 0xd22b33eacce5fcd2,
    0x2b1e71fdcd52b881, 0x427618061608ac91, 0x44c480aa40bfdbf9, 0x7a29ee993739ddb0, 0xf7f9aa87f90247d1,
    0xe5177d767bf6bd92]

/-- The block's thirteen words in a layout, and the output's under a write mode. -/
def blockWords (l : KeccakLayout) : List E := (model l (bytesOf block)).map wordOf
def outWords (w : KeccakWrite) : List E := (modelWrites (bytesOf output) w).map wordOf

#guard layouts.all fun l ↦ writes.all fun w ↦ holds ⟨l, w⟩ (blockWords l) (outWords w)
-- A read word missing, a written word missing, a written word's lowest or highest bit flipped.
#guard layouts.all fun l ↦ (List.range 13).all fun c ↦
  !holds ⟨l, .value⟩ (blockWords l) (outWords .value) [if c < 9 then 5 + 3 * c else 31 + c]
#guard writes.all fun w ↦ (List.range (outWords w).length).all fun k ↦
  !holds ⟨.even, w⟩ (blockWords .even) (outWords w) [50 + k] &&
    [E.ofLimbs 1 0 0, E.ofLimbs 0 0 (K.ofBits (2 ^ 63))].all fun e ↦
      !holds ⟨.even, w⟩ (blockWords .even) ((outWords w).modify k (· + e))
-- A word past those written is not read: the memory holds none there.
#guard holds ⟨.even, .value⟩ (blockWords .even) (outWords .value) [51]

end LeanVMTests.Semantics.Keccak
