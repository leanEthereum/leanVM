import Fast.FieldCopy
import LeanVM.Facts.KeccakWords
import LeanVMTests.Arithmetization.KeccakPermutation

/-!
# Tests: the `KECCAK` step

`KECCAK` (`Spec/LeanIsa.lean`), evaluated against a model written here on byte strings from the
specification's description (§sec:vm): a word is `24` bytes.

* The bytes `[a, b)` that each word holds, the prefix sums of the statement's tables, in closed form
  (`closedRange`, `closedRanges`).
* Every layout: the words that hold a state read back as that state (`keccakInput`), and a byte set where
  the layout holds none, of any word, is refused. Read in another layout they are refused or another
  state.
* Every output layout: the words `keccakWritten` gives.
* The step (`executeWith`), its operands apart: Keccak-256 of the empty message and a permutation, both
  computed outside Lean, in every output layout; a word missing or wrong fails.
-/

namespace LeanVMTests.Semantics.Keccak

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

/-! ## The bytes of each word -/

/-- The bytes `[a, b)` of the state that word `c < 12` holds in an input layout, in closed form. -/
def closedRange (l : KeccakInputLayout) (c : Nat) : Nat × Nat :=
  if 9 ≤ c then (24 * c - 80, min (24 * c - 56) 200) else
  match l with
  | 0 => (16 * c, min (16 * c + 16) 136)
  | 1 => (16 * c - 8, 16 * c + 8)
  | 7 =>
      if c = 0 then (0, 16) else if c = 1 then (16, 34) else if c = 2 then (34, 42)
      else (min (42 + 20 * (c - 3)) 136, min (62 + 20 * (c - 3)) 136)
  | l =>
      let s := 4 * l.val - 6
      if c = 0 then (0, s) else (min (s + 20 * (c - 1)) 136, min (s + 20 * c) 136)

/-- The bytes `[a, b)` of the output state that each word written holds, in closed form. -/
def closedRanges (w : KeccakOutputLayout) : List (Nat × Nat) :=
  let state := fun l ↦ (List.range 12).map (closedRange l)
  if h : w.val < 7 then state ⟨w.val, by omega⟩
  else if w = 7 then [(0, 16), (16, 32)]
  else if w = 8 then [(0, 20)]
  else [(0, 4 * w.val - 34), (4 * w.val - 34, 20)]

/-- **The tables' prefix sums are the closed forms**, for the input layouts and the output layouts. -/
theorem range_eq_closedRange : ∀ l : KeccakInputLayout, ∀ c < 12, l.range c = closedRange l c := by decide

theorem ranges_eq_closedRanges : ∀ w : KeccakOutputLayout, w.ranges = closedRanges w := by decide

-- An input layout has twelve words, which hold the whole state, the first nine its first 136 bytes.
example : ∀ row ∈ keccakInputLayouts, (row.take 9).sum = 136 := by decide
example : ∀ l : KeccakInputLayout, l.sizes.length = 12 ∧ l.sizes.sum = 200 := by decide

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

/-- The number of bytes that each of the twelve words of a state holds. -/
def allSizes (l : KeccakInputLayout) : List Nat :=
  (List.range 12).map fun c ↦ (closedRange l c).2 - (closedRange l c).1

/-- The twelve words that hold a state of bytes `s`, `24` bytes each. -/
def model (l : KeccakInputLayout) (s : List UInt8) : List (List UInt8) := (cutInto s (allSizes l)).map pad

/-- The words an output layout writes of an output of bytes `h`, `24` bytes each. -/
def modelWrites (h : List UInt8) (w : KeccakOutputLayout) : List (List UInt8) :=
  (closedRanges w).map fun (a, b) ↦ pad ((h.take b).drop a)

def bytesOf (s : KeccakState) : List UInt8 :=
  s.toList.flatMap fun x ↦ (List.range 8).map fun i ↦ (x >>> (8 * i).toUInt64).toUInt8

def cells (ws : List E) (c : Fin 12) : E := ws.getD c.val 0

/-- A sample state. -/
def sample : KeccakState := Vector.ofFn fun l ↦ (l.val.toUInt64 + 1) * 0x9e3779b97f4a7c15

/-! ## The layouts -/

#guard KeccakInputLayout.all.all fun l ↦ keccakInput l (cells ((model l (bytesOf sample)).map wordOf)) == some sample

-- A byte set beyond those a word holds.
#guard KeccakInputLayout.all.all fun l ↦ (allSizes l).zipIdx.all fun (held, c) ↦
  (List.range' held (24 - held)).all fun b ↦
  let ws := (model l (bytesOf sample)).modify c (·.set b 1)
  keccakInput l (cells (ws.map wordOf)) == none

-- Another layout does not read the same state.
#guard KeccakInputLayout.all.all fun l ↦ KeccakInputLayout.all.all fun l' ↦
  l == l' || keccakInput l' (cells ((model l (bytesOf sample)).map wordOf)) != some sample

/-! ## The output layouts -/

#guard KeccakOutputLayout.all.all fun w ↦ keccakWritten w sample == (modelWrites (bytesOf sample) w).map wordOf
#guard KeccakOutputLayout.all.map (fun w ↦ (keccakWritten w sample).length) =
  List.replicate 7 12 ++ [2, 1] ++ List.replicate 5 2

/-! ## The step

Words `0` to `8` at `g^5, g^8, …, g^29`, words `9` to `11` from `g^40`, the output from `g^50`, read from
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

/-- The words written of the empty message's digest, in output layouts `7` to `13`. -/
def digestWords (w : KeccakOutputLayout) : List E := (modelWrites emptyDigest w).map wordOf

-- The digest in every output layout that writes it, the block read in every layout.
#guard KeccakInputLayout.all.all fun l ↦ (KeccakOutputLayout.all.drop 7).all fun w ↦
  holds ⟨l, w⟩ ((model l (bytesOf emptyBlock)).map wordOf) (digestWords w)

/-- A permutation's input and output, computed outside Lean. -/
def block : KeccakState := .ofFn fun l ↦ Arithmetization.kLin[l].lane
def output : KeccakState := .ofFn fun l ↦ Arithmetization.kOut[l.val].lane

/-- The block's twelve words in a layout, and the output's in an output layout. -/
def blockWords (l : KeccakInputLayout) : List E := (model l (bytesOf block)).map wordOf
def outWords (w : KeccakOutputLayout) : List E := (modelWrites (bytesOf output) w).map wordOf

#guard KeccakInputLayout.all.all fun l ↦ KeccakOutputLayout.all.all fun w ↦
  holds ⟨l, w⟩ (blockWords l) (outWords w)
-- A read word missing, a written word missing, a written word's lowest or highest bit flipped.
#guard KeccakInputLayout.all.all fun l ↦ (List.range 12).all fun c ↦
  !holds ⟨l, 8⟩ (blockWords l) (outWords 8) [if c < 9 then 5 + 3 * c else 31 + c]
#guard KeccakOutputLayout.all.all fun w ↦ (List.range (outWords w).length).all fun k ↦
  !holds ⟨0, w⟩ (blockWords 0) (outWords w) [50 + k] &&
    [E.ofLimbs 1 0 0, E.ofLimbs 0 0 (K.ofBits (2 ^ 63))].all fun e ↦
      !holds ⟨0, w⟩ (blockWords 0) ((outWords w).modify k (· + e))
-- A word past those written is not read: the memory holds none there.
#guard holds ⟨0, 8⟩ (blockWords 0) (outWords 8) [51]

end LeanVMTests.Semantics.Keccak
