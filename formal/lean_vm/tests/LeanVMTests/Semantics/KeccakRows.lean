import Statement.LeanIsa
import Statement.Fast.Keccak

/-!
# Tests: the `KECCAK` flags and rows

Witnesses for `KeccakFlagBits.valid` and `keccakRow?` (`Statement/LeanIsa.lean`):

* every flag combination of the guest's bytecode (`Statement/Data/Bytecode*.lean`) is valid, and
  `valid` rejects the combinations the instruction set excludes, which `KeccakFlags.ofBits` turns
  into none set;
* one row per kind of step holds (`keccakRow? … ≠ none`): `start`, `chain`, `nodeL`, `nodeR`,
  `dig`, `enc`, stream writes after a chain and a node, a sponge block, each with the guest's other
  flags (`kp`, `shift`, `more`, `trunc`), on sample cells whose output cells are the permutation's,
  which the kernel computes;
* a `start` row and the `chain` row that continues it through its token hold as a table
  (`KeccakRowsHold`);
* a row with the wrong token, a hinted lane's bits not zero, or a stream write's guard cell not zero
  fails.

A plain file, as `Semantics/Execution.lean`: the kernel evaluates the rows. A fetch is
`fetch_at`, the program's only address of its index; nothing evaluates `addressIndex?`.
-/

namespace LeanVMTests.Semantics.KeccakRows

open LeanVM.Parameters LeanVM.Semantics

/-! ## The flags -/

/-- The guest's flag combinations, a node's or a `start`'s shift `s` and a stream write's byte `c`
any (`Statement/Data/Bytecode*.lean`'s `KeccakFlags.ofBits`). -/
def guestFlags (s c : Fin 8) : List KeccakFlagBits :=
  [{ odd := true, more := true, kp := true, start := true },
    { odd := true, more := true, kp := true, start := true, shift := some s },
    { odd := true, more := true, kp := true, chain := true },
    { odd := true, more := true, kp := true },
    { odd := true, w0 := true, w1 := true, kp := true, chain := true, sw := some c },
    { odd := true, w0 := true, w1 := true, kp := true, start := true, sw := some c },
    { odd := true, w0 := true, w1 := true, trunc := true, kp := true, chain := true, enc := true },
    { odd := true, more := true, kp := true, nodeL := true, shift := some s },
    { odd := true, more := true, kp := true, nodeR := true, shift := some s },
    { odd := true, more := true, nodeL := true, shift := some s },
    { odd := true, more := true, nodeR := true, shift := some s },
    { odd := true, w0 := true, w1 := true, kp := true, nodeL := true, shift := some 0,
      sw := some c },
    { odd := true, w0 := true, w1 := true, kp := true, nodeR := true, shift := some 0,
      sw := some c },
    { odd := true, w0 := true, w1 := true, nodeL := true, shift := some 0, sw := some c },
    { odd := true, w0 := true, w1 := true, nodeR := true, shift := some 0, sw := some c },
    { odd := true, more := true, cont := true },
    { odd := true, w0 := true, w1 := true, cont := true },
    { w0 := true, w1 := true, more := true, cont := true },
    { w0 := true, w1 := true, cont := true },
    { w0 := true, w1 := true, trunc := true, cont := true },
    { more := true, cont := true },
    { w0 := true, w1 := true },
    { w0 := true },
    { more := true },
    { more := true, dig := true }]

/-- Guards `KeccakFlagBits.valid`: it accepts every combination the guest uses. -/
theorem guestFlags_valid : ∀ s c : Fin 8, (guestFlags s c).all (·.valid) := by decide +kernel

/-- Combinations the instruction set excludes: two links (`cont` with a value source), two value
sources, a source in the even layout, the key pair word or a shift on a sponge block, a shift
without a node or a `start`, a stream write with a token or a truncated cell or without both cells,
a counter without a chain, the digest in the odd layout, a truncated cell not written. -/
def rejectedFlags : List KeccakFlagBits :=
  [{ odd := true, cont := true, chain := true },
    { odd := true, nodeL := true, nodeR := true },
    { odd := true, start := true, chain := true },
    { w0 := true, w1 := true, chain := true },
    { odd := true, more := true, kp := true, cont := true },
    { odd := true, more := true, cont := true, shift := some 0 },
    { odd := true, more := true, kp := true, chain := true, shift := some 1 },
    { odd := true, w0 := true, w1 := true, more := true, chain := true, sw := some 0 },
    { odd := true, w0 := true, w1 := true, trunc := true, chain := true, sw := some 0 },
    { odd := true, w0 := true, chain := true, sw := some 0 },
    { odd := true, w0 := true, w1 := true, kp := true, start := true, enc := true },
    { odd := true, more := true, dig := true },
    { w0 := true, trunc := true }]

/-- Guards `KeccakFlagBits.valid`: it rejects each, and `KeccakFlags.ofBits` sets no flag. -/
theorem rejectedFlags_invalid :
    rejectedFlags.all fun f ↦
      !f.valid && (KeccakFlags.ofBits f).toKeccakFlagBits == ({} : KeccakFlagBits) := by
  decide +kernel

/-! ## Sample rows

A row's program holds its `KECCAK` alone, at `g^0`, its offsets from a base `b`: the message
cells at `g^b, …, g^(b + 8)`, the output at `g^(b + 10)`; the frame is `g^7`. Its memory is a list
of words by index. -/

/-- The address `g^k = x^k`, for `k < 64` the word `2^k`: the kernel reads it without a product. -/
def addr (k : Nat) : K := K.ofBits (2 ^ k)

/-- A `KECCAK` with the offsets from `b`, its token's at `g^tok`. -/
def keccakAt (b tok : Nat) (imm : K) (f : KeccakFlags) : LeanIsaInstruction :=
  .keccak (Vector.ofFn fun i ↦ addr (b + i.val)) (addr (b + 6)) (addr (b + 8)) (addr tok)
    (addr (b + 10)) imm f

/-- The program of one instruction. -/
def single (i : LeanIsaInstruction) : LeanIsaProgram := ⟨0, by decide, fun _ ↦ i⟩

/-- A fetch at `g^i` when no other index has the address. -/
theorem fetch_at (prog : LeanIsaProgram) (i : Nat) (hi : i < 2 ^ prog.logSize)
    (huniq : ∀ j : Fin (2 ^ prog.logSize), addressOfIndex i = addressOfIndex j → j.val = i) :
    prog.fetch (addressOfIndex i) = some (prog.instructions ⟨i, hi⟩) := by
  unfold LeanIsaProgram.fetch addressIndex?
  split
  · next h =>
    exact congrArg (fun j ↦ some (prog.instructions j))
      (Fin.ext (huniq _ (Classical.choose_spec h)))
  · next h => exact absurd ⟨⟨i, hi⟩, rfl⟩ h

theorem fetch_single (i : LeanIsaInstruction) : (single i).fetch (addressOfIndex 0) = some i :=
  fetch_at (single i) 0 Nat.one_pos fun j _ ↦ Nat.lt_one_iff.mp j.isLt

/-- The memory of the words `words`, by index below `64`. -/
def memoryOf (words : List (Nat × E)) (a : K) : Option E :=
  (words.find? fun w ↦ decide (addr w.1 = a)).map (·.2)

/-- A pseudo-random lane. -/
def rnd (i : Nat) : UInt64 :=
  (i.toUInt64 + 1) * (0x9E3779B97F4A7C15 : UInt64) ^^^ (i.toUInt64 * 7) <<< (29 : UInt64)

/-- Sample message cells: pseudo-random, but zero at the bits a flag carries or hints: cell `0`'s
low limb (a stream write's guard), cell `1`'s low `16` bits (lane `2` under `dig`), cell `4`'s low
`48` (lane `7` under `start`, `nodeR` and `enc`), cell `5`'s low `32` (lane `9` under `nodeL`). -/
def sampleCell (seed : Nat) (c : Fin 9) : E :=
  let lo := rnd (seed + 2 * c.val)
  let lo := match c.val with
    | 0 => 0
    | 1 => lo &&& ~~~0xFFFF
    | 4 => lo &&& ~~~0xFFFFFFFFFFFF
    | 5 => lo &&& ~~~0xFFFFFFFF
    | _ => lo
  E.ofLimbs (K.ofLane lo) (K.ofLane (rnd (seed + 2 * c.val + 1)))

/-- The words of `cells` from index `base`. -/
def cellWords (base : Nat) (cells : Fin 9 → E) : List (Nat × E) :=
  (List.finRange 9).map fun c ↦ (base + c.val, cells c)

/-- A sample row's memory: its message cells from the frame `g^7`, then the words `rest`. -/
def rowMemory (seed : Nat) (rest : List (Nat × E)) : K → Option E :=
  memoryOf (cellWords 7 (sampleCell seed) ++ rest)

def sampleValue (seed : Nat) : Vector UInt8 18 :=
  Vector.ofFn fun i ↦ (17 * i.val + 3 + 31 * seed).toUInt8

def samplePrev : KeccakState := Vector.ofFn fun l ↦ rnd (500 + l.val)

/-- The token of position `p`. -/
def token (p : Nat) : E := ofK (addressOfIndex p)

/-- A word from its limbs' lanes. -/
def w (c0 c1 : UInt64) : E := E.ofLimbs (K.ofLane c0) (K.ofLane c1)

/-- The row of the instruction `keccakAt 0 9 imm f` at position `3`, after `samplePrev`, at
`(g^0, g^7)`: its token at `g^16`, its output cells at `g^17` and `g^18`, the next token at
`g^19`. -/
noncomputable abbrev sampleRow (f : KeccakFlags) (imm : K) (seed : Nat) (rest : List (Nat × E)) :
    Option KeccakState :=
  keccakRow? (single (keccakAt 0 9 imm f)) (rowMemory seed rest) 3 samplePrev (sampleValue seed)
    ⟨addressOfIndex 0, addr 7⟩

/-- A sample row by evaluation: the fetch rewritten, the permutation as `keccakFScalar`. -/
macro "sample_row" : tactic =>
  `(tactic| (
    try unfold sampleRow
    rw [keccakRow?, fetch_single, LeanVM.Fast.Keccak.keccakF_eq_keccakFScalar]
    decide +kernel))

/-- Guards `keccakRow?` under `start` with a node shift and `kp`, the next token written. -/
theorem start_row :
    sampleRow { odd := true, more := true, kp := true, start := true, shift := some 5 }
      (K.ofBits 0x77) 0 [(19, token 4)] ≠ none := by sample_row

/-- Guards `keccakRow?` under `chain`, linked by its token. -/
theorem chain_row :
    sampleRow { odd := true, more := true, kp := true, chain := true } 0 1
      [(16, token 3), (19, token 4)] ≠ none := by sample_row

/-- Guards `keccakRow?` under `nodeL` with a shift. -/
theorem nodeL_row :
    sampleRow { odd := true, more := true, kp := true, nodeL := true, shift := some 1 } 0 2
      [(16, token 3), (19, token 4)] ≠ none := by sample_row

/-- Guards `keccakRow?` under `nodeR` with a shift and an immediate. -/
theorem nodeR_row :
    sampleRow { odd := true, more := true, kp := true, nodeR := true, shift := some 3 }
      (K.ofBits 0x2233) 3 [(16, token 3), (19, token 4)] ≠ none := by sample_row

/-- Guards `keccakRow?` under `dig`, in the even layout. -/
theorem dig_row : sampleRow { more := true, dig := true } 0 4 [(19, token 4)] ≠ none := by
  sample_row

/-- Guards `keccakRow?` under `enc`, its second output cell truncated. -/
theorem enc_row :
    sampleRow
        { odd := true, w0 := true, w1 := true, trunc := true, kp := true, chain := true,
          enc := true } 0 5
      [(16, token 3), (17, w 0xb23b1f36ce7d1f00 0x343d3b065cba23a1), (18, w 0x5e52 0)] ≠
        none := by
  sample_row

/-- Guards `keccakRow?` under a stream write at byte `14` after a chain. -/
theorem sw_chain_row :
    sampleRow { odd := true, w0 := true, w1 := true, kp := true, chain := true, sw := some 7 } 0 6
      [(16, token 3), (17, w 0xb3380107d4bf9101 0x33397ad9b40a0d16),
        (18, w 0xd91288fb086390c4 0x6a4982aefb6b3c3d)] ≠ none := by
  sample_row

/-- Guards `keccakRow?` under a stream write at byte `4` after a node. -/
theorem sw_node_row :
    sampleRow
        { odd := true, w0 := true, w1 := true, kp := true, nodeL := true, shift := some 0,
          sw := some 2 } (K.ofBits 0x2233) 7
      [(16, token 3), (17, w 0x99653728b40a0d16 0xef73faf18a78c055),
        (18, w 0x8dde98892769394d 0x2c15e82151e98155)] ≠ none := by
  sample_row

/-- Guards `keccakRow?` under `cont`, a sponge block in the even layout. -/
theorem cont_row :
    sampleRow { w0 := true, w1 := true, more := true, cont := true } 0 8
      [(16, token 3), (17, w 0xbfd992a568af7046 0x8c4072034f52d414),
        (18, w 0xb021712f76ca9255 0x83556b6b2cb4f204), (19, token 4)] ≠ none := by
  sample_row

/-! ## Rejected rows -/

/-- `keccakRow?` rejects a linked row whose token is another position's. -/
theorem chain_row_wrong_token :
    sampleRow { odd := true, more := true, kp := true, chain := true } 0 1
      [(16, token 2), (19, token 4)] = none := by sample_row

/-- `keccakRow?` rejects a `start` whose lane `7` has a low bit set. -/
theorem start_row_lane_set :
    keccakRow? (single (keccakAt 0 9 0 { odd := true, more := true, kp := true, start := true }))
      (memoryOf ((11, w 1 0) :: cellWords 7 (sampleCell 0) ++ [(19, token 4)])) 3 samplePrev
      (sampleValue 0) ⟨addressOfIndex 0, addr 7⟩ = none := by sample_row

/-- `keccakRow?` rejects a stream write whose cell `0` has a low limb. -/
theorem sw_row_guard_set :
    keccakRow? (single (keccakAt 0 9 0
        { odd := true, w0 := true, w1 := true, kp := true, chain := true, sw := some 7 }))
      (memoryOf ((7, w 1 0) :: cellWords 7 (sampleCell 6) ++
        [(16, token 3), (17, w 0xb3380107d4bf9101 0x33397ad9b40a0d16),
          (18, w 0xd91288fb086390c4 0x6a4982aefb6b3c3d)])) 3 samplePrev (sampleValue 6)
      ⟨addressOfIndex 0, addr 7⟩ = none := by sample_row

/-! ## A table of two rows -/

/-- A `start` at `g^0` writing the token `g^1` at `g^19`, then a `chain` at `g^1`, its offsets from
`g^20`, that reads it. -/
def pair : LeanIsaProgram :=
  ⟨1, by decide, fun i ↦ if i.val = 0 then
    keccakAt 0 9 (K.ofBits 0x77)
      { odd := true, more := true, kp := true, start := true, shift := some 5 }
    else keccakAt 20 12 0 { odd := true, more := true, kp := true, chain := true }⟩

def pairMemory : K → Option E :=
  memoryOf (cellWords 7 (sampleCell 0) ++ [(19, token 1)] ++ cellWords 27 (sampleCell 1) ++
    [(39, token 2)])

/-- The `start` row's input. -/
def pairInput : KeccakState :=
  (keccakInput { odd := true, more := true, kp := true, start := true, shift := some 5 }
    (fun c ↦ if c.val = 3 then 0 else sampleCell 0 c) (K.ofBits 0x77) zeroState
    (sampleValue 0).toList).getD zeroState

theorem pair_fetch (i : Nat) (hi : i < 2) :
    pair.fetch (addressOfIndex i) = some (pair.instructions ⟨i, hi⟩) :=
  fetch_at pair i hi (by revert i; decide +kernel)

/-- Guards `KeccakRowsHold`: the two rows, linked by the token, hold as a table. -/
theorem pair_holds :
    KeccakRowsHold pair pairMemory 0 zeroState
      [(⟨addressOfIndex 0, addr 7⟩, sampleValue 0),
        (⟨addressOfIndex 1, addr 7⟩, sampleValue 1)] := by
  have h0 : keccakRow? pair pairMemory 0 zeroState (sampleValue 0)
      ⟨addressOfIndex 0, addr 7⟩ = some (keccakF1600 pairInput) := by
    rw [keccakRow?, pair_fetch 0 (by decide), LeanVM.Fast.Keccak.keccakF_eq_keccakFScalar]
    decide +kernel
  have h1 : keccakRow? pair pairMemory 1 (keccakF1600 pairInput) (sampleValue 1)
      ⟨addressOfIndex 1, addr 7⟩ ≠ none := by
    rw [keccakRow?, pair_fetch 1 (by decide), LeanVM.Fast.Keccak.keccakF_eq_keccakFScalar]
    decide +kernel
  obtain ⟨o1, h1⟩ := Option.ne_none_iff_exists'.mp h1
  simp only [KeccakRowsHold, h0, h1]

end LeanVMTests.Semantics.KeccakRows
