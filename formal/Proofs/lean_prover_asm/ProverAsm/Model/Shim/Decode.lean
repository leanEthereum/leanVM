module

public import ProverAsm.Model.Execute.Plan

/-!
# A model of the pinned shim's decoder

The model of `decode` and `Program::new`'s checks in the pinned shim
(`formal/Bridge/rustc_prover/shim/src/lib.rs`, `crates/isa/src/program.rs`,
`crates/verifier/src/bytecode.rs`), which turn the flat input's words into the values the prover
takes: the program's instructions (`Op`), its hints by `pc` (`RHint`), `main`'s frame, the
witness streams and the public input.

The model reads the input's 24 words (`Header`) and the contents of its eight areas (`Contents`),
the slices `area` makes of them; the memory those slices are read from is the machine proof's.
It follows the Rust check by check, in order:

* `area`: a count below `2^32`, and for a nonzero count a nonzero pointer aligned to the element;
* the names: each byte count's split of the bytes, each valid UTF-8, the bytes used up;
* the instructions, record by record (`decodeOp`): the tag, each offset below `2^32`, a `DEREF`'s
  mode, a `KECCAK`'s flag word (`decodeFlags`: its bits, its placed write's one bit, and
  `KeccakFlags::word` giving it back), the words after the operands zero;
* the hints: their `pc`s below the program's length and ascending, then each `pc`'s run of records
  as one list (`decodeHint`: the kind, the fields, the shapes the executor would panic on, a name's
  index, `AllocArm`'s sizes from `arm_sizes`, the words after the fields zero), the sizes used up;
* the streams: each its name, its entries' value counts and their values, all used up;
* `main`'s frame below `2^32`, then the public input;
* `Program::new`: each instruction's bytecode tuple (`encode`), stacked as the Rust does
  (`stackBytecode`: word `i` of instruction `pc` at `(3 + i) · n + pc` of `n << 4` words), the
  stacked words checked as the verifier's `Bytecode::new` does, on a program a power of two long,
  at most `2^30`.

Allocations (`vec_with`, `string_of`, `HashMap::try_reserve`) may fail, with `ALLOC_FAILED`: an
oracle (`List Bool`, a failure where it holds `false`) answers each in turn. The hint map
(`HashMap<u32, Vec<RHint>>`) is a list of its entries in insertion order; its iteration order is a
permutation of it, which `Compiled.hints` takes.

Departure, not observable: `trailing_zeros` of a placed write's bit
(`p < 256`, a power of two) is the `t < 8` with `p = 2^t`. Where the Rust builds `KeccakFlags`
and checks `word`, the model also needs the statement's validity of the bits to build its flags:
a branch the Rust's check makes dead (`ProverAsm.Model.Shim.Correct`).
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Model.Execute

@[expose] public section

/-! ## Statuses and the decoder's monad -/

/-- `status::BAD_INPUT`. -/
def badInput : Nat := 1
/-- `status::BAD_PROGRAM`. -/
def badProgram : Nat := 2
/-- `status::ALLOC_FAILED`. -/
def allocFailed : Nat := 4

/-- The decoder's computations: a status on failure; the allocator's answers as an oracle. -/
abbrev Dec := StateT (List Bool) (Except Nat)

/-- A failure with status `s`. -/
def fail {α : Type} (s : Nat) : Dec α := throw s

/-- An allocation (`vec_with`, `string_of`, `try_reserve`): `ALLOC_FAILED` where the oracle says
no. -/
def reserve : Dec Unit := fun o ↦
  match o with
  | false :: _ => .error allocFailed
  | _ :: o => .ok ((), o)
  | [] => .ok ((), [])

/-- `u32_of`: a word below `2^32`. -/
def u32Of {m : Type → Type} [Monad m] [MonadExcept Nat m] (w : Nat) : m Nat :=
  if w < 2 ^ 32 then pure w else throw badInput

/-- `area`'s checks for `count` elements at `ptr`, aligned to `align` bytes. -/
def area (ptr count align : Nat) : Dec Unit :=
  if 2 ^ 32 ≤ count then fail badInput
  else if count = 0 then pure ()
  else if ptr = 0 ∨ ptr % align ≠ 0 then fail badInput
  else pure ()

/-- `unused`: the words of `rec` from `first` on are zero. -/
def unused (rec : List Nat) (first : Nat) : Dec Unit :=
  if (rec.drop first).all (· == 0) then pure () else fail badInput

/-! ## The input -/

/-- The input struct's words (`struct leanvm_prover_input`). -/
structure Header where
  instructions : Nat
  instructionCount : Nat
  hints : Nat
  hintCount : Nat
  armSizes : Nat
  armSizeCount : Nat
  nameBytes : Nat
  nameByteCount : Nat
  nameLengths : Nat
  nameCount : Nat
  streams : Nat
  streamCount : Nat
  entries : Nat
  entryCount : Nat
  values : Nat
  valueCount : Nat
  mainFrame : Nat
  publicInput : List Nat
  logInvRate : Nat

/-- What the areas hold, as the slices `area` makes: records of `12` and `11` words, the sizes,
the names' bytes and byte counts, the stream records, the entries' value counts, the values' three
words. -/
structure Contents where
  instructions : List (List Nat)
  hints : List (List Nat)
  armSizes : List Nat
  nameBytes : List UInt8
  nameLengths : List Nat
  streams : List (Nat × Nat)
  entries : List Nat
  values : List (List Nat)

/-- A `K` word from its 64 bits. -/
def kOf (w : Nat) : K := K.ofLane (UInt64.ofNat w)

/-- `F192::from_limbs`, `F192::new`: a word from its limbs' words. -/
def eOf (w : List Nat) : E := E.ofLimbs (kOf (w.getD 0 0)) (kOf (w.getD 1 0)) (kOf (w.getD 2 0))

/-! ## `KECCAK`'s flags -/

/-- `isa::KeccakFlags`: the bits, a placed write's byte offset. -/
structure RustFlags where
  inOdd : Bool
  outOdd : Bool
  val : Bool
  state : Bool
  two : Bool
  place : Option Nat

/-- `u64::count_ones`. -/
def countOnes (w : Nat) : Nat := (List.range 64).countP w.testBit

/-- `verifier::keccak_flags_are_valid`: no bit from `13` on, one write mode, the odd output only
with the state, the values only on an even read. -/
def keccakFlagsAreValid (w : Nat) : Bool :=
  let flag := fun k ↦ w.testBit k
  let modes := countOnes (w >>> 5) + (flag 3).toNat + (flag 4).toNat
  w >>> 13 == 0 && modes == 1 && !(flag 1 && !flag 3) && !(flag 2 && flag 0)

/-- `KeccakFlags::word`: the bytecode word, if the place names a bit and the flags combine as a
word may. -/
def RustFlags.word (f : RustFlags) : Option Nat := do
  let place ← match f.place with
    | none => some 0
    | some o => if o % 2 = 0 ∧ o < 16 then some (2 ^ (5 + o / 2)) else none
  let w := place ||| f.inOdd.toNat ||| f.outOdd.toNat <<< 1 ||| f.val.toNat <<< 2 |||
    f.state.toNat <<< 3 ||| f.two.toNat <<< 4
  if keccakFlagsAreValid w then some w else none

/-- The `t < 8` with `p = 2^t`, for a power of two `p` below `256`: its `trailing_zeros`. -/
def bitIndex (p : Nat) : Option Nat := (List.range 8).find? fun t ↦ 2 ^ t == p

/-- The statement's flag bits from the Rust's: the placed write at byte `o` is at `o / 2`. -/
def RustFlags.bits (f : RustFlags) : KeccakFlagBits :=
  { odd := f.inOdd, outOdd := f.outOdd, val := f.val, state := f.state, two := f.two,
    place := f.place.bind fun o ↦ if h : o / 2 < 8 then some ⟨o / 2, h⟩ else none }

/-- A `KECCAK` record's flag word (`decode_op`): its bits; the placed write's byte (`0` none, a
power of two its bit's index, twice); `KeccakFlags::word` must give the word back. -/
def decodeFlags (w : Nat) : Except Nat KeccakFlags := do
  let flag := fun k ↦ w.testBit k
  let p := w >>> 5 &&& 0xff
  let place ← if p = 0 then pure none else
    match bitIndex p with
    | some t => pure (some (2 * t))
    | none => throw badInput
  let f : RustFlags := ⟨flag 0, flag 1, flag 2, flag 3, flag 4, place⟩
  if f.word ≠ some w then throw badInput
  if h : f.bits.valid = true then pure ⟨f.bits, h⟩ else throw badInput

/-! ## Instructions -/

/-- `DerefMode` from its word. -/
def derefModeOf : Nat → Option DerefMode
  | 0 => some .cell
  | 1 => some .pc
  | 2 => some .fp
  | _ => none

/-- `decode_op`: an instruction record, its tag then its operands, offsets below `2^32`, the words
after them zero. It allocates nothing. -/
def decodeOp (rec : List Nat) : Except Nat Op := do
  let o := fun i ↦ (u32Of (rec.getD i 0) : Except Nat Nat)
  let (op, used) ← match rec.getD 0 0 with
    | 0 => do pure (Op.xor (← o 1) (← o 2) (← o 3), 4)
    | 1 => do pure (Op.mul (← o 1) (← o 2) (← o 3), 4)
    | 4 => do pure (Op.jump (← o 1) (← o 2) (← o 3), 4)
    | 2 => do
      let k := eOf [rec.getD 2 0, rec.getD 3 0, rec.getD 4 0]
      pure (Op.set (← o 1) k, 5)
    | 3 => do
      let some mode := derefModeOf (rec.getD 4 0) | throw badInput
      pure (Op.deref (← o 1) (← o 2) (← o 3) mode, 5)
    | 5 => do
      let flags ← decodeFlags (rec.getD 11 0)
      let m := #v[← o 1, ← o 2, ← o 3, ← o 4]
      let tail ← o 5
      let b8 ← o 6
      let cap ← o 7
      let out ← o 8
      let x := #v[← o 9, ← o 10]
      pure (Op.keccak m tail b8 cap out x flags, 12)
    | _ => throw badInput
  if !(rec.drop used).all (· == 0) then throw badInput
  pure op

/-! ## Hints -/

/-- `bits_dest`: a `BitsDest` from its kind and offset. -/
def bitsDest (kind off : Nat) : Dec Exec.BitsDest :=
  match kind with
  | 0 => do pure (.stack (← u32Of off))
  | 1 => do pure (.heap (← u32Of off))
  | _ => fail badInput

/-- A name by its index, copied (`string_of`). -/
def nameAt (names : List String) (i : Nat) : Dec String := do
  let some n := names[i]? | fail badInput
  reserve
  pure n

/-- `decode_hint`: a hint record's kind and fields, the `AllocArm` sizes from `armSizes`, which it
consumes; the shapes the executor panics on refused; the words after the fields zero. -/
def decodeHint (rec : List Nat) (names : List String) (armSizes : List Nat) :
    Dec (RHint × List Nat) := do
  let p := fun i ↦ u32Of (rec.getD (2 + i) 0)
  let name := fun i ↦ nameAt names (rec.getD (2 + i) 0)
  let dest := fun i ↦ bitsDest (rec.getD (2 + i) 0) (rec.getD (3 + i) 0)
  let (h, used, armSizes) ← match rec.getD 1 0 with
    | 0 => do pure (RHint.frameAddress (← p 0), 1, armSizes)
    | 1 => do
      pure (RHint.allocFrames (← p 0) (← p 1) (← p 2) (kOf (rec.getD 5 0)) (← p 4), 5, armSizes)
    | 2 => do pure (RHint.alloc (← p 0) (← p 1), 2, armSizes)
    | 3 => do pure (RHint.allocDyn (← p 0) (← p 1), 2, armSizes)
    | 4 => do
      let n ← p 2
      if armSizes.length < n then fail badInput
      let these := armSizes.take n
      let rest := armSizes.drop n
      reserve
      let sizes ← these.mapM u32Of
      pure (RHint.allocArm (← p 0) (← p 1) sizes, 3, rest)
    | 5 => do pure (RHint.cellAddress (← p 0) (← p 1), 2, armSizes)
    | 6 => do pure (RHint.witnessStack (← name 0) (← p 1) (← p 2), 3, armSizes)
    | 7 => do pure (RHint.witnessHeap (← name 0) (← p 1) (← p 2) (← p 3), 4, armSizes)
    | 8 => do pure (RHint.log2Ceil (← dest 0) (← p 2) (← p 3) (← p 4), 5, armSizes)
    | 9 => do
      let nbits ← p 3
      if 192 < nbits then fail badInput
      pure (RHint.bitDecompose (← p 0) (← dest 1) nbits, 4, armSizes)
    | 10 => do pure (RHint.bitDecomposeExp (← p 0) (← dest 1) (← p 3), 4, armSizes)
    | 11 => do
      let startCell ← match rec.getD 9 0, rec.getD 10 0 with
        | 0, 0 => pure none
        | 1, c => do pure (some (← u32Of c))
        | _, _ => fail badInput
      pure (RHint.digitDecomposeExp (← p 0) (← dest 1) (← p 3) (← p 4) (← p 5) (← p 6) startCell,
        9, armSizes)
    | 12 => do
      let start ← p 4
      let width ← p 5
      let count ← p 6
      if 192 < start + width * count then fail badInput
      pure (RHint.windowsExp (← p 0) (← dest 1) (← p 3) start width count, 7, armSizes)
    | 13 => do
      let len ← p 2
      if ¬ (1 ≤ len ∧ len ≤ 3) then fail badInput
      pure (RHint.fieldLimbs (← p 0) (← p 1) len, 3, armSizes)
    | 14 => do pure (RHint.inverse (← p 0) (← p 1), 2, armSizes)
    | 15 => do
      let _label ← name 0
      pure (RHint.print (← p 1), 2, armSizes)
    | _ => fail badInput
  unused rec (2 + used)
  pure (h, armSizes)

/-- The first loop over the hint records: each `pc` below the program's length and none below the
last; the count of lists. -/
def checkPcs (len : Nat) : List (List Nat) → Option Nat → Nat → Dec Nat
  | [], _, lists => pure lists
  | rec :: recs, last, lists => do
    let pc := rec.getD 0 0
    if len ≤ pc ∨ (last.elim false (pc < ·)) then fail badInput
    checkPcs len recs (some pc) (lists + if last = some pc then 0 else 1)

/-- A list's hints, decoded in turn (`list.push(decode_hint(..)?)`). -/
def decodeHints (names : List String) : List (List Nat) → List Nat → Dec (List RHint × List Nat)
  | [], armSizes => pure ([], armSizes)
  | rec :: recs, armSizes => do
    let (h, armSizes) ← decodeHint rec names armSizes
    let (hs, armSizes) ← decodeHints names recs armSizes
    pure (h :: hs, armSizes)

/-- `HashMap::insert`: the entry for `pc` replaced by `list`. -/
def insertList (m : List (Nat × List RHint)) (pc : Nat) (list : List RHint) :
    List (Nat × List RHint) :=
  m.filter (·.1 != pc) ++ [(pc, list)]

/-- The second loop: each `pc`'s run of records as one list, inserted into the map. -/
def groupHints (names : List String) (m : List (Nat × List RHint)) :
    List (List Nat) → List Nat → Nat → Dec (List (Nat × List RHint) × List Nat)
  | [], armSizes, _ => pure (m, armSizes)
  | rest@(first :: _), armSizes, fuel + 1 => do
    let pc := first.getD 0 0
    let n := (rest.takeWhile (·.getD 0 0 == pc)).length
    let these := rest.take n
    reserve
    let (list, armSizes) ← decodeHints names these armSizes
    groupHints names (insertList m pc list) (rest.drop n) armSizes fuel
  | _ :: _, armSizes, 0 => pure (m, armSizes)

/-! ## Streams and names -/

/-- The names: each byte count's split of the bytes, valid UTF-8; the bytes used up. -/
def decodeNames : List Nat → List UInt8 → List String → Dec (List String)
  | [], rest, acc => if rest = [] then pure acc else fail badInput
  | n :: ns, rest, acc => do
    if rest.length < n then fail badInput
    let some s := String.fromUTF8? ⟨(rest.take n).toArray⟩ | fail badInput
    decodeNames ns (rest.drop n) (acc ++ [s])

/-- A stream's entries: each its value count's run of the values. -/
def decodeEntries : List Nat → List (List Nat) → Dec (List (List E) × List (List Nat))
  | [], values => pure ([], values)
  | len :: lens, values => do
    if values.length < len then fail badInput
    reserve
    let entry := (values.take len).map eOf
    let (rest, values) ← decodeEntries lens (values.drop len)
    pure (entry :: rest, values)

/-- The streams: each its name, its entry count's run of the entries. -/
def decodeStreams (names : List String) :
    List (Nat × Nat) → List Nat → List (List Nat) →
      Dec (List (String × List (List E)) × List Nat × List (List Nat))
  | [], entries, values => pure ([], entries, values)
  | (name, n) :: streams, entries, values => do
    let name ← nameAt names name
    if entries.length < n then fail badInput
    reserve
    let (stream, values) ← decodeEntries (entries.take n) values
    let (rest, entries, values) ← decodeStreams names streams (entries.drop n) values
    pure ((name, stream) :: rest, entries, values)

/-! ## `decode` -/

/-- What `decode` returns: the program's instructions, its hint map's entries in insertion order,
`main`'s frame, the witness and the public input. -/
structure Decoded where
  prog : List Op
  hints : List (Nat × List RHint)
  mainFrame : Nat
  witness : List (String × List (List E))
  publicInput : E × E

/-- **`decode`**: the input's areas checked and decoded, in the Rust's order. -/
def decode (hd : Header) (c : Contents) : Dec Decoded := do
  area hd.instructions hd.instructionCount 8
  area hd.hints hd.hintCount 8
  area hd.armSizes hd.armSizeCount 8
  area hd.nameBytes hd.nameByteCount 1
  area hd.nameLengths hd.nameCount 8
  area hd.streams hd.streamCount 8
  area hd.entries hd.entryCount 8
  area hd.values hd.valueCount 8
  reserve
  let names ← decodeNames c.nameLengths c.nameBytes []
  reserve
  let prog ← (c.instructions.mapM decodeOp : Except Nat (List Op))
  let lists ← checkPcs prog.length c.hints none 0
  reserve
  let (byPc, armSizes) ← groupHints names [] c.hints c.armSizes c.hints.length
  if armSizes ≠ [] then fail badInput
  reserve
  let (witness, entries, values) ← decodeStreams names c.streams c.entries c.values
  if entries ≠ [] ∨ values ≠ [] then fail badInput
  let mainFrame ← u32Of hd.mainFrame
  let _ := lists
  pure ⟨prog, byPc, mainFrame, witness,
    (eOf (hd.publicInput.take 3), eOf (hd.publicInput.drop 3))⟩

/-! ## `Program::new` -/

/-- `g_pow`: the word of `g^e`. -/
def gPowWord (e : Nat) : Nat := (g ^ e).lane.toNat

/-- `encode`: an instruction's bytecode tuple after its pc, the opcode `g^op`, then the operand
slots: offsets as g-powers, a `SET`'s immediate as its limbs, a `DEREF`'s flags as `0` or `1`, a
`KECCAK`'s flag word; unused slots zero. `none` for flags no word encodes. -/
def encode (op : Op) : Option (List Nat) :=
  let put := fun (opcode : Nat) (offsets words : List Nat) ↦
    let ws := gPowWord opcode :: offsets.map gPowWord ++ words
    ws ++ List.replicate (12 - ws.length) 0
  match op with
  | .xor a b c => some (put 0 [a, b, c] [])
  | .mul a b c => some (put 1 [a, b, c] [])
  | .set o k => some (put 2 [o] [k.c0.lane.toNat, k.c1.lane.toNat, k.c2.lane.toNat])
  | .deref o1 o2 o3 mode =>
    some (put 3 [o1, o2, o3] [if mode = .pc then 1 else 0, if mode = .fp then 1 else 0])
  | .jump c d f => some (put 4 [c, d, f] [])
  | .keccak m tail b8 cap out x flags =>
    (LeanVM.Arithmetization.keccakFlagWord flags).lane.toNat |> fun w ↦
      if keccakFlagsAreValid w then
        some (put 5 [m[0], m[1], m[2], m[3], tail, b8, cap, out, x[0], x[1]] [w])
      else none

/-- `is_valid_encoding_of_a_leanisa_program`'s check of one instruction, on its slots `0` to `15`:
slots `0` to `2` zero, slot `3` the opcode `1 << op` of a table, then the slots each opcode leaves
zero, a `DEREF`'s flags `(0, 0)`, `(1, 0)` or `(0, 1)`, a `KECCAK`'s flag word valid. -/
def instructionValid (slot : Nat → Nat) : Bool :=
  let zeroFrom := fun first ↦ (List.range 16).all fun s ↦ s < first || slot s == 0
  slot 0 == 0 && slot 1 == 0 && slot 2 == 0 &&
    match (List.range 6).find? fun op ↦ slot 3 == 2 ^ op with
    | some 3 => ((slot 7, slot 8) == (0, 0) || (slot 7, slot 8) == (1, 0) ||
        (slot 7, slot 8) == (0, 1)) && zeroFrom 9
    | some 5 => keccakFlagsAreValid (slot 14) && zeroFrom 15
    | some 2 => zeroFrom 8
    | some _ => zeroFrom 7
    | none => false

/-- `BUS_BITS`: a bytecode has `2^BUS_BITS` slots per instruction. -/
def busBits : Nat := 4

/-- `OPCODE_SLOT`: the slot of a tuple's first word. -/
def opcodeSlot : Nat := 3

/-- `Program::new`'s writes into the stacked bytecode, in order: for each instruction `pc` of `n`,
each of its tuple's `12` words `i` (`BYTECODE_OPERANDS + 1`, a tuple being an array of that length)
at `(OPCODE_SLOT + i) · n + pc`. -/
def stackWrites (n : Nat) (tuples : List (List Nat)) : List (Nat × Nat) :=
  (List.range n).flatMap fun pc ↦ (List.range 12).map fun i ↦
    ((opcodeSlot + i) * n + pc, (tuples.getD pc []).getD i 0)

/-- **The stacked bytecode** `Program::new` builds from the tuples `encode` gives: `n << BUS_BITS`
zeros, then `stackWrites`. -/
def stackBytecode (tuples : List (List Nat)) : Array Nat :=
  (stackWrites tuples.length tuples).foldl (fun a w ↦ a.setIfInBounds w.1 w.2)
    (Array.replicate (tuples.length <<< busBits) 0)

/-- `is_valid_encoding_of_a_leanisa_program`: the stacked bytecode `n << BUS_BITS` words long for a
power of two `n ≤ 2^30`, each instruction `pc` valid on its slots `s · n + pc`. -/
def bytecodeValid (stacked : Array Nat) : Bool :=
  let n := stacked.size >>> busBits
  decide n.isPowerOfTwo && stacked.size == n <<< busBits && decide (n ≤ 2 ^ 30) &&
    (List.range n).all fun pc ↦ instructionValid fun s ↦ stacked.getD (s * n + pc) 0

/-- A program's tuples, as `encode` gives them (`BytecodeShape` where one fails). -/
def encodeAll (prog : List Op) : Dec (List (List Nat)) :=
  prog.mapM fun op ↦ match encode op with
    | some t => (pure t : Dec (List Nat))
    | none => fail badProgram

/-- **`Program::new`**: each instruction's tuple, the stacked bytecode, and the verifier's check of
it (`Bytecode::new`); the stacked bytecode. -/
def programNew (prog : List Op) : Dec (Array Nat) := do
  let tuples ← encodeAll prog
  let stacked := stackBytecode tuples
  if bytecodeValid stacked then pure stacked else fail badProgram

/-- `isa::Program`: the compiled program (its hint map in an iteration order `σ`, taken below) and
the stacked bytecode. -/
structure Program where
  decoded : Decoded
  stacked : Array Nat

/-- **`start`**: decode the input, then `Program::new`; the program and the witness and public
input in `decoded`. -/
def start (hd : Header) (c : Contents) : Dec Program := do
  let d ← decode hd c
  let stacked ← programNew d.prog
  pure ⟨d, stacked⟩

/-- The compiled program the executor's model takes, its hint map's entries in the iteration order
`hints`. -/
def Decoded.compiled (d : Decoded) (hints : List (Nat × List RHint)) : Compiled :=
  ⟨d.prog.toArray, d.mainFrame, hints⟩

end

end ProverAsm.Model.Shim
