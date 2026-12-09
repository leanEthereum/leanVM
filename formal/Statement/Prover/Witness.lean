module

public import Statement.Verifier.Lib
public import Std.Data.HashMap

/-!
# The witness of an execution, executable

The run of a trace through the address indices (`powIndex`, `gLogIn`: a word's index looked up in a
hash map), recording each state stepped from, its bytecode slot and the instruction fetched there
(`runSteps`); then the six opcode tables' rows in one pass over the steps, each read carrying its
cell's count so far, the counters stepping by `g` in place (`rowsOf`), the `KECCAK` rows then put
in the execution's order with their states (`keccakTable`). The address indices and the
public boundary are the knowledge extractor's too (`lean_vm`,
`LeanVM/Protocol/Extraction/Fast/Address.lean`, `candidateExecutionTable_eq`).
-/

@[expose] public section

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-! ## The address indices and the public boundary -/

/-- Insert `g^i ↦ i` into `m`, keyed by the lane of `g^i`, for the `n` indices `i` from `i₀`,
where `x = g^i₀`: one multiplication and one insertion per index. -/
def powIndexFrom : Nat → Nat → K → Std.HashMap UInt64 Nat → Std.HashMap UInt64 Nat
  | 0, _, _, m => m
  | n + 1, i, x, m => powIndexFrom n (i + 1) (x * g) (m.insert x.lane i)

/-- **The index of the address space of `2^κ` words**: the lane of `g^i` ↦ `i`, for `i < 2^κ`. -/
def powIndex (κ : Nat) : Std.HashMap UInt64 Nat := powIndexFrom (2 ^ κ) 0 1 ∅

/-- The index of address `a` among `2^κ` words, looked up in `idx`: `some i` when `idx` maps the
lane of `a` to `i < 2^κ` (`addressIndex?`, computed). -/
def gLogIn (idx : Std.HashMap UInt64 Nat) (κ : Nat) (a : K) : Option (Fin (2 ^ κ)) :=
  match idx[a.lane]? with
  | some i => if h : i < 2 ^ κ then some ⟨i, h⟩ else none
  | none => none

/-- **The public boundary** (`HoldsPublicInput`), decided: the memory has between `2^minLogMem`
and `2^maxLogMem` words, and words `0` and `1` (at the addresses `g^0`, `g^1`) hold the public
input. -/
def boundaryOK {prog : LeanIsaProgram} (input : PublicInput) (t : Execution prog) : Bool :=
  if h : minLogMem ≤ t.logMemorySize ∧ t.logMemorySize ≤ maxLogMem then
    decide (t.memory ⟨0, Nat.two_pow_pos t.logMemorySize⟩ = input.word0) &&
      decide (t.memory ⟨1, Nat.one_lt_two_pow (by unfold minLogMem at h; omega)⟩ = input.word1)
  else false

end LeanVM.Extraction

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol.Verifier

/-! ## The run -/

/-- One step of a run: the state stepped from, the bytecode slot of its counter, and the
instruction fetched there. -/
structure Step where
  /-- The program counter stepped from. -/
  pc : K
  /-- The frame pointer stepped from. -/
  fp : K
  /-- The bytecode slot of `pc`: `pc = g^slot`. -/
  slot : Nat
  /-- The instruction fetched at `pc`. -/
  ins : LeanIsaInstruction

/-- The memory reader through the index `memIdx` (`MemoryImage.read`, computed). -/
def readIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (a : K) : Option E :=
  (gLogIn memIdx κ a).map img

/-- `n` steps from `r` (`run`, computed through the indices, the instruction of slot `i` read
from `code`, `prog.code` tabulated), the steps taken pushed on `acc`: the steps and the state
reached; `none` if a step fails or the machine halts first. -/
def stepsFrom (memIdx codeIdx : Std.HashMap UInt64 Nat) (prog : LeanIsaProgram)
    (code : Vector LeanIsaInstruction (2 ^ prog.logSize)) {κ : Nat} (img : MemoryImage κ) :
    Nat → Registers K → Array Step → Option (Array Step × Registers K)
  | 0, r, acc => some (acc, r)
  | n + 1, r, acc =>
    if r = Registers.final prog then none
    else
      match gLogIn codeIdx prog.logSize r.pc with
      | none => none
      | some i =>
        match executeWith (readIn memIdx img) r code[i] with
        | none => none
        | some r' =>
          stepsFrom memIdx codeIdx prog code img n r' (acc.push ⟨r.pc, r.fp, i.val, code[i]⟩)

/-- **The run of a trace**: its `t.steps` steps from the initial state, when they end in the
final state; `none` otherwise. The program's instructions are tabulated once. -/
def runSteps (memIdx codeIdx : Std.HashMap UInt64 Nat) (prog : LeanIsaProgram)
    (t : Execution prog) : Option (Array Step) :=
  match stepsFrom memIdx codeIdx prog (Vector.ofFn prog.instructions) t.memory t.stepCount
      Registers.initial
    #[] with
  | some (acc, r) => if r = Registers.final prog then some acc else none
  | none => none

/-- The number of steps of opcode `op` (`Execution.opcodeCount`, computed). -/
def opCount (steps : Array Step) (op : Opcode) : Nat :=
  steps.countP fun st ↦ decide (st.ins.opcode = op)

/-- The committed size of an execution from its memory log-size and its counts
(`Execution.committedSize`). -/
def committedSizeOf (logSize κ : Nat) (count : Opcode → Nat) : Nat :=
  let height (op : Opcode) : Nat := 2 ^ log2Ceil (count op)
  let keccakHeight : Nat := 2 ^ max (log2Ceil (count .keccak)) 9
  3 * 2 ^ κ + 2 ^ logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 16 * keccakHeight + 2 ^ 6 * keccakHeight

/-- The greatest committed size the verifier admits, `2^30`. -/
def maxCommitted : Nat := 2 ^ 30

/-! ## The rows -/

/-- The limbs of the word at `a`, zero when there is none (`MemoryImage.limbsAt`, computed). -/
def limbsIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (a : K) :
    Vector K 2 :=
  match readIn memIdx img a with
  | some v => #v[v.limb 0, v.limb 1]
  | none => #v[0, 0]

/-- The cells an instruction reads, in the order its row's reads carry them (`readAddrs`,
computed), `none` for a read the row does not make, whose count stays `1`: a `KECCAK`'s nine
message cells (but those its flags skip), its token if it is linked, then the cells it writes (the
first output cell, the second, the token). -/
def addrsIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (fp : K) :
    LeanIsaInstruction → List (Option K)
  | .xor oA oB oC | .mulNative oA oB oC | .jump oA oB oC =>
    [some (fp * oA), some (fp * oB), some (fp * oC)]
  | .setConstant o _ => [some (fp * o)]
  | .deref o1 o2 o3 _ =>
    [some (fp * o1), some ((limbsIn memIdx img (fp * o1))[0] * o2), some (fp * o3)]
  | .keccak om orun ob8 otok oout _ flags =>
      (List.finRange 9).map (fun c ↦
        if flags.skips c then none else some (fp * keccakMessageOffset om orun ob8 c)) ++
        [if flags.linked then some (fp * otok) else none,
          if flags.w0 then some (fp * oout) else none,
          if flags.w1 then some (fp * (g * oout)) else none,
          if flags.more then some (fp * (g ^ 2 * oout)) else none]

/-- The counts of a sequence of reads: each read gets its cell's counter, which then steps by
`g`, in place; a read not made gets `1`; the counts are pushed on `cs`. -/
def countReads (memIdx : Std.HashMap UInt64 Nat) (κ : Nat) :
    List (Option K) → Array K → Array K → Array K × Array K
  | [], cs, ctr => (cs, ctr)
  | some a :: rest, cs, ctr =>
    match gLogIn memIdx κ a with
    | some i => countReads memIdx κ rest (cs.push (ctr.getD i.val 1)) (ctr.modify i.val (g * ·))
    | none => countReads memIdx κ rest (cs.push 1) ctr
  | none :: rest, cs, ctr => countReads memIdx κ rest (cs.push 1) ctr

/-- The lane `l` of a state, as a `K` word. -/
def laneK (S : KeccakState) (l : Nat) : K := K.ofLane (Keccak.lane S l)

/-- The raw row of an instruction executed from `(pc, fp)` (`rowOf`, computed): the typed row of
its table as an array, with the read counts `c 0, c 1, …` and the bytecode count `rbc`. A
`KECCAK`'s row here holds its counts and `rbc`; the rest is added in the table's order
(`keccakRowAt`). -/
def rowIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (pc fp : K)
    (c : Nat → K) (rbc : K) : LeanIsaInstruction → Array K
  | .xor oA oB oC | .mulNative oA oB oC =>
    let vA := limbsIn memIdx img (fp * oA)
    let vB := limbsIn memIdx img (fp * oB)
    #[pc, fp, oA, oB, oC, vA[0], vA[1], vB[0], vB[1], c 0, c 1, c 2, rbc]
  | .setConstant o k => #[pc, fp, o, k.limb 0, k.limb 1, c 0, rbc]
  | .deref o1 o2 o3 mode =>
    let v3 := limbsIn memIdx img (fp * o3)
    #[pc, fp, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2,
      (limbsIn memIdx img (fp * o1))[0], v3[0], v3[1], c 0, c 1, c 2, rbc]
  | .jump oc od of =>
    let vc := (limbsIn memIdx img (fp * oc))[0]
    #[pc, fp, oc, od, of, vc, (limbsIn memIdx img (fp * od))[0],
      (limbsIn memIdx img (fp * of))[0], c 0, c 1, c 2, rbc,
      if vc = 0 then 0 else vc⁻¹, if vc = 0 then 0 else 1]
  | .keccak .. => Array.ofFn (fun j : Fin 13 ↦ c j) ++ #[rbc]

/-- The table of an opcode, in the ensemble's order. -/
def opTableIdx : Opcode → Nat
  | .xor => 0
  | .mulNative => 1
  | .setConstant => 2
  | .deref => 3
  | .jump => 4
  | .keccak => 5

/-- The rows built so far: the six tables' rows (the `KECCAK` table's in run order, with the
step's instruction), the memory cells' and the bytecode slots' counters (`g^n` after `n`
reads). -/
structure Rows where
  /-- The six opcode tables' rows, in the ensemble's order. -/
  tabs : Array (Array (Array K))
  /-- The memory cells' counters, by index. -/
  mem : Array K
  /-- The bytecode slots' counters, by index. -/
  bc : Array K
  /-- The `KECCAK` steps in run order: their registers, instruction and row. -/
  keccak : Array (Registers K × LeanIsaInstruction × Array K)

/-- The rows of one more step: its reads take their cells' counts, its bytecode read its slot's,
and its row is pushed on its table (a `KECCAK`'s on the run-order list). -/
def stepRows (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (acc : Rows)
    (st : Step) : Rows :=
  -- the fields taken out first, so that each counter array is updated in place
  let ⟨tabs, mem, bc, keccak⟩ := acc
  let (cs, mem) := countReads memIdx κ (addrsIn memIdx img st.fp st.ins) #[] mem
  let row := rowIn memIdx img st.pc st.fp (fun j ↦ cs.getD j 1) (bc.getD st.slot 1) st.ins
  let bc := bc.modify st.slot (g * ·)
  if st.ins.opcode = .keccak then ⟨tabs, mem, bc, keccak.push (⟨st.pc, st.fp⟩, st.ins, row)⟩
  else ⟨tabs.modify (opTableIdx st.ins.opcode) (·.push row), mem, bc, keccak⟩

/-- **The rows of a run**: one pass over its steps, from empty tables and every counter `1`. -/
def rowsOf (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (logSize : Nat)
    (steps : Array Step) : Rows :=
  steps.foldl (stepRows memIdx img)
    ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 1, Array.replicate (2 ^ logSize) 1, #[]⟩

/-! ## The `KECCAK` table -/

/-- The words of a state's output, `outputWords` as `K` words. -/
def outputWordsK (S : KeccakState) : Array K := (outputWords S).toArray.map K.ofLane

/-- A mask of the low `b` bytes of a word. -/
def lowBytes (b : Nat) : UInt64 :=
  if 8 ≤ b then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< (8 * b).toUInt64) - 1

/-- A `KECCAK` row's fill limbs `(fill0, fill1)`, from its message cells `cells` and the cells `a`,
`b` at `[o_out]` and `[g · o_out]`: under a stream write at byte `2c`, the written cells' limb the
window leaves whole (`b`'s high limb for `c < 4`, `a`'s low one otherwise), and the bytes of the
two limbs the window shares with the cells, outside the window; otherwise the message's limb that
holds no lane (cell `0`'s low limb in the odd layout, cell `8`'s high one in the even), and
zero. -/
def keccakFills (f : KeccakFlags) (cells : Fin 9 → E) (a b : E) : K × K :=
  match f.sw with
  | some c =>
    let limbs := [(a.limb 0).lane, (a.limb 1).lane, (b.limb 0).lane, (b.limb 1).lane]
    let o := 2 * (c.val % 4)
    let first := if 4 ≤ c.val then 1 else 0
    (K.ofLane (limbs.getD (if 4 ≤ c.val then 0 else 3) 0),
      K.ofLane (limbs.getD first 0 &&& lowBytes o ||| limbs.getD (first + 2) 0 &&& ~~~lowBytes (o + 2)))
  | none => (if f.odd then (cells 0).limb 0 else (cells 8).limb 1, 0)

/-- The `KECCAK` row at position `p`, of the step `(ins, row)` of the run (its counts from
`rowIn`), after the state `prev`, with the hinted value `v`: its input state (`keccakInput`, its
message cells read through the index), with the row completed: its head (the state, the flag word,
the fill limbs, the offsets, the immediate), the input lanes, the output words, `prev`'s words, `g^p`,
the input words, its counts and `rbc`. `none` if the instruction is no `KECCAK`, a message read
or the input fails, or a cell `keccakRow?` checks holds another word: the token `g^p` at `[o_tok]`
of a linked step, the output cells, the token `g^(p + 1)` under `more`. -/
def keccakRowAt (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (p : Nat)
    (prev : KeccakState) (pc fp : K) (v : Vector UInt8 18) (ins : LeanIsaInstruction)
    (row : Array K) : Option (KeccakState × Array K) :=
  match ins with
  | .keccak om orun ob8 otok oout imm f => do
    let read := readIn memIdx img
    let cells ← readMessage read fp (keccakMessageOffset om orun ob8) f.skips
    let input ← keccakInput f cells imm prev v.toList
    let out := keccakF1600 input
    if f.linked then
      guard (read (fp * otok) = some (ofK (addressOfIndex p)))
    match f.sw with
    | some c =>
      guard ((cells 0).limb 0 = 0)
      let a ← read (fp * oout)
      let b ← read (fp * (g * oout))
      guard (streamWindow c a b = outputValue out)
    | none =>
      if f.w0 then
        guard (read (fp * oout) = some (firstOutputCell out))
      if f.w1 then
        guard (read (fp * (g * oout)) = some (secondOutputCell f.trunc out))
    if f.more then
      guard (read (fp * (g ^ 2 * oout)) = some (ofK (addressOfIndex (p + 1))))
    let cell := fun (a : K) ↦ let l := limbsIn memIdx img a; E.ofLimbs l[0] l[1]
    let (fill0, fill1) := keccakFills f cells (cell (fp * oout)) (cell (fp * (g * oout)))
    let word := keccakFlagWord f
    let prevWords := outputWordsK prev
    pure (out, #[pc, fp, word, fill1, om[0], om[1], om[2], om[3], om[4], om[5], orun, ob8, otok, oout,
        imm, fill0] ++ Array.ofFn (fun l : Fin 25 ↦ laneK input l) ++ outputWordsK out ++
      (keccakPrevWords.map (prevWords.getD · 0)).toArray ++ #[g ^ p] ++
      ((inputWords input word.lane fill1.lane).map K.ofLane).toArray ++ row)
  | _ => none

/-- Take the first step of `pending` whose registers are `r`: it, and the others. -/
def takeStep (r : Registers K) (pending : List (Registers K × LeanIsaInstruction × Array K)) :
    Option ((LeanIsaInstruction × Array K) × List (Registers K × LeanIsaInstruction × Array K)) :=
  match pending.findIdx? (·.1 = r) with
  | some i => (pending[i]?).map fun x ↦ (x.2, pending.eraseIdx i)
  | none => none

/-- The `KECCAK` table's rows in the order `order` (registers and hinted values), from position
`p` after the state `prev`: each position takes the first pending step of the run at its
registers. `none` unless the order takes every step, each once, and every row holds
(`keccakRowAt`). -/
def keccakRowsFrom (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) :
    List (Registers K × Vector UInt8 18) → Nat → KeccakState →
      List (Registers K × LeanIsaInstruction × Array K) → Array (Array K) →
      Option (Array (Array K))
  | [], _, _, pending, acc => if pending.isEmpty then some acc else none
  | (r, v) :: order, p, prev, pending, acc => do
    let ((ins, row), pending) ← takeStep r pending
    let (out, row) ← keccakRowAt memIdx img p prev r.pc r.fp v ins row
    keccakRowsFrom memIdx img order (p + 1) out pending (acc.push row)

/-- **The `KECCAK` table** of the rows of a run, in the execution's order `order`: the table's
rows put in place; `none` if the order is not the run's steps or a row fails (`keccakRowAt`). -/
def keccakTable (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (order : List (Registers K × Vector UInt8 18)) (acc : Rows) : Option Rows :=
  (keccakRowsFrom memIdx img order 0 zeroState acc.keccak.toList #[]).map fun rows ↦
    { acc with tabs := acc.tabs.set! 5 rows }

end LeanVM.Prover

end
