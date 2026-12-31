module

public import Spec.Verifier.Lib
public import Std.Data.HashMap

/-!
# The witness of an execution, executable

The run of a trace through the address indices (`powIndex`, `gLogIn`: a word's index looked up in a
hash map), recording each state stepped from, its bytecode slot and the instruction fetched there
(`runSteps`); then the six opcode tables' rows in one pass over the steps, each read carrying its
cell's count so far, the counters stepping by `g` in place (`rowsOf`). The address indices and the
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
from `code`, `prog.instructions` tabulated), the steps taken pushed on `acc`: the steps and the state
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

/-- **The run of a trace**: its `t.stepCount` steps from the initial state, when they end in the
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
  4 * 2 ^ κ + 2 ^ logSize +
    15 * height .xor + 15 * height .mulNative + 8 * height .setConstant + 15 * height .deref +
    14 * height .jump + 35 * keccakHeight + 2 ^ 6 * keccakHeight

/-- The greatest committed size the verifier admits, the largest stack. -/
def maxCommitted : Nat := 2 ^ Whir.maxLogStack

/-! ## The rows -/

/-- The limbs of the word at `a`, zero when there is none. -/
def limbsIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (a : K) :
    Vector K 3 :=
  match readIn memIdx img a with
  | some v => #v[v.limb 0, v.limb 1, v.limb 2]
  | none => #v[0, 0, 0]

/-- The cells an instruction reads, in the order its row's reads carry them: a `KECCAK`'s seventeen cells, then the first `written` cells from `[o_out]`, those it
writes (a cell it does not write keeps its count). -/
def addrsIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (fp : K) :
    LeanIsaInstruction → List K
  | .xor oA oB oC | .mulNative oA oB oC | .jump oA oB oC => [fp * oA, fp * oB, fp * oC]
  | .setConstant o _ => [fp * o]
  | .deref o1 o2 o3 _ => [fp * o1, (limbsIn memIdx img (fp * o1))[0] * o2, fp * o3]
  | .keccak om otail ob8 ocap oout ox flags =>
      (List.finRange 17).map (fun c ↦ fp * keccakInputCellOffset om otail ob8 ocap ox c) ++
        (List.range flags.written).map fun k ↦ fp * (g ^ k * oout)

/-- The counts of a sequence of reads: each read gets its cell's counter, which then steps by
`g`, in place; the counts are pushed on `cs`. -/
def countReads (memIdx : Std.HashMap UInt64 Nat) (κ : Nat) :
    List K → Array K → Array K → Array K × Array K
  | [], cs, ctr => (cs, ctr)
  | a :: rest, cs, ctr =>
    match gLogIn memIdx κ a with
    | some i => countReads memIdx κ rest (cs.push (ctr.getD i.val 1)) (ctr.modify i.val (g * ·))
    | none => countReads memIdx κ rest (cs.push 1) ctr

/-- The lane `l` of a state, as a `K` word. -/
def laneK (S : KeccakState) (l : Nat) : K := K.ofLane (Keccak.lane S l)

/-- The words of a state's output, `outputWords` as `K` words. -/
def outputWordsK (S : KeccakState) : Array K := (outputWords S).toArray.map K.ofLane

/-- A mask of the low `b` bytes of a word. -/
def lowBytes (b : Nat) : UInt64 :=
  if 8 ≤ b then 0xFFFFFFFFFFFFFFFF else ((1 : UInt64) <<< (8 * b).toUInt64) - 1

/-- A placed write's fills at byte `o`, `(fill_b, part_b, part_a, fill_a)`, from the written cells'
low limbs `limbs` (limb `k` their bytes `8k` to `8k + 7`): the limb wholly below the value, the
bytes below it of the limb it starts in, the bytes past it of the limb it ends in (at their own
positions), the limb wholly past it, zero where there is none. -/
def placeFills (o : Nat) (limbs : List UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let stop := o + keccakValueBytes
  limbs.zipIdx.foldl (fun (fills : UInt64 × UInt64 × UInt64 × UInt64) (own, k) ↦
    let (fillB, partB, partA, fillA) := fills
    if 8 * k + 8 ≤ o then (own, partB, partA, fillA)
    else if stop ≤ 8 * k then (fillB, partB, partA, own)
    else (fillB, if 8 * k < o then own &&& lowBytes (o - 8 * k) else partB,
      if stop < 8 * k + 8 then own &&& ~~~lowBytes (stop - 8 * k) else partA, fillA))
    (0, 0, 0, 0)

/-- A `KECCAK` row's fill limbs `(fill, fill_b, part_b, part_a, fill_a)`, from its read cells
`cells` and the cells `outs` it writes from `[o_out]`: the read limb that holds no lane (cell `0`'s
low limb in the odd layout, cell `8`'s high one in the even); under a placed write at byte `2c`,
the written cells' other bytes (`placeFills`); otherwise zero. -/
def keccakFills (f : KeccakFlags) (cells : Fin 17 → E) (outs : List E) : K × K × K × K × K :=
  let fill := if f.odd then (cells 0).limb 0 else (cells 8).limb 1
  match f.place with
  | some c =>
    let (fillB, partB, partA, fillA) :=
      placeFills (2 * c.val) (outs.flatMap fun x ↦ [(x.limb 0).lane, (x.limb 1).lane])
    (fill, K.ofLane fillB, K.ofLane partB, K.ofLane partA, K.ofLane fillA)
  | none => (fill, 0, 0, 0, 0)

/-- The raw row of an instruction executed from `(pc, fp)`: the typed row of
its table as an array, with the read counts `c 0, c 1, …` and the bytecode count `rbc`. -/
def rowIn (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (pc fp : K)
    (c : Nat → K) (rbc : K) : LeanIsaInstruction → Array K
  | .xor oA oB oC | .mulNative oA oB oC =>
    let vA := limbsIn memIdx img (fp * oA)
    let vB := limbsIn memIdx img (fp * oB)
    #[pc, fp, oA, oB, oC, vA[0], vA[1], vA[2], vB[0], vB[1], vB[2], c 0, c 1, c 2, rbc]
  | .setConstant o k => #[pc, fp, o, k.limb 0, k.limb 1, k.limb 2, c 0, rbc]
  | .deref o1 o2 o3 mode =>
    let v3 := limbsIn memIdx img (fp * o3)
    #[pc, fp, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2,
      (limbsIn memIdx img (fp * o1))[0], v3[0], v3[1], v3[2], c 0, c 1, c 2, rbc]
  | .jump oc od of =>
    let vc := (limbsIn memIdx img (fp * oc))[0]
    #[pc, fp, oc, od, of, vc, (limbsIn memIdx img (fp * od))[0],
      (limbsIn memIdx img (fp * of))[0], c 0, c 1, c 2, rbc,
      if vc = 0 then 0 else vc⁻¹, if vc = 0 then 0 else 1]
  | .keccak om otail ob8 ocap oout ox f =>
    let cells :=
      (readCells (readIn memIdx img) fp (keccakInputCellOffset om otail ob8 ocap ox)).getD fun _ ↦ 0
    let input := (keccakInput f cells).getD (Vector.replicate 25 0)
    let outs := (List.range f.written).map fun k ↦ (readIn memIdx img (fp * (g ^ k * oout))).getD 0
    let (fill, fillB, partB, partA, fillA) := keccakFills f cells outs
    #[pc, fp, keccakFlagWord f, partB, partA, om 0, om 1, om 2, om 3, otail, ob8, ocap, oout, ox 0,
        ox 1, fill, fillB, fillA] ++ Array.ofFn (fun l : Fin 25 ↦ laneK input l) ++
      outputWordsK (keccakF1600 input) ++
      ((inputWords input (keccakFlagWord f).lane partB.lane partA.lane).map K.ofLane).toArray ++
      Array.ofFn (fun j : Fin keccakCounts ↦ c j) ++ #[rbc]

/-- The table of an opcode, in the ensemble's order. -/
def opTableIdx : Opcode → Nat
  | .xor => 0
  | .mulNative => 1
  | .setConstant => 2
  | .deref => 3
  | .jump => 4
  | .keccak => 5

/-- The rows built so far: the six tables' rows, the memory cells' and the bytecode slots'
counters (`g^n` after `n` reads). -/
structure Rows where
  /-- The six opcode tables' rows, in the ensemble's order. -/
  tabs : Array (Array (Array K))
  /-- The memory cells' counters, by index. -/
  mem : Array K
  /-- The bytecode slots' counters, by index. -/
  bc : Array K

/-- The rows of one more step: its reads take their cells' counts, its bytecode read its slot's,
and its row is pushed on its table. -/
def stepRows (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (acc : Rows)
    (st : Step) : Rows :=
  -- the fields taken out first, so that each counter array is updated in place
  let ⟨tabs, mem, bc⟩ := acc
  let (cs, mem) := countReads memIdx κ (addrsIn memIdx img st.fp st.ins) #[] mem
  let row := rowIn memIdx img st.pc st.fp (fun j ↦ cs.getD j 1) (bc.getD st.slot 1) st.ins
  ⟨tabs.modify (opTableIdx st.ins.opcode) (·.push row), mem, bc.modify st.slot (g * ·)⟩

/-- **The rows of a run**: one pass over its steps, from empty tables and every counter `1` but
those of the public input's two cells, at `g`: the verifier's boundary reads of them are their
first reads (`sec:memchan`). -/
def rowsOf (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (logSize : Nat)
    (steps : Array Step) : Rows :=
  steps.foldl (stepRows memIdx img)
    ⟨Array.replicate 6 #[], Array.replicate 2 g ++ Array.replicate (2 ^ κ - 2) 1,
      Array.replicate (2 ^ logSize) 1⟩

end LeanVM.Prover

end
