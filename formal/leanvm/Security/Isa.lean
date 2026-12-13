module

public import Spec.Common.Field

/-!
# leanISA

The first of `Security`'s four parts (leanISA, the permutation model, the SNARK notion for leanISA,
the main theorem): what a program is and what a valid execution of it is, the relation leanVM's
knowledge soundness extracts (`Security/Snark.lean`, `Security/LeanVm.lean`).

The leanVM instruction set, from §2 of the leanVM specification
(`doc/leanvm/body/02-vm-specification.tex`): memory, registers, instructions, programs,
one step, `run`, a valid execution (`ValidExecution`) and the instruction counts. How the
verifier receives a program is the proof system's (`Spec/Zkvm/Encoding.lean`).

Words are elements of `E = K[y]/(y² + x·y + 1)`, `K = GF(2^64)`. Addresses are powers of the
generator `g` of `K*`: memory word `i` and bytecode slot `i` both sit at `g^i`. The machine has two
registers, `pc` and `fp`, and halts in the final state `(pcFinal, fpFinal) = (g^(N_prog - 1), 1)`:
the last slot in `main`'s frame. The memory is fixed before the run and only read: every instruction
checks a relation on the words it reads, so all nondeterminism is the choice of the memory.
-/

@[expose] public section

namespace LeanVM.Parameters

/-- The six instructions, in bus-code order. -/
inductive Opcode
  /-- `XOR`: an addition in `E`. -/
  | xor
  /-- `MUL`: a product in `E`. -/
  | mulNative
  /-- `SET`: a constant. -/
  | setConstant
  /-- `DEREF`: a read through a computed address. -/
  | deref
  /-- `JUMP`: a conditional jump. -/
  | jump
  /-- `KECCAK`: one Keccak-f[1600] permutation. -/
  | keccak
  deriving DecidableEq

/-- The greatest bytecode log-size, in instructions. -/
def maxLogBytecode : Nat := 30

end LeanVM.Parameters

namespace LeanVM.Semantics

open Common

open LeanVM.Parameters Common.Parameters

attribute [local instance] Common.decEqFinFunction

/-! ## Memory -/

open Classical in
noncomputable def addressIndex? (κ : Nat) (address : K) : Option (Fin (2 ^ κ)) :=
  if h : ∃ i : Fin (2 ^ κ), address = addressOfIndex i then some (Classical.choose h) else none

abbrev MemoryImage (κ : Nat) : Type := Fin (2 ^ κ) → E

noncomputable def MemoryImage.read {κ : Nat} (memory : MemoryImage κ) (address : K) : Option E :=
  (addressIndex? κ address).map memory

structure PublicInput where
  lanes : Fin 4 → K
  deriving DecidableEq

/-- Memory word `0` holds `lane₀ + lane₁·y`. -/
def PublicInput.word0 (p : PublicInput) : E := E.ofLimbs (p.lanes 0) (p.lanes 1)

/-- Memory word `1` holds `lane₂ + lane₃·y`. -/
def PublicInput.word1 (p : PublicInput) : E := E.ofLimbs (p.lanes 2) (p.lanes 3)

/-! ## Instructions and programs

An operand `o` names the word at `fp · o`, written `[o]`. -/

/-- What a `DEREF` stores: a local word, the return address, or the frame pointer. -/
inductive DerefMode
  /-- A local word, `[o₃]`. -/
  | cell
  /-- The return address, `g² · pc`: two instructions on. -/
  | pc
  | fp
  deriving DecidableEq

/-- A `KECCAK`'s flags, the bits of its flag word (`keccakFlagWord`), each one bit but `place`, one
of eight bits or none. The program fixes them, never the prover.

* `odd`: the message cells are read in the odd layout (`cellLanes`).
* `outOdd`: the output's rate is written in the odd layout.
* `outTwo`, `outAll`: the output's first two cells are written, or all thirteen; without either,
  its first cell.
* `val`: the input's bytes `40` to `57` are the value in the slot at `[o_x₀]`, its bytes `58` to
  `75` the value in the slot at `[o_x₁]` (`keccakInput`).
* `place`: `some c`, a placed write at byte `2c`: the output's first `18` bytes are bytes `2c` to
  `2c + 17` of the two cells `[o_out]`, `[g · o_out]`, whose other bytes the step leaves to memory
  (`placedBytes`). -/
structure KeccakFlagBits where
  odd : Bool := false
  outOdd : Bool := false
  outTwo : Bool := false
  outAll : Bool := false
  val : Bool := false
  place : Option (Fin 8) := none
  deriving DecidableEq

/-- The flag combinations the instruction set has: not both `outTwo` and `outAll`; a placed write
only with `outTwo` and not `outOdd`; `val` only without `odd`. -/
def KeccakFlagBits.valid (f : KeccakFlagBits) : Bool :=
  !(f.outTwo && f.outAll) &&
    (f.place.isNone || (f.outTwo && !f.outOdd)) &&
    (!f.val || !f.odd)

/-- The number of output cells a step writes: thirteen under `outAll`, two under `outTwo` (a placed
write's two cells too), else one. -/
def KeccakFlagBits.written (f : KeccakFlagBits) : Nat :=
  if f.outAll then 13 else if f.outTwo then 2 else 1

/-- A `KECCAK`'s flags: a valid combination (`KeccakFlagBits.valid`). -/
structure KeccakFlags extends KeccakFlagBits where
  valid : toKeccakFlagBits.valid = true := by decide
  deriving DecidableEq

/-- The four values `a, b, c, d` on `Fin 4`: a `KECCAK` instruction's offsets. -/
def quad {α : Type} (a b c d : α) : Fin 4 → α := fun i ↦
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

/-- The two values `a, b` on `Fin 2`: a `KECCAK` instruction's value-slot offsets. -/
def pair {α : Type} (a b : α) : Fin 2 → α := fun i ↦ if i.val = 0 then a else b

inductive LeanIsaInstruction
  /-- `[o_C] = [o_A] + [o_B]`. -/
  | xor (oA oB oC : K)
  /-- `[o_C] = [o_A] · [o_B]`. -/
  | mulNative (oA oB oC : K)
  /-- `[o] = k`. -/
  | setConstant (o : K) (k : E)
  /-- `[o₁]` is in `K`, and the word at address `[o₁] · o₂` is the source `mode` selects
  (`derefSource`); `[o₃]` is read in every mode. -/
  | deref (o1 o2 o3 : K) (mode : DerefMode)
  /-- `[o_c]`, `[o_d]`, `[o_f]` are in `K`; jump to `([o_d], [o_f])` if `[o_c] ≠ 0`. -/
  | jump (oc od of : K)
  /-- One Keccak-f[1600] permutation of the input its seventeen cells form
  (`keccakInputCellOffset`, `keccakInput`); its output's cells from `[o_out]` are those `flags`
  name (`executeWith`). -/
  | keccak (om : Fin 4 → K) (otail ob8 ocap oout : K) (ox : Fin 2 → K) (flags : KeccakFlags)
  deriving DecidableEq

def LeanIsaInstruction.opcode : LeanIsaInstruction → Opcode
  | .xor .. => .xor
  | .mulNative .. => .mulNative
  | .setConstant .. => .setConstant
  | .deref .. => .deref
  | .jump .. => .jump
  | .keccak .. => .keccak

/-- A program: `2^logSize ≤ 2^30` instructions, instruction `i` at address `g^i`. -/
structure LeanIsaProgram where
  logSize : Nat
  logSize_le : logSize ≤ maxLogBytecode
  instructions : Fin (2 ^ logSize) → LeanIsaInstruction

noncomputable def LeanIsaProgram.fetch (program : LeanIsaProgram) (pc : K) : Option
    LeanIsaInstruction :=
  (addressIndex? program.logSize pc).map program.instructions

/-! ## `KECCAK`

A `KECCAK` reads seventeen cells (specification §2, the `KECCAK` paragraph): a state in thirteen,
its nine message cells (the rate) in the even or the odd layout then its four capacity cells, two
lanes to a cell, one in each of limbs `0` and `1`; then two value slots of two cells each.

* even layout: cell `c < 8` holds lanes `(2c, 2c + 1)`, cell `8` holds `(16, ·)`;
* odd layout: cell `0` holds `(·, 0)`, cell `1 ≤ c ≤ 8` holds `(2c − 1, 2c)`;
* both: cell `9 ≤ c < 13` holds `(2c − 1, 2c)`.

A limb `·` holds no lane: it is ignored when read and zero when written. A value is `18` bytes; a
value slot holds one at its bytes `0` to `17` and zero at its bytes `18` to `31`, an output's value
is its first `18` bytes (`outputValue`). -/

/-- The lanes cell `c` holds in limbs `0` and `1`, in the layout `odd`; `none` marks a limb that
holds no lane. -/
def cellLanes (odd : Bool) (c : Nat) : Option Nat × Option Nat :=
  if 9 ≤ c ∨ (odd ∧ 1 ≤ c) then (some (2 * c - 1), some (2 * c))
  else if odd then (none, some 0)
  else if c = 8 then (some 16, none)
  else (some (2 * c), some (2 * c + 1))

/-- The state thirteen cells hold in the layout `odd`: lane `l` is the limb of the cell that holds
it. -/
def stateOfCells (cells : Fin 13 → E) (odd : Bool) : KeccakState :=
  (List.finRange 13).foldl (fun s (c : Fin 13) ↦
    let (lo, hi) := cellLanes odd c.val
    let s := match lo with
      | some l => s.setIfInBounds l (cells c |>.limb 0).lane
      | none => s
    match hi with
      | some l => s.setIfInBounds l (cells c |>.limb 1).lane
      | none => s) (Vector.replicate 25 0)

/-- The thirteen cells holding a state in the layout `odd`, a limb holding no lane zero. -/
def cellsOfState (s : KeccakState) (odd : Bool) (c : Fin 13) : E :=
  let limb := fun (l : Option Nat) ↦ match l with
    | some l => K.ofLane (Keccak.lane s l)
    | none => 0
  E.ofLimbs (limb (cellLanes odd c).1) (limb (cellLanes odd c).2)

/-- The value an output carries: its first `18` bytes, lanes `0` and `1` and lane `2`'s low `16`
bits. -/
def outputValue (output : KeccakState) : List UInt8 :=
  ((List.range 3).flatMap fun l ↦ Common.KeccakHash.wordBytes (Keccak.lane output l)).take 18

/-- The offset of cell `c`: `o_m₀, …, o_m₃`, then `g^k · o_tail` for the message cell
`4 + k`, then `o_b8`, then `g^k · o_cap` for the capacity cell `9 + k`, then `g^k · o_x₀` for the
slot cell `13 + k` and `g^k · o_x₁` for the slot cell `15 + k`. -/
def keccakInputCellOffset (om : Fin 4 → K) (otail ob8 ocap : K) (ox : Fin 2 → K)
    (c : Fin 17) : K :=
  if h : c.val < 4 then om ⟨c.val, h⟩
  else if c.val < 8 then g ^ (c.val - 4) * otail
  else if c.val = 8 then ob8
  else if c.val < 13 then g ^ (c.val - 9) * ocap
  else if c.val < 15 then g ^ (c.val - 13) * ox 0
  else g ^ (c.val - 15) * ox 1

/-- Read the seventeen words at the frame-relative offsets `offset c`; `none` if a read fails. -/
def readCells (read : K → Option E) (fp : K) (offset : Fin 17 → K) : Option (Fin 17 → E) :=
  (List.finRange 17).foldr (fun c acc ↦ do
    let v ← read (fp * offset c)
    let rest ← acc
    pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0)

/-- **A `KECCAK`'s input state** with the flags `f`, from its seventeen cells `cells`: the state the
thirteen state cells hold in the layout `odd`; under `val` its bytes `40` to `57` the value in the
slot of cells `13` and `14`, its bytes `58` to `75` the value in the slot of cells `15` and `16`,
that is lanes `5`, `6`, `7` and `8` and lane `9`'s low `32` bits. `none` if, under `val`, the state
cells' bits there or a slot's bytes `18` to `31` are not zero, or, without `val`, a slot cell is
not zero. -/
def keccakInput (f : KeccakFlags) (cells : Fin 17 → E) : Option KeccakState := do
  let s := stateOfCells (fun c ↦ cells (c.castLE (by decide))) f.odd
  let slot (k : Fin 4) : E := cells (Fin.natAdd 13 k)
  if f.val then
    let lane := Keccak.lane s
    let w (k : Fin 4) (i : Fin 2) : UInt64 := ((slot k).limb i).lane
    guard (lane 5 = 0 ∧ lane 6 = 0 ∧ lane 7 = 0 ∧ lane 8 = 0 ∧ lane 9 &&& 0xFFFFFFFF = 0)
    guard (w 1 0 >>> 16 = 0 ∧ w 1 1 = 0 ∧ w 3 0 >>> 16 = 0 ∧ w 3 1 = 0)
    pure (((((s.set 5 (w 0 0)).set 6 (w 0 1)).set 7 (w 1 0 ||| w 2 0 <<< 16)).set 8
      (w 2 0 >>> 48 ||| w 2 1 <<< 16)).set 9 (lane 9 ||| w 2 1 >>> 48 ||| w 3 0 <<< 16))
  else
    guard (∀ k : Fin 4, slot k = 0)
    pure s

/-- The bytes `2c` to `2c + 17` of two cells' `32`, the first's first: where a placed write at
byte `2c` puts an output's value. -/
def placedBytes (c : Fin 8) (a b : E) : List UInt8 :=
  ((a.toBytes ++ b.toBytes).drop (2 * c.val)).take 18

/-! ## One step -/

structure Registers (F : Type) where
  /-- The program counter: the address of the next instruction. -/
  pc : F
  /-- The frame pointer: operand `o` names the word at `fp · o`. -/
  fp : F

/-- Register equality is decided field by field. Not derived: the derived instance decides the
second field under `h ▸` for the first, whose `Eq.rec` makes the kernel compare two register
values by definitional unfolding instead of evaluation, and `g * 1 = g ^ 1` then never
decides. -/
instance {F : Type} [DecidableEq F] : DecidableEq (Registers F) := fun x y ↦
  decidable_of_iff (x.pc = y.pc ∧ x.fp = y.fp) (by cases x; cases y; simp)

def Registers.next (registers : Registers K) : Registers K := ⟨g * registers.pc, registers.fp⟩

def derefSource : DerefMode → Registers K → E → E
  | .cell, _, v3 => v3
  | .pc, registers, _ => ofK (g ^ 2 * registers.pc)
  | .fp, registers, _ => ofK registers.fp

/-- Execute an instruction with the memory reader `read`: read its words, check its relation, and
return the next registers; `none` if a read or a check fails. A taken `JUMP` moves to any elements
`(d, f)` of `K`, as in the specification and the verifier. The deployed executor also requires
both to be powers `g^k`, the target's `k` inside the bytecode and the frame's below `2^28`, its own
address space, and stops after `min(2^30 / 7, (2^32 - 2) / 30)` steps (`2^30` committed words over
the narrowest table's `7` columns, and every access count below `2^32 - 1` at `30` cells a step);
nothing here bounds either: those are the executor's limits, not the statement's. -/
def executeWith (read : K → Option E) (registers : Registers K) :
    LeanIsaInstruction → Option (Registers K)
  | .xor oA oB oC => do
    let vA ← read (registers.fp * oA)
    let vB ← read (registers.fp * oB)
    let vC ← read (registers.fp * oC)
    guard (vC = vA + vB)
    pure registers.next
  | .mulNative oA oB oC => do
    let vA ← read (registers.fp * oA)
    let vB ← read (registers.fp * oB)
    let vC ← read (registers.fp * oC)
    guard (vC = vA * vB)
    pure registers.next
  | .setConstant o k => do
    let v ← read (registers.fp * o)
    guard (v = k)
    pure registers.next
  | .deref o1 o2 o3 mode => do
    let p ← read (registers.fp * o1)
    guard (IsInK p)
    let v3 ← read (registers.fp * o3)
    let v2 ← read (p.limb 0 * o2)
    guard (v2 = derefSource mode registers v3)
    pure registers.next
  | .jump oc od of => do
    let c ← read (registers.fp * oc)
    let d ← read (registers.fp * od)
    let f ← read (registers.fp * of)
    guard (IsInK c ∧ IsInK d ∧ IsInK f)
    pure (if c = 0 then registers.next else ⟨d.limb 0, f.limb 0⟩)
  | .keccak om otail ob8 ocap oout ox f => do
    let cells ← readCells read registers.fp (keccakInputCellOffset om otail ob8 ocap ox)
    let input ← keccakInput f cells
    let output := keccakF1600 input
    match f.place with
    | some c =>
      let a ← read (registers.fp * oout)
      let b ← read (registers.fp * (g * oout))
      guard (placedBytes c a b = outputValue output)
    | none =>
      guard (∀ c : Fin 13, c.val < f.written →
        read (registers.fp * (g ^ c.val * oout)) = some (cellsOfState output f.outOdd c))
    pure registers.next

noncomputable def execute {κ : Nat} (memory : MemoryImage κ) (registers : Registers K) :
    LeanIsaInstruction → Option (Registers K) :=
  executeWith memory.read registers

noncomputable def step {κ : Nat} (program : LeanIsaProgram) (memory : MemoryImage κ)
    (registers : Registers K) : Option (Registers K) :=
  program.fetch registers.pc >>= execute memory registers

/-! ## Valid executions -/

/-- The initial `pc`: the first bytecode slot, `g^0 = 1`. -/
abbrev pcInitial : K := 1

/-- The initial `fp`: `main`'s frame, `g^0 = 1`. -/
abbrev fpInitial : K := 1

def LeanIsaProgram.pcFinal (program : LeanIsaProgram) : K :=
  addressOfIndex (2 ^ program.logSize - 1)

/-- The final `fp`: `main`'s frame again. -/
abbrev fpFinal : K := 1

def Registers.initial : Registers K := ⟨pcInitial, fpInitial⟩

def Registers.final (program : LeanIsaProgram) : Registers K := ⟨program.pcFinal, fpFinal⟩

/-- `n` steps from `r`, halting in the final state: `none` if a step fails or the machine halts
first. The machine halts when both registers are the final state's, checked before each step, as
the specification's loop does (`doc/leanvm/body/02-vm-specification.tex`, §2): the last slot
reached in another frame executes like any other slot, and a step that falls through it, to
`g^(2^logSize)`, which is no bytecode address, fails. At `logSize = 0` the initial and final
states coincide, and the only run is of zero steps. -/
noncomputable def run {κ : Nat} (program : LeanIsaProgram) (memory : MemoryImage κ) :
    Nat → Registers K → Option (Registers K)
  | 0, r => some r
  | n + 1, r =>
    if r = Registers.final program then none else step program memory r >>= run program memory n

/-- An execution: a memory of `2^logMemorySize` words (`2^κ` in the specification) and a number of
steps. -/
structure Execution (program : LeanIsaProgram) where
  logMemorySize : Nat
  /-- The memory, fixed before the run and only read. -/
  memory : MemoryImage logMemorySize
  stepCount : Nat

/-- The memory holds the public input in words `0`, `1`. -/
def HoldsPublicInput {program : LeanIsaProgram} (input : PublicInput)
    (execution : Execution program) : Prop :=
  execution.memory.read (addressOfIndex 0) = some input.word0 ∧
    execution.memory.read (addressOfIndex 1) = some input.word1

def ValidExecution (program : LeanIsaProgram) (input : PublicInput)
    (execution : Execution program) : Prop :=
  HoldsPublicInput input execution ∧
    run program execution.memory execution.stepCount Registers.initial =
      some (Registers.final program)

/-! ## Instruction counts -/

/-- The number of instructions of opcode `opcode` executed in `n` steps from `r`, stepping as `run`
does; the count stops at a step that fails. -/
noncomputable def opcodeCountInRun {κ : Nat} (program : LeanIsaProgram) (memory : MemoryImage κ)
    (opcode : Opcode) : Nat → Registers K → Nat
  | 0, _ => 0
  | n + 1, r =>
    match program.fetch r.pc, step program memory r with
    | some ins, some r' =>
      (if ins.opcode = opcode then 1 else 0) + opcodeCountInRun program memory opcode n r'
    | _, _ => 0

noncomputable def Execution.opcodeCount {program : LeanIsaProgram} (execution : Execution program)
    (opcode : Opcode) : Nat :=
  opcodeCountInRun program execution.memory opcode execution.stepCount Registers.initial

end LeanVM.Semantics

end
