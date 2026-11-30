module

public import LeanVM.Cost.Machine
public import LeanVM.Cost.Encoding

/-!
# The RAM simulation's interface

The compiler's machine `LeanVM.Cost` compiles to the statement's machine, a RAM
(`Statement/CostMachine.lean`, `LeanVM.Machine`): `Ram.compile` (`Ram/Compile.lean`). This module
holds what the compilation and its simulation proof share.

**Memory map** (`Layout`, `layoutOf`). Cells `0` to `15` are registers: `rZero` (never written,
reads `0`), `rOne` (`1`), `rHP` (the heap pointer), `rFP` (the frame pointer), `rRes` (a body's
result), `rT` (the address a snippet computes) and scratch. Then the static cells, which the
prelude writes once: the constant pool (cell `poolBase + n` holds `n`), the records of the
constructors without fields (cell `tagBase + k` holds `k`, so `false`, `true` and `nil` are
`tagBase`, `tagBase + 1`, `tagBase`), the static data (`[jtBase, jtBase + jtSize)`: the records of
the program's literals). The heap from `heapBase`: the input array, then frames and records,
allocated at `rHP`, which only grows. Every cell but a register is written at most once.

**Values** (`ValRep`). A value is one word: a number is itself; a constructor `k fs`, an array `xs`
and a closure `f us` are a pointer `p` to their record, `m[p] = k` and the fields from `p + 1`,
`m[p] = xs.size` and the entries from `p + 1`, `m[p] = entry f`, `m[p + 1] = us.length` and the
captured values from `p + 2`. A record's cells are frozen (`D`) once written and no later step
changes them (`Extends`). A word's kind is never tested at run time: the simulation follows only
successful runs of `LeanVM.Cost`, where every construct got the kind it needs.

**Frames.** A call of `f` has its frame at `fp`: `m[fp]` the caller's frame pointer, `m[fp + 1]`
the return address, the arguments from `fp + 2` (`argCap` cells), then one slot per node of the
body that is not a leaf, each written once per activation (`frameSize`).

**Operands** (`Operand`). At compile time a function's environment is a list of operands, one per
position: a slot of the frame (`slot off`) or a constant (`imm n`: a number, a tag record, a
literal's record). Leaves (a position, a literal, a constructor without fields) have no code: their
consumer reads their operand. Every other node writes its value to a destination (`Dest`): a fresh
slot, or `rRes` for a body's result.

Also here: the invariants (`StaticOK`, `Inv`, `FrameInv`, `CallFrame`, `Footprint`), runs inside a
program (`Steps`, `CodeAt`), the price factor `priceFactor a = 20a + 16` at `a` limbs of address
and the reserve `4a` each node keeps for its consumer, the snippets the compiler is written with
(`addrI`, `fetchI`, `putI`, `fwdI`, `jmpI`, `jnzI`, `copyI`, each moving a value by `load` and
`store`, priced by its address) and the terms the simulation follows (`InProgram`).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Registers -/

/-- Never written: reads `0`. -/
def rZero : ℕ := 0
/-- Holds `1`. -/
def rOne : ℕ := 1
/-- The heap pointer: the first cell not yet allocated. -/
def rHP : ℕ := 2
/-- The frame pointer: the current activation's frame. -/
def rFP : ℕ := 3
/-- A body's result. -/
def rRes : ℕ := 4
/-- Scratch: the address a snippet computes. -/
def rT : ℕ := 5
/-- Scratch registers. -/
def rA : ℕ := 6
def rB : ℕ := 7
def rC : ℕ := 8
def rP : ℕ := 9
def rV : ℕ := 10
def rS : ℕ := 11
def rD : ℕ := 12
def rE : ℕ := 13
def rM : ℕ := 14
def rG : ℕ := 15
/-- The registers are the cells below it. -/
def regEnd : ℕ := 16

/-! ## Layout -/

/-- The memory map of a compiled program: the constant pool (cell `poolBase + n` holds `n`, for
`n < poolSize`), the records of the constructors without fields (cell `tagBase + k` holds `k`, for
`k < tagCount`), the static data (cell `jtBase + i` holds `jt i`, for `i < jtSize`: the records of
the program's literals, `litAddr v` the record of the literal `v`), the heap from `heapBase`; the
bounds on a call's arguments (`argCap`) and a closure's captured values (`capMax`); each function's
entry (its code address) and frame size, and the largest frame. -/
structure Layout where
  poolBase : ℕ
  poolSize : ℕ
  tagBase : ℕ
  tagCount : ℕ
  jtBase : ℕ
  jtSize : ℕ
  jt : ℕ → ℕ
  heapBase : ℕ
  argCap : ℕ
  capMax : ℕ
  maxFrame : ℕ
  entry : ℕ → ℕ
  frameSize : ℕ → ℕ
  litAddr : MachineValue → ℕ

/-! ## Operands and destinations -/

/-- Where the compiled code finds a value of the environment: a slot of the frame (its offset from
the frame pointer), or a constant. -/
inductive Operand where
  | slot (off : ℕ)
  | imm (n : ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Where a node's code writes its value: a slot of the frame, or `rRes` (a body's result). -/
inductive Dest where
  | slot (off : ℕ)
  | res
  deriving DecidableEq, Repr, Inhabited

/-- An operand's word in memory `m`, the frame at `fp`. -/
def Operand.read (m : ℕ → ℕ) (fp : ℕ) : Operand → ℕ
  | .slot off => m (fp + off)
  | .imm n => n

/-! ## Values in memory -/

mutual
/-- `w` represents `v`, reading only frozen cells (`D`): a number is itself; a constructor, an
array and a closure a pointer to their record. -/
inductive ValRep (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) : ℕ → MachineValue → Prop
  | nat (n : ℕ) : ValRep L D m n (.nat n)
  | ctor {p k : ℕ} {fs : List MachineValue} : D p → m p = k → FieldsRep L D m (p + 1) fs →
      ValRep L D m p (.constructor k fs)
  | array {p : ℕ} {xs : Array MachineValue} : D p → m p = xs.size →
      FieldsRep L D m (p + 1) xs.toList → ValRep L D m p (.array xs)
  | closure {p f : ℕ} {us : List MachineValue} : D p → D (p + 1) → m p = L.entry f →
      m (p + 1) = us.length → us.length ≤ L.capMax → FieldsRep L D m (p + 2) us →
      ValRep L D m p (.closure f us)

/-- The cells from `q` on represent the values, one each. -/
inductive FieldsRep (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) : ℕ → List MachineValue → Prop
  | nil (q : ℕ) : FieldsRep L D m q []
  | cons {q : ℕ} {v : MachineValue} {vs : List MachineValue} : D q → ValRep L D m (m q) v →
      FieldsRep L D m (q + 1) vs → FieldsRep L D m q (v :: vs)
end

/-- Frozen cells stay frozen with their values. -/
def Extends (D D' : ℕ → Prop) (m m' : ℕ → ℕ) : Prop := ∀ x, D x → D' x ∧ m' x = m x

/-- The operand `o` holds `v`: its slot frozen, its word representing `v`. -/
def OpOK (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) (fp : ℕ) (o : Operand) (v : MachineValue) :
    Prop :=
  (∀ off, o = .slot off → D (fp + off)) ∧ ValRep L D m (o.read m fp) v

/-- The compile-time environment `ops` holds the run-time environment `vals`. -/
def EnvOK (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) (fp : ℕ) (ops : List Operand)
    (vals : List MachineValue) : Prop :=
  ∀ (i : ℕ) v, vals[i]? = some v → ∃ o, ops[i]? = some o ∧ OpOK L D m fp o v

/-! ## Invariants -/

/-- The static cells: the pool, the tag records, the static data, frozen with their values. -/
def StaticOK (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) : Prop :=
  (∀ n, n < L.poolSize → D (L.poolBase + n) ∧ m (L.poolBase + n) = n) ∧
  (∀ k, k < L.tagCount → D (L.tagBase + k) ∧ m (L.tagBase + k) = k) ∧
  (∀ i, i < L.jtSize → D (L.jtBase + i) ∧ m (L.jtBase + i) = L.jt i)

/-- The global invariant: `rZero` and `rOne`, the static cells, no frozen register, nothing
frozen from the heap pointer on, the heap pointer within `[heapBase, Hmax]`. -/
structure Inv (L : Layout) (D : ℕ → Prop) (s : State) (Hmax : ℕ) : Prop where
  zero : s.m rZero = 0
  one : s.m rOne = 1
  static : StaticOK L D s.m
  noReg : ∀ x, D x → regEnd ≤ x
  fresh : ∀ x, s.m rHP ≤ x → ¬ D x
  hp : L.heapBase ≤ s.m rHP ∧ s.m rHP ≤ Hmax

/-- The current activation of `f` at `fp`: its frame allocated, its slots from `next` on not
written. -/
structure FrameInv (L : Layout) (D : ℕ → Prop) (s : State) (f fp next : ℕ) : Prop where
  fpReg : s.m rFP = fp
  inHeap : L.heapBase ≤ fp ∧ fp + L.frameSize f ≤ s.m rHP
  unwritten : ∀ j, next ≤ j → j < L.frameSize f → ¬ D (fp + j)

/-- A callee's frame at its entry, before its prologue allocates it: at `fp = m[rFP] = m[rHP]`, the
caller's frame pointer, the return address and the arguments' words (the cells written, not yet
frozen: they are at or above the heap pointer). -/
structure CallFrame (L : Layout) (D : ℕ → Prop) (s : State) (f : ℕ) (vs : List MachineValue)
    (callerFp ret : ℕ) : Prop where
  hpEq : s.m rHP = s.m rFP
  caller : s.m (s.m rFP) = callerFp
  retAddr : s.m (s.m rFP + 1) = ret
  args : ∀ (j : ℕ) v, vs[j]? = some v → ValRep L D s.m (s.m (s.m rFP + 2 + j)) v
  argsLen : vs.length ≤ L.argCap

/-- The destination is a slot not yet written, below the slot counter, or `rRes`. -/
def DestFree (D : ℕ → Prop) (fp next : ℕ) : Dest → Prop
  | .slot off => off < next ∧ ¬ D (fp + off)
  | .res => True

/-- The destination holds `v`: a slot frozen with a word representing it, or `rRes`'s word. -/
def DestHolds (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) (fp : ℕ) : Dest → MachineValue → Prop
  | .slot off, v => D (fp + off) ∧ ValRep L D m (m (fp + off)) v
  | .res, v => ValRep L D m (m rRes) v

/-- New frozen cells only in `[lo, hi)` of the frame, the destination, or at or above `h`. -/
def Footprint (D D' : ℕ → Prop) (fp lo hi : ℕ) (dest : Dest) (h : ℕ) : Prop :=
  ∀ x, D' x → ¬ D x → (fp + lo ≤ x ∧ x < fp + hi) ∨ (∃ o, dest = .slot o ∧ x = fp + o) ∨ h ≤ x

/-! ## Runs inside a program -/

/-- Steps inside the program. -/
inductive Steps (Q : Program) : State → State → Prop
  | refl (s : State) : Steps Q s s
  | step {s s' : State} {i : Instruction} : Q[s.pc]? = some i → Steps Q (i.step s) s' →
      Steps Q s s'

/-- The program holds `code` from `pc` on. -/
def CodeAt (Q : Program) (pc : ℕ) (code : List Instruction) : Prop :=
  ∀ i (h : i < code.length), Q[pc + i]? = some code[i]

/-! ## Prices -/

/-- The price factor at `a` limbs of address: the RAM's price of a node's code, its consumer's
reserve included, per unit of the compiler's machine's price (each construct's code is priced in
its lemma, `Ram/SimPrim.lean`, `Ram/SimData.lean`, `Ram/SimCall.lean`). -/
def priceFactor (a : ℕ) : ℕ := 20 * a + 16

/-- The reserve a node's code leaves for its consumer: one `fetch` and one `fwd`. -/
def reserve (a : ℕ) : ℕ := 4 * a

/-- The price of a body's prologue and epilogue, which its caller pays. -/
def bodyOverhead (a : ℕ) : ℕ := 4 * a + 1

/-- The machine's initial state on the input `l` (`Machine.outputWithin`'s). -/
def initState (l : List ℕ) : State := ⟨0, fun _ ↦ 0, l.length :: l, [], 0⟩

/-! ## Snippets -/

/-- `rT := m[X] + j`, through the pool cell holding `j`. -/
def addrI (L : Layout) (X j : ℕ) : List Instruction := [.op .add rT X (L.poolBase + j)]

/-- `m[R] :=` the operand's word. -/
def fetchI (L : Layout) (R : ℕ) : Operand → List Instruction
  | .slot o => addrI L rFP o ++ [.load R rT]
  | .imm n => [.const R n]

/-- The destination `:= m[R]`. -/
def putI (L : Layout) : Dest → ℕ → List Instruction
  | .slot o, R => addrI L rFP o ++ [.store rT R]
  | .res, R => [.const rT rRes, .store rT R]

/-- `m[m[X] + j] := m[R]`. -/
def fwdI (L : Layout) (X j R : ℕ) : List Instruction := addrI L X j ++ [.store rT R]

/-- Jump to `ℓ`. -/
def jmpI (ℓ : ℕ) : List Instruction := [.const rT ℓ, .jumpIf rOne rT]

/-- Jump to `ℓ` if `m[C] ≠ 0`. -/
def jnzI (C ℓ : ℕ) : List Instruction := [.const rT ℓ, .jumpIf C rT]

/-- `m[Dst] := m[Src]`, a register copy: a move is a `store`, priced by its address. -/
def copyI (Dst Src : ℕ) : List Instruction := [.const rT Dst, .store rT Src]

/-! ## The terms of a program -/

/-- A term's immediate subterms. -/
def Term.children : Term → List Term
  | .position _ | .literal _ => []
  | .primitive _ ts | .constructor _ ts | .call _ ts | .closure _ ts => ts
  | .field _ t => [t]
  | .case t alts _ => t :: alts
  | .letIn t b => [t, b]
  | .applyClosure t ts => t :: ts

/-- `t` is `u` or occurs in it. -/
inductive Occurs (t : Term) : Term → Prop
  | refl : Occurs t t
  | child {u w : Term} : w ∈ Term.children u → Occurs t w → Occurs t u

/-- `t` occurs in a body of `P`: the terms the simulation follows, whose literals, arities and
argument counts the layout of `P` covers. -/
def InProgram (P : MachineProgram) (t : Term) : Prop :=
  ∃ (f : ℕ) (b : Term), P[f]? = some b ∧ Occurs t b

end

end LeanVM.Ram
