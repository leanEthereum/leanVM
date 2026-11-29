module

public import LeanVM.Ram.Steps
public import LeanVM.Ram.Price

/-!
# The compiler to the RAM

`compile P`: the prelude, the epilogue, then each function's body at its entry (`layoutOf P`, the
memory map of `Ram/Defs.lean`). A body is its prologue (`rHP := fp + frameSize f`, the frame
allocated), its term's code into `rRes` (`compileTerm`), its return.

**Code per construct.** A node's children that are not leaves are compiled first, in order, each
into a fresh slot; then the node's own code reads its children's operands (`fetchI`: a slot's
`load` at `fp + off`, a constant's `const`) and writes its value to its destination (`putI`).
* a primitive: its operands into `rA`, `rB`, `rG`, then one `op` (`bitwiseOr`, `modulo`: three;
  `equal`, `lessThan`: the comparison plus `tagBase`, a boolean's record), or for the arrays a
  header and pointer loops (`copyLoopI`) writing a new record at `rHP` (`primBodyI`), or for
  the dictionary a `load` or `store` at `(k + 1) <<< 64A`, above the heap (`Ram/Runs.lean`);
* a constructor with fields, a closure: their record at `rHP` (`ctorI`, `closureI`), which then
  moves past it;
* `field i`: a `load` at the record's pointer plus `1 + i`;
* `letIn t b`: `t` into a slot (or its own operand), `b` with it in front of the environment;
* `case t alts ars`: the record's tag into `rG`; one alternative falls through, two branch on the
  tag, three or more jump through a trampoline, `rT := pcD + 4 + 2·tag` then the jump to
  alternative `k` at `pcD + 4 + 2k` (`dispatchI`; the additions on code addresses cost one limb, as
  `RamSupported` bounds the code below `2^64`); alternative `k` copies its `ars[k]` fields to fresh
  slots (`fieldsI`), runs its body into the `case`'s destination and jumps to the end.

**Calls** (`callI`, `applyI`). The caller writes the arguments to `rHP + 2 + j`, the callee's frame,
then `m[rHP] := rFP`, `m[rHP + 1] :=` the return address, `rFP := rHP`, and jumps to the entry;
the callee's prologue allocates the frame, its return jumps to `m[fp + 1]` with `rFP := m[fp]`;
the caller copies `rRes` to its destination. A closure application first copies the captured
values to the callee's frame, then the arguments after them, and jumps to the record's entry.

**Slots and lengths.** A non-leaf node gets slot `next`, its own slots from `next + 1`, the
alternatives of a `case` consecutive ranges (`slotsTerm`, `compileTerm_snd`), so function `f`'s
frame is `2 + argCap + slotsTerm b` cells. A term's code length depends only on which of its
environment's operands are slots (`lenTerm`, `length_compileTerm`), so the labels (a `case`'s end,
a call's return) and the entries are computed without building code.

**Literals.** A literal is an operand (`litWord`): a number, a tag record, or the address of its
records in the static data (`litData`, `litEnc`: every literal of `P` but numbers and constructors
without fields, in order, each child's records after its parent's). `RamSupported P` asks that no
literal hold a closure.

**Prelude and epilogue.** The prelude writes `rOne`, the pool, the tag records and the static data
(one `const` each), reads the input (its length, then its numbers) into an array at `heapBase`
(`readInputI`), and calls function `0` on it, returning to the epilogue. The epilogue walks the
list at `rRes` (cons records, `nil` the tag record `tagBase`) and outputs each number, then jumps
past the program's end, where the run stops.

**Prices** (`ramPrice`): a run of function `0` at price `c` on the compiler's machine, an input of
`n` numbers and an output of `o`, at `a` limbs of address, costs at most
`(20a + 16)(c + 1) + (3a + 5)n + (5a + 5)o + preludePrice`, and its heap stays below
`heapBound P n c` (`Ram/Bridge.lean`).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Program statistics -/

mutual
/-- The largest `g u` over the subterms `u` of a term, itself included. -/
def termMax (g : Term → ℕ) : Term → ℕ
  | .position i => g (.position i)
  | .literal v => g (.literal v)
  | .primitive o ts => max (g (.primitive o ts)) (termsMax g ts)
  | .constructor k ts => max (g (.constructor k ts)) (termsMax g ts)
  | .field i t => max (g (.field i t)) (termMax g t)
  | .case t alts ars => max (g (.case t alts ars)) (max (termMax g t) (termsMax g alts))
  | .letIn t b => max (g (.letIn t b)) (max (termMax g t) (termMax g b))
  | .call f ts => max (g (.call f ts)) (termsMax g ts)
  | .closure f ts => max (g (.closure f ts)) (termsMax g ts)
  | .applyClosure t ts => max (g (.applyClosure t ts)) (max (termMax g t) (termsMax g ts))

/-- The largest `termMax g` over the terms. -/
def termsMax (g : Term → ℕ) : List Term → ℕ
  | [] => 0
  | t :: ts => max (termMax g t) (termsMax g ts)
end

/-- A call's argument count. -/
def callWidth : Term → ℕ
  | .call _ ts => ts.length
  | _ => 0

/-- A closure application's argument count. -/
def applyWidth : Term → ℕ
  | .applyClosure _ ts => ts.length
  | _ => 0

/-- A closure's captured count. -/
def closureWidth : Term → ℕ
  | .closure _ ts => ts.length
  | _ => 0

/-- The record offsets a node's code reads or writes past `1`: a constructor's fields, a closure's
captured values, a field's index, a `case`'s arities. -/
def recordWidth : Term → ℕ
  | .constructor _ ts | .closure _ ts => ts.length
  | .field i _ => i + 1
  | .case _ _ ars => ars.foldr max 0
  | _ => 0

/-- The tag of a constructor without fields. -/
def emptyTag : Term → ℕ
  | .literal (.constructor k []) | .constructor k [] => k
  | _ => 0

/-! ## Literals

A literal's records sit in the static data, which the prelude writes: a constructor's `k, fields…`,
an array's `size, entries…`, each field a number or the address of its own records, placed after. -/

mutual
/-- No closure in the value. -/
def closureFree : MachineValue → Bool
  | .nat _ => true
  | .constructor _ fs => closureFreeList fs
  | .array ⟨xs⟩ => closureFreeList xs
  | .closure _ _ => false

/-- No closure in the values. -/
def closureFreeList : List MachineValue → Bool
  | [] => true
  | v :: vs => closureFree v && closureFreeList vs
end

mutual
/-- Structural equality of values. -/
def valEq : MachineValue → MachineValue → Bool
  | .nat a, .nat b => a == b
  | .constructor k fs, .constructor k' fs' => k == k' && valsEq fs fs'
  | .array ⟨xs⟩, .array ⟨ys⟩ => valsEq xs ys
  | .closure f us, .closure g vs => f == g && valsEq us vs
  | _, _ => false

/-- Structural equality of lists of values. -/
def valsEq : List MachineValue → List MachineValue → Bool
  | [], [] => true
  | v :: vs, w :: ws => valEq v w && valsEq vs ws
  | _, _ => false
end

/-- A literal with records: neither a number nor a constructor without fields. -/
def isDataLit : MachineValue → Bool
  | .nat _ | .constructor _ [] => false
  | _ => true

mutual
/-- The cells of a value's records. -/
def litCells : MachineValue → ℕ
  | .nat _ | .closure _ _ => 0
  | .constructor _ fs => 1 + fs.length + litCellsList fs
  | .array ⟨xs⟩ => 1 + xs.length + litCellsList xs

/-- The cells of values' records. -/
def litCellsList : List MachineValue → ℕ
  | [] => 0
  | v :: vs => litCells v + litCellsList vs
end

mutual
/-- A value's word, its records placed from `p`, and those records' cells. -/
def litEnc (p : ℕ) : MachineValue → ℕ × List ℕ
  | .nat n => (n, [])
  | .constructor k fs =>
    let r := litEncList (p + 1 + fs.length) fs
    (p, k :: (r.1 ++ r.2))
  | .array ⟨xs⟩ =>
    let r := litEncList (p + 1 + xs.length) xs
    (p, xs.length :: (r.1 ++ r.2))
  | .closure _ _ => (0, [])

/-- Values' words, their records placed from `q` one after the other, and those cells. -/
def litEncList (q : ℕ) : List MachineValue → List ℕ × List ℕ
  | [] => ([], [])
  | v :: vs =>
    let r := litEnc q v
    let s := litEncList (q + litCells v) vs
    (r.1 :: s.1, r.2 ++ s.2)
end

mutual
/-- The literals with records of a term, in order. -/
def termLits : Term → List MachineValue
  | .position _ => []
  | .literal v => if isDataLit v then [v] else []
  | .primitive _ ts | .constructor _ ts | .call _ ts | .closure _ ts => termsLits ts
  | .field _ t => termLits t
  | .case t alts _ => termLits t ++ termsLits alts
  | .letIn t b => termLits t ++ termLits b
  | .applyClosure t ts => termLits t ++ termsLits ts

/-- The literals with records of terms, in order. -/
def termsLits : List Term → List MachineValue
  | [] => []
  | t :: ts => termLits t ++ termsLits ts
end

/-- The static data: the literals' records, placed from `base` one after the other. -/
def litData (base : ℕ) : List MachineValue → List ℕ
  | [] => []
  | v :: vs => (litEnc base v).2 ++ litData (base + litCells v) vs

/-- The records of the first of the literals equal to `v`, placed from `base` (`0` if none). -/
def litAddrIn (v : MachineValue) (base : ℕ) : List MachineValue → ℕ
  | [] => 0
  | w :: ws => if valEq w v then base else litAddrIn v (base + litCells w) ws

/-- `1` on a literal the compilation does not cover: one holding a closure. -/
def badLiteral : Term → ℕ
  | .literal v => if closureFree v then 0 else 1
  | _ => 0

/-! ## Operands -/

/-- A position, a literal, a constructor without fields: a term whose value is an operand, with
no code. -/
def isLeaf : Term → Bool
  | .position _ | .literal _ | .constructor _ [] => true
  | _ => false

/-- A literal's word: a number, a tag record, its records in the static data. -/
def litWord (L : Layout) : MachineValue → ℕ
  | .nat n => n
  | .constructor k [] => L.tagBase + k
  | v => L.litAddr v

/-- A leaf's operand: the environment's, a literal's word, a tag record. -/
def leafOp (L : Layout) (ops : List Operand) : Term → Operand
  | .position i => ops.getD i (.imm 0)
  | .literal v => .imm (litWord L v)
  | .constructor k [] => .imm (L.tagBase + k)
  | _ => .imm 0

/-- The operand of a term that needs no code: a position, a number, a constructor without fields. -/
def operand? (L : Layout) (ops : List Operand) (t : Term) : Option Operand :=
  if isLeaf t then some (leafOp L ops t) else none

/-- A child's code, operand and slot counter: none, its own operand and `next` for a leaf; else
`r`, its code into the slot `next`, and that slot. -/
def subOf (o? : Option Operand) (next : ℕ) (r : List Instruction × ℕ) :
    List Instruction × Operand × ℕ :=
  match o? with
  | some o => ([], o, next)
  | none => (r.1, .slot next, r.2)

/-- A function's arguments' operands: slots `2` to `2 + argCap - 1`. -/
def argOps (L : Layout) : List Operand := (List.range L.argCap).map fun j ↦ .slot (2 + j)

/-- A `case` alternative's fields' operands: slots `s` to `s + n - 1`. -/
def fieldOps (s n : ℕ) : List Operand := (List.range n).map fun j ↦ .slot (s + j)

/-! ## Slots -/

mutual
/-- The fresh slots a term's code takes. -/
def slotsTerm : Term → ℕ
  | .position _ | .literal _ => 0
  | .primitive _ ts | .constructor _ ts | .call _ ts | .closure _ ts => slotsArgs ts
  | .field _ t => if isLeaf t then 0 else slotsTerm t + 1
  | .case t alts ars => (if isLeaf t then 0 else slotsTerm t + 1) + slotsAlts ars alts
  | .letIn t b => (if isLeaf t then 0 else slotsTerm t + 1) + slotsTerm b
  | .applyClosure t ts => (if isLeaf t then 0 else slotsTerm t + 1) + slotsArgs ts

/-- The fresh slots of arguments: each non-leaf's own and its code's. -/
def slotsArgs : List Term → ℕ
  | [] => 0
  | t :: ts => (if isLeaf t then 0 else slotsTerm t + 1) + slotsArgs ts

/-- The fresh slots of `case` alternatives: each one's fields and its body's. -/
def slotsAlts : List ℕ → List Term → ℕ
  | _, [] => 0
  | ars, a :: as => ars.headD 0 + slotsTerm a + slotsAlts ars.tail as
end

/-- The largest `slotsTerm` of the bodies. -/
def slotsMax : List Term → ℕ
  | [] => 0
  | b :: bs => max (slotsTerm b) (slotsMax bs)

/-! ## Code lengths

A code length depends on the environment only through which operands are slots (`ks`). -/

/-- The length of `fetchI` of an operand: `2` for a slot, `1` for a constant. -/
def flOf (slot : Bool) : ℕ := if slot then 2 else 1

/-- Whether an operand is a slot. -/
def Operand.isSlot : Operand → Bool
  | .slot _ => true
  | .imm _ => false

/-- Whether a leaf's operand is a slot. -/
def leafSlot (ks : List Bool) : Term → Bool
  | .position i => ks.getD i false
  | _ => false

/-- Whether a child's operand is a slot: a leaf's own, else its fresh slot. -/
def subSlot (ks : List Bool) (t : Term) : Bool := if isLeaf t then leafSlot ks t else true

/-- The length of `fetchAllI` (the first three operands fetched). -/
def fetchAllLen : List Bool → ℕ
  | [] => 0
  | [a] => flOf a
  | [a, b] => flOf a + flOf b
  | a :: b :: c :: _ => flOf a + flOf b + flOf c

/-- The length of `fwdArgs`. -/
def fwdLen : List Bool → ℕ
  | [] => 0
  | b :: bs => flOf b + 2 + fwdLen bs

/-- The length of a `case`'s dispatch on `n` alternatives. -/
def dispatchLen : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 2
  | n + 3 => 2 * (n + 3) + 4

/-- The length of a primitive's own code after its operands' fetches. -/
def primBodyLen : PrimitiveOperation → ℕ
  | .bitwiseAnd | .bitwiseXor | .shiftLeft | .shiftRight | .add | .truncatedSubtract
  | .multiply | .divide | .carrylessMultiply | .arraySize => 3
  | .bitwiseOr | .modulo | .lessThan => 5
  | .equal | .dictGet | .dictSet => 6
  | .arrayGet | .arrayReplicate => 13
  | .arraySet => 40
  | .arrayPush | .arrayOfList | .arrayToList => 20
  | .arrayAppend => 30
  | .arrayExtract => 27

mutual
/-- The length of a term's code (`length_compileTerm`). -/
def lenTerm (ks : List Bool) : Term → ℕ
  | .position i => flOf (ks.getD i false) + 2
  | .literal _ => 3
  | .constructor _ [] => 3
  | .constructor _ (t :: ts) =>
    lenArgs ks (t :: ts) + fwdLen ((t :: ts).map (subSlot ks)) + 5
  | .primitive o ts => lenArgs ks ts + fetchAllLen (ts.map (subSlot ks)) + primBodyLen o
  | .field _ t => (if isLeaf t then 0 else lenTerm ks t) + flOf (subSlot ks t) + 4
  | .case t alts ars =>
    (if isLeaf t then 0 else lenTerm ks t) + flOf (subSlot ks t) + 1 + dispatchLen alts.length +
      lenAlts ks ars alts
  | .letIn t b => (if isLeaf t then 0 else lenTerm ks t) + lenTerm (subSlot ks t :: ks) b
  | .call _ ts => lenArgs ks ts + fwdLen (ts.map (subSlot ks)) + 9
  | .closure _ ts => lenArgs ks ts + fwdLen (ts.map (subSlot ks)) + 8
  | .applyClosure t ts =>
    (if isLeaf t then 0 else lenTerm ks t) + lenArgs ks ts + flOf (subSlot ks t) +
      fwdLen (ts.map (subSlot ks)) + 23

/-- The length of arguments' code. -/
def lenArgs (ks : List Bool) : List Term → ℕ
  | [] => 0
  | t :: ts => (if isLeaf t then 0 else lenTerm ks t) + lenArgs ks ts

/-- The length of `case` alternatives' code: fields, body, the jump to the end. -/
def lenAlts (ks : List Bool) : List ℕ → List Term → ℕ
  | _, [] => 0
  | ars, a :: as =>
    4 * ars.headD 0 + lenTerm (List.replicate (ars.headD 0) true ++ ks) a + 2 +
      lenAlts ks ars.tail as
end

/-! ## Code per construct -/

/-- A leaf into a destination: `fetch; put`. -/
def leafI (L : Layout) (o : Operand) (dest : Dest) : List Instruction :=
  fetchI L rV o ++ putI L dest rV

/-- The first three operands into `rA`, `rB`, `rG`. -/
def fetchAllI (L : Layout) : List Operand → List Instruction
  | [] => []
  | [a] => fetchI L rA a
  | [a, b] => fetchI L rA a ++ fetchI L rB b
  | a :: b :: c :: _ => fetchI L rA a ++ fetchI L rB b ++ fetchI L rG c

/-- Each operand `j` to `m[X] + j0 + j` (through `rV`). -/
def fwdArgs (L : Layout) (X : ℕ) : ℕ → List Operand → List Instruction
  | _, [] => []
  | j, o :: os => fetchI L rV o ++ fwdI L X j rV ++ fwdArgs L X (j + 1) os

/-- At `p`: copy the cells `[m[S], m[E])` to `[m[D], …)`, both pointers advanced (`rV`, `rC`). -/
def copyLoopI (p S E D : ℕ) : List Instruction :=
  jmpI (p + 6) ++ [.load rV S, .store D rV, .op .add S S rOne, .op .add D D rOne,
    .op .lessThan rC S E] ++ jnzI rC (p + 2)

/-- A binary operation's code. -/
def binI (L : Layout) (o : Op) (dest : Dest) : List Instruction :=
  [.op o rV rA rB] ++ putI L dest rV

/-- A primitive's own code at `p`, its operands in `rA`, `rB`, `rG`; arrays are allocated at
`rHP`. -/
def primBodyI (L : Layout) (o : PrimitiveOperation) (p : ℕ) (dest : Dest) : List Instruction :=
  match o with
  | .bitwiseAnd => binI L .and dest
  | .bitwiseXor => binI L .xor dest
  | .shiftLeft => binI L .shiftLeft dest
  | .shiftRight => binI L .shiftRight dest
  | .add => binI L .add dest
  | .truncatedSubtract => binI L .sub dest
  | .multiply => binI L .mul dest
  | .divide => binI L .div dest
  | .carrylessMultiply => binI L .carrylessMultiply dest
  | .bitwiseOr => [.op .xor rV rA rB, .op .and rC rA rB, .op .xor rV rV rC] ++ putI L dest rV
  | .modulo => [.op .div rV rA rB, .op .mul rV rB rV, .op .sub rV rA rV] ++ putI L dest rV
  | .equal =>
    [.op .xor rV rA rB, .op .lessThan rV rV rOne, .const rC L.tagBase, .op .add rV rV rC] ++
      putI L dest rV
  | .lessThan => [.op .lessThan rV rA rB, .const rC L.tagBase, .op .add rV rV rC] ++ putI L dest rV
  | .arraySize => [.load rV rA] ++ putI L dest rV
  | .arrayGet =>
    [.load rS rA, .op .lessThan rC rB rS] ++ jnzI rC (p + 8) ++ copyI rV rG ++ jmpI (p + 11) ++
      [.op .add rT rA rB, .op .add rT rT rOne, .load rV rT] ++ putI L dest rV
  | .arraySet =>
    [.load rM rA, .store rHP rM, .op .add rS rA rOne, .op .add rD rHP rOne,
      .op .lessThan rC rB rM] ++ jnzI rC (p + 8) ++
    [.op .add rB rM rZero, .op .add rE rS rB] ++ copyLoopI (p + 9) rS rE rD ++
    [.op .lessThan rC rB rM] ++ jnzI rC (p + 23) ++ jmpI (p + 37) ++
    [.store rD rG, .op .add rD rD rOne, .op .add rS rS rOne, .op .add rE rA rM,
      .op .add rE rE rOne] ++ copyLoopI (p + 28) rS rE rD ++
    putI L dest rHP ++ [.op .add rHP rD rZero]
  | .arrayPush =>
    [.load rM rA, .op .add rV rM rOne, .store rHP rV, .op .add rS rA rOne, .op .add rE rS rM,
      .op .add rD rHP rOne] ++ copyLoopI (p + 6) rS rE rD ++
    [.store rD rB, .op .add rD rD rOne] ++ putI L dest rHP ++ [.op .add rHP rD rZero]
  | .arrayAppend =>
    [.load rM rA, .load rG rB, .op .add rV rM rG, .store rHP rV, .op .add rD rHP rOne,
      .op .add rS rA rOne, .op .add rE rS rM] ++ copyLoopI (p + 7) rS rE rD ++
    [.op .add rS rB rOne, .op .add rE rS rG] ++ copyLoopI (p + 18) rS rE rD ++
    putI L dest rHP ++ [.op .add rHP rD rZero]
  | .arrayExtract =>
    [.load rM rA, .op .lessThan rC rG rM] ++ jnzI rC (p + 5) ++
    [.op .add rG rM rZero, .op .lessThan rC rB rG] ++ jnzI rC (p + 9) ++
    [.op .add rB rG rZero, .op .sub rV rG rB, .store rHP rV, .op .add rS rA rOne,
      .op .add rE rS rG, .op .add rS rS rB, .op .add rD rHP rOne] ++
    copyLoopI (p + 15) rS rE rD ++ putI L dest rHP ++ [.op .add rHP rD rZero]
  | .arrayReplicate =>
    [.store rHP rA, .op .add rD rHP rOne, .op .add rE rD rA] ++ jmpI (p + 7) ++
    [.store rD rB, .op .add rD rD rOne, .op .lessThan rC rD rE] ++ jnzI rC (p + 5) ++
    putI L dest rHP ++ [.op .add rHP rE rZero]
  | .arrayOfList =>
    [.op .add rD rHP rOne, .load rC rA] ++ jnzI rC (p + 6) ++ jmpI (p + 14) ++
    addrI L rA 1 ++ [.load rV rT, .store rD rV, .op .add rD rD rOne] ++ addrI L rA 2 ++
    [.load rA rT] ++ jmpI (p + 1) ++
    [.op .sub rV rD rHP, .op .sub rV rV rOne, .store rHP rV] ++ putI L dest rHP ++
    [.op .add rHP rD rZero]
  | .arrayToList =>
    [.const rP L.tagBase, .op .add rB rA rOne, .load rM rA, .op .add rS rB rM] ++
    jmpI (p + 15) ++ [.op .sub rS rS rOne, .load rV rS, .store rHP rOne] ++
    fwdI L rHP 1 rV ++ fwdI L rHP 2 rP ++
    [.op .add rP rHP rZero, .op .add rHP rHP (L.poolBase + 3), .op .lessThan rC rB rS] ++
    jnzI rC (p + 6) ++ putI L dest rP
  | .dictGet =>
    [.op .add rT rA rOne, .const rC (64 * A), .op .shiftLeft rT rT rC, .load rV rT] ++ putI L dest rV
  | .dictSet =>
    [.op .add rT rA rOne, .const rC (64 * A), .op .shiftLeft rT rT rC, .store rT rB] ++
      putI L dest rZero

/-- A primitive's own code at `p`: its operands fetched, then its body. -/
def primI (L : Layout) (o : PrimitiveOperation) (os : List Operand) (p : ℕ) (dest : Dest) :
    List Instruction :=
  fetchAllI L os ++ primBodyI L o (p + (fetchAllI L os).length) dest

/-- A constructor's own code: its record `k, fields…` at `rHP`, which then moves past it. -/
def ctorI (L : Layout) (k : ℕ) (os : List Operand) (dest : Dest) : List Instruction :=
  [.const rV k, .store rHP rV] ++ fwdArgs L rHP 1 os ++ putI L dest rHP ++
    [.op .add rHP rHP (L.poolBase + (os.length + 1))]

/-- A closure's own code: its record `entry f, m, captured…` at `rHP`. -/
def closureI (L : Layout) (f : ℕ) (os : List Operand) (dest : Dest) : List Instruction :=
  [.const rV (L.entry f), .store rHP rV, .const rV os.length] ++ fwdI L rHP 1 rV ++
    fwdArgs L rHP 2 os ++ putI L dest rHP ++ [.op .add rHP rHP (L.poolBase + (os.length + 2))]

/-- A field's own code. -/
def fieldI (L : Layout) (i : ℕ) (o : Operand) (dest : Dest) : List Instruction :=
  fetchI L rP o ++ addrI L rP (1 + i) ++ [.load rV rT] ++ putI L dest rV

/-- A call's sequence before the jump, the callee's frame at `rHP`: the caller's frame pointer,
the return address `ret`, then `rFP := rHP`. -/
def callCoreI (L : Layout) (ret : ℕ) : List Instruction :=
  [.store rHP rFP] ++ addrI L rHP 1 ++ [.const rV ret, .store rT rV, .op .add rFP rHP rZero]

/-- A call's own code at `p`: the arguments into the callee's frame, the call, the result. -/
def callI (L : Layout) (f : ℕ) (os : List Operand) (p : ℕ) (dest : Dest) : List Instruction :=
  let F := (fwdArgs L rHP 2 os).length
  fwdArgs L rHP 2 os ++ callCoreI L (p + F + 7) ++ jmpI (L.entry f) ++ putI L dest rRes

/-- A closure application's own code at `p`, the closure's operand `og`: entry into `rA`, the
captured values copied to the callee's frame, then the arguments, the call. -/
def applyI (L : Layout) (og : Operand) (os : List Operand) (p : ℕ) (dest : Dest) :
    List Instruction :=
  let g := (fetchI L rG og).length
  let F := (fwdArgs L rD 0 os).length
  fetchI L rG og ++ [.load rA rG] ++ addrI L rG 1 ++
    [.load rM rT, .op .add rS rT rOne, .op .add rE rS rM, .op .add rD rHP (L.poolBase + 2)] ++
    copyLoopI (p + g + 6) rS rE rD ++ fwdArgs L rD 0 os ++ callCoreI L (p + g + F + 21) ++
    [.jumpIf rOne rA] ++ putI L dest rRes

/-- A `case` alternative's first `n` fields from the record at `rP` into slots `s, s + 1, …`. -/
def fieldsI (L : Layout) (s : ℕ) : ℕ → List Instruction
  | 0 => []
  | n + 1 => fieldsI L s n ++ (addrI L rP (1 + n) ++ [.load rV rT] ++ putI L (.slot (s + n)) rV)

/-- A `case`'s dispatch at `p` on the tag in `rG`, to the alternatives at `starts`. -/
def dispatchI (p : ℕ) : List ℕ → List Instruction
  | [] | [_] => []
  | [_, l1] => jnzI rG l1
  | l0 :: l1 :: l2 :: ls =>
    [.const rT (p + 4), .op .add rT rT rG, .op .add rT rT rG, .jumpIf rOne rT] ++
      (l0 :: l1 :: l2 :: ls).flatMap jmpI

mutual
/-- `t`'s code at `pc`, its value written to `dest`; its fresh slots from `next`; the slot counter
after. -/
def compileTerm (L : Layout) (ops : List Operand) (next pc : ℕ) (dest : Dest) :
    Term → List Instruction × ℕ
  | .position i => (leafI L (leafOp L ops (.position i)) dest, next)
  | .literal v => (leafI L (leafOp L ops (.literal v)) dest, next)
  | .constructor k [] => (leafI L (leafOp L ops (.constructor k [])) dest, next)
  | .constructor k (t :: ts) =>
    let r := compileArgs L ops next pc (t :: ts)
    (r.1 ++ ctorI L k r.2.1 dest, r.2.2)
  | .primitive o ts =>
    let r := compileArgs L ops next pc ts
    (r.1 ++ primI L o r.2.1 (pc + r.1.length) dest, r.2.2)
  | .field i t =>
    let r := subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t)
    (r.1 ++ fieldI L i r.2.1 dest, r.2.2)
  | .case t alts ars =>
    let r := subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t)
    let pcD := pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length
    let pcA := pcD + dispatchLen alts.length
    let a := compileAlts L ops r.2.2 pcA (pcA + lenAlts (ops.map Operand.isSlot) ars alts) dest
      ars alts
    (r.1 ++ (fetchI L rP r.2.1 ++ [.load rG rP]) ++ dispatchI pcD a.2.1 ++ a.1, a.2.2)
  | .letIn t b =>
    let r := subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t)
    let s := compileTerm L (r.2.1 :: ops) r.2.2 (pc + r.1.length) dest b
    (r.1 ++ s.1, s.2)
  | .call f ts =>
    let r := compileArgs L ops next pc ts
    (r.1 ++ callI L f r.2.1 (pc + r.1.length) dest, r.2.2)
  | .closure f ts =>
    let r := compileArgs L ops next pc ts
    (r.1 ++ closureI L f r.2.1 dest, r.2.2)
  | .applyClosure t ts =>
    let r := subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t)
    let s := compileArgs L ops r.2.2 (pc + r.1.length) ts
    (r.1 ++ s.1 ++ applyI L r.2.1 s.2.1 (pc + r.1.length + s.1.length) dest, s.2.2)

/-- The terms' code at `pc`, each value in its operand (a fresh slot, or the term's own operand);
the operands, the slot counter after. -/
def compileArgs (L : Layout) (ops : List Operand) (next pc : ℕ) :
    List Term → List Instruction × List Operand × ℕ
  | [] => ([], [], next)
  | t :: ts =>
    let r := subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t)
    let s := compileArgs L ops r.2.2 (pc + r.1.length) ts
    (r.1 ++ s.1, r.2.1 :: s.2.1, s.2.2)

/-- `case` alternatives' code at `pc`, each its fields into fresh slots, its body into `dest`,
the jump to `endPc`; their start addresses, the slot counter after. -/
def compileAlts (L : Layout) (ops : List Operand) (next pc endPc : ℕ) (dest : Dest) :
    List ℕ → List Term → List Instruction × List ℕ × ℕ
  | _, [] => ([], [], next)
  | ars, a :: as =>
    let n := ars.headD 0
    let b := compileTerm L (fieldOps next n ++ ops) (next + n) (pc + 4 * n) dest a
    let code := fieldsI L next n ++ b.1 ++ jmpI endPc
    let s := compileAlts L ops b.2 (pc + code.length) endPc dest ars.tail as
    (code ++ s.1, pc :: s.2.1, s.2.2)
end

/-- A child's code, operand and slot counter (`subOf`). -/
abbrev subTerm (L : Layout) (ops : List Operand) (next pc : ℕ) (t : Term) :
    List Instruction × Operand × ℕ :=
  subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t)

/-! ## Bodies, prelude, epilogue, program -/

/-- A body's prologue: its frame allocated. -/
def prologueI (L : Layout) (f : ℕ) : List Instruction :=
  [.op .add rHP rFP (L.poolBase + L.frameSize f)]

/-- A body's return: to `m[fp + 1]`, the caller's frame pointer `m[fp]` back. -/
def returnI (L : Layout) : List Instruction :=
  addrI L rFP 1 ++ [.load rT rT, .load rFP rFP, .jumpIf rOne rT]

/-- Function `f`'s code at `pc`: prologue, body into `rRes`, return. -/
def compileBody (L : Layout) (f pc : ℕ) (b : Term) : List Instruction :=
  prologueI L f ++ (compileTerm L (argOps L) (2 + L.argCap) (pc + 1) .res b).1 ++ returnI L

/-- The length of a body's code, `argCap` arguments. -/
def bodyLen (argCap : ℕ) (b : Term) : ℕ := 1 + lenTerm (List.replicate argCap true) b + 4

/-- The input read at `p`: its length `n` at `heapBase`, its numbers after; `rHP` past them. -/
def readInputI (L : Layout) (p : ℕ) : List Instruction :=
  [.const rHP L.heapBase, .input rV, .store rHP rV, .op .add rD rHP rOne, .op .add rC rD rV,
    .op .lessThan rS rD rC] ++ jnzI rS (p + 10) ++ jmpI (p + 15) ++
  [.input rV, .store rD rV, .op .add rD rD rOne] ++ jmpI (p + 5) ++ [.op .add rHP rC rZero]

/-- The length of the prelude. -/
def preludeLen (L : Layout) : ℕ := L.poolSize + L.tagCount + L.jtSize + 27

/-- The length of the epilogue. -/
def epilogueLen : ℕ := 14

/-- The cells `cs` written from `base`. -/
def dataI : ℕ → List ℕ → List Instruction
  | _, [] => []
  | base, c :: cs => .const base c :: dataI (base + 1) cs

/-- The prelude: `rOne`, the pool, the tag records, the static data (`P`'s literals), the input as
an array at `heapBase`, the call of function `0` on it, returning to the epilogue. -/
def preludeCode (L : Layout) (P : MachineProgram) : List Instruction :=
  let p := L.poolSize + L.tagCount + L.jtSize + 1
  [.const rOne 1] ++ (List.range L.poolSize).map (fun n ↦ .const (L.poolBase + n) n) ++
    (List.range L.tagCount).map (fun k ↦ .const (L.tagBase + k) k) ++
    dataI L.jtBase (litData L.jtBase (termsLits P.toList)) ++ readInputI L p ++
    [.const rV L.heapBase] ++ fwdI L rHP 2 rV ++ callCoreI L (p + 26) ++ jmpI (L.entry 0)

/-- The epilogue at `pc`, `endPc` the end of the program: the list at `rRes` written out. -/
def epilogueCode (L : Layout) (pc endPc : ℕ) : List Instruction :=
  copyI rP rRes ++ [.load rG rP] ++ jnzI rG (pc + 7) ++ jmpI endPc ++
    addrI L rP 1 ++ [.load rV rT, .output rV] ++ addrI L rP 2 ++ [.load rP rT] ++ jmpI (pc + 2)

/-- The layout of `P`'s compilation. -/
def layoutOf (P : MachineProgram) : Layout :=
  let bs := P.toList
  let capMax := termsMax closureWidth bs
  let argCap := max 1 (max (termsMax callWidth bs) (capMax + termsMax applyWidth bs))
  let maxFrame := 2 + argCap + slotsMax bs
  let poolSize := maxFrame + termsMax recordWidth bs + 3
  let tagCount := 2 + termsMax emptyTag bs
  let jtBase := regEnd + poolSize + tagCount
  let lits := termsLits bs
  let jtSize := (lits.map litCells).sum
  { poolBase := regEnd
    poolSize := poolSize
    tagBase := regEnd + poolSize
    tagCount := tagCount
    jtBase := jtBase
    jtSize := jtSize
    jt := fun i ↦ (litData jtBase lits).getD i 0
    heapBase := jtBase + jtSize
    argCap := argCap
    capMax := capMax
    maxFrame := maxFrame
    entry := fun f ↦
      poolSize + tagCount + jtSize + 27 + epilogueLen + ((bs.map (bodyLen argCap)).take f).sum
    frameSize := fun f ↦ 2 + argCap + ((bs[f]?).map slotsTerm).getD 0
    litAddr := fun v ↦ litAddrIn v jtBase lits }

/-- The bodies' code from function `f` on, each at its entry. -/
def bodiesCode (L : Layout) : ℕ → List Term → List Instruction
  | _, [] => []
  | f, b :: bs => compileBody L f (L.entry f) b ++ bodiesCode L (f + 1) bs

/-- The length of `compile P`, from the code lengths. -/
def compileLength (P : MachineProgram) : ℕ :=
  preludeLen (layoutOf P) + epilogueLen + (P.toList.map (bodyLen (layoutOf P).argCap)).sum

/-- **The compiled program.** -/
def compile (P : MachineProgram) : Program :=
  let L := layoutOf P
  preludeCode L P ++ epilogueCode L (preludeLen L) (compileLength P) ++ bodiesCode L 0 P.toList

/-- The compilation covers `P`: its literals hold no closure, and its code is shorter than
`2^64`. -/
def RamSupported (P : MachineProgram) : Bool :=
  termsMax badLiteral P.toList == 0 && decide (compileLength P < 2 ^ 64)

/-- The bound on the heap pointer of a run of input length `n` and price `c`: the input, and at
most `maxFrame + 2` heap words per unit of price. -/
def heapBound (P : MachineProgram) (n c : ℕ) : ℕ :=
  (layoutOf P).heapBase + n + 1 + ((layoutOf P).maxFrame + 2) * (c + 1)

/-- The price of the prelude and the epilogue but per input and output number. -/
def preludePrice (L : Layout) (a : ℕ) : ℕ :=
  L.poolSize + L.tagCount + L.jtSize + 16 * a + 16

/-- The bound on the price of a run of input length `n`, output length `o` and price `c`, at `a`
limbs of address. -/
def ramPrice (P : MachineProgram) (a n o c : ℕ) : ℕ :=
  priceFactor a * (c + 1) + (3 * a + 5) * n + (5 * a + 5) * o + preludePrice (layoutOf P) a

/-! ## Code lengths -/

theorem fetchI_length (L : Layout) (R : ℕ) (o : Operand) :
    (fetchI L R o).length = flOf o.isSlot := by
  cases o <;> rfl

theorem fetchAllI_length (L : Layout) (os : List Operand) :
    (fetchAllI L os).length = fetchAllLen (os.map Operand.isSlot) := by
  match os with
  | [] => rfl
  | [_] => simp [fetchAllI, fetchAllLen, fetchI_length]
  | [_, _] => simp [fetchAllI, fetchAllLen, fetchI_length]
  | _ :: _ :: _ :: _ => simp [fetchAllI, fetchAllLen, fetchI_length, Nat.add_assoc]

theorem fwdArgs_length (L : Layout) (X j : ℕ) (os : List Operand) :
    (fwdArgs L X j os).length = fwdLen (os.map Operand.isSlot) := by
  induction os generalizing j with
  | nil => rfl
  | cons o os ih => simp [fwdArgs, fwdLen, fetchI_length, ih]; omega

@[simp] theorem copyLoopI_length (p S E D : ℕ) : (copyLoopI p S E D).length = 9 := rfl

theorem primBodyI_length (L : Layout) (o : PrimitiveOperation) (p : ℕ) (dest : Dest) :
    (primBodyI L o p dest).length = primBodyLen o := by
  cases o <;> simp [primBodyI, primBodyLen, binI]

theorem fieldsI_length (L : Layout) (s n : ℕ) : (fieldsI L s n).length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fieldsI, ih]; omega

theorem flatMap_jmpI_length (ls : List ℕ) : (ls.flatMap jmpI).length = 2 * ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [List.flatMap_cons, ih]; omega

theorem dispatchI_length (p : ℕ) (starts : List ℕ) :
    (dispatchI p starts).length = dispatchLen starts.length := by
  match starts with
  | [] | [_] | [_, _] => rfl
  | l0 :: l1 :: l2 :: ls =>
    rw [dispatchI, List.length_append, flatMap_jmpI_length]
    simp [dispatchLen]; omega

theorem leafOp_isSlot (L : Layout) (ops : List Operand) (t : Term) :
    (leafOp L ops t).isSlot = leafSlot (ops.map Operand.isSlot) t := by
  cases t with
  | position i =>
    simp only [leafOp, leafSlot, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ops[i]? <;> rfl
  | literal _ => rfl
  | constructor k ts => cases ts <;> rfl
  | _ => rfl

theorem subOf_isSlot (L : Layout) (ops : List Operand) (t : Term) (next : ℕ)
    (r : List Instruction × ℕ) :
    (subOf (operand? L ops t) next r).2.1.isSlot = subSlot (ops.map Operand.isSlot) t := by
  by_cases h : isLeaf t
  · simp only [operand?, h, ite_true, subOf, subSlot, leafOp_isSlot]
  · simp [operand?, subOf, subSlot, h, Operand.isSlot]

theorem subOf_length {L : Layout} {ops : List Operand} {t : Term} {next : ℕ}
    {r : List Instruction × ℕ} (hr : r.1.length = lenTerm (ops.map Operand.isSlot) t) :
    (subOf (operand? L ops t) next r).1.length =
      if isLeaf t then 0 else lenTerm (ops.map Operand.isSlot) t := by
  by_cases h : isLeaf t <;> simp [operand?, subOf, h, hr]

theorem subOf_snd {L : Layout} {ops : List Operand} {t : Term} {next : ℕ}
    {r : List Instruction × ℕ} (hr : r.2 = next + 1 + slotsTerm t) :
    (subOf (operand? L ops t) next r).2.2 = next + (if isLeaf t then 0 else slotsTerm t + 1) := by
  by_cases h : isLeaf t <;> simp [operand?, subOf, h, hr]; omega

theorem compileArgs_isSlot (L : Layout) (ops : List Operand) (next pc : ℕ) (ts : List Term) :
    (compileArgs L ops next pc ts).2.1.map Operand.isSlot =
      ts.map (subSlot (ops.map Operand.isSlot)) := by
  induction ts generalizing next pc with
  | nil => rfl
  | cons t ts ih => simp only [compileArgs, List.map_cons, subOf_isSlot, ih]

theorem compileArgs_ops_length (L : Layout) (ops : List Operand) (next pc : ℕ) (ts : List Term) :
    (compileArgs L ops next pc ts).2.1.length = ts.length := by
  simpa using congrArg List.length (compileArgs_isSlot L ops next pc ts)

theorem compileAlts_starts_length (L : Layout) (ops : List Operand) (next pc endPc : ℕ)
    (dest : Dest) (ars : List ℕ) (alts : List Term) :
    (compileAlts L ops next pc endPc dest ars alts).2.1.length = alts.length := by
  induction alts generalizing ars next pc with
  | nil => rfl
  | cons a as ih => simp [compileAlts, ih]

theorem fieldOps_isSlot (s n : ℕ) : (fieldOps s n).map Operand.isSlot = List.replicate n true :=
  List.eq_replicate_iff.2 ⟨by simp [fieldOps], fun b hb ↦ by
    simp only [fieldOps, List.map_map, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb; rfl⟩

theorem argOps_isSlot (L : Layout) : (argOps L).map Operand.isSlot = List.replicate L.argCap true :=
  List.eq_replicate_iff.2 ⟨by simp [argOps], fun b hb ↦ by
    simp only [argOps, List.map_map, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb; rfl⟩

mutual
/-- A term's code length is `lenTerm`, on which of its environment's operands are slots. -/
theorem length_compileTerm (L : Layout) : ∀ (ops : List Operand) (next pc : ℕ) (dest : Dest)
    (t : Term), (compileTerm L ops next pc dest t).1.length = lenTerm (ops.map Operand.isSlot) t
  | ops, _, _, _, .position i => by
    simp [compileTerm, lenTerm, leafI, fetchI_length, leafOp_isSlot, leafSlot]
  | ops, _, _, _, .literal v => by
    simp [compileTerm, lenTerm, leafI, fetchI_length, leafOp_isSlot, leafSlot, flOf]
  | ops, _, _, _, .constructor k [] => by
    simp [compileTerm, lenTerm, leafI, fetchI_length, leafOp_isSlot, leafSlot, flOf]
  | ops, next, pc, dest, .constructor k (t :: ts) => by
    simp only [compileTerm, lenTerm, List.length_append, ctorI, fwdArgs_length,
      compileArgs_isSlot, length_compileArgs L ops next pc (t :: ts), putI_length]
    simp; omega
  | ops, next, pc, dest, .primitive o ts => by
    simp only [compileTerm, lenTerm, List.length_append, primI, fetchAllI_length,
      primBodyI_length, compileArgs_isSlot, length_compileArgs L ops next pc ts]
    omega
  | ops, next, pc, dest, .field i t => by
    simp only [compileTerm, lenTerm, List.length_append, fieldI, fetchI_length, subOf_isSlot,
      subOf_length (length_compileTerm L ops (next + 1) pc (.slot next) t), putI_length,
      addrI_length]
    simp; omega
  | ops, next, pc, dest, .case t alts ars => by
    simp only [compileTerm, lenTerm, List.length_append, fetchI_length, subOf_isSlot,
      subOf_length (length_compileTerm L ops (next + 1) pc (.slot next) t), dispatchI_length,
      compileAlts_starts_length, length_compileAlts]
    simp; omega
  | ops, next, pc, dest, .letIn t b => by
    simp only [compileTerm, lenTerm, List.length_append,
      subOf_length (length_compileTerm L ops (next + 1) pc (.slot next) t)]
    rw [length_compileTerm, List.map_cons, subOf_isSlot]
  | ops, next, pc, dest, .call f ts => by
    simp only [compileTerm, lenTerm, List.length_append, callI, fwdArgs_length,
      compileArgs_isSlot, length_compileArgs L ops next pc ts, putI_length, jmpI_length]
    simp [callCoreI]; omega
  | ops, next, pc, dest, .closure f ts => by
    simp only [compileTerm, lenTerm, List.length_append, closureI, fwdArgs_length,
      compileArgs_isSlot, length_compileArgs L ops next pc ts, putI_length, fwdI_length]
    simp; omega
  | ops, next, pc, dest, .applyClosure t ts => by
    simp only [compileTerm, lenTerm, List.length_append, applyI, fwdArgs_length, fetchI_length,
      subOf_isSlot, subOf_length (length_compileTerm L ops (next + 1) pc (.slot next) t),
      compileArgs_isSlot, length_compileArgs, putI_length, copyLoopI_length]
    simp [callCoreI]; omega

theorem length_compileArgs (L : Layout) : ∀ (ops : List Operand) (next pc : ℕ) (ts : List Term),
    (compileArgs L ops next pc ts).1.length = lenArgs (ops.map Operand.isSlot) ts
  | _, _, _, [] => rfl
  | ops, next, pc, t :: ts => by
    simp only [compileArgs, lenArgs, List.length_append,
      subOf_length (length_compileTerm L ops (next + 1) pc (.slot next) t), length_compileArgs]

theorem length_compileAlts (L : Layout) : ∀ (ops : List Operand) (next pc endPc : ℕ)
    (dest : Dest) (ars : List ℕ) (alts : List Term),
    (compileAlts L ops next pc endPc dest ars alts).1.length =
      lenAlts (ops.map Operand.isSlot) ars alts
  | _, _, _, _, _, _, [] => rfl
  | ops, next, pc, endPc, dest, ars, a :: as => by
    simp only [compileAlts, lenAlts, List.length_append, fieldsI_length, length_compileTerm,
      List.map_append, fieldOps_isSlot, jmpI_length, length_compileAlts]
end

mutual
/-- The slot counter after a term's code. -/
theorem compileTerm_snd (L : Layout) : ∀ (ops : List Operand) (next pc : ℕ) (dest : Dest)
    (t : Term), (compileTerm L ops next pc dest t).2 = next + slotsTerm t
  | _, _, _, _, .position _ | _, _, _, _, .literal _ | _, _, _, _, .constructor _ [] => rfl
  | ops, next, pc, _, .constructor _ (t :: ts) => by
    simp only [compileTerm, slotsTerm, compileArgs_snd L ops next pc (t :: ts)]
  | ops, next, pc, _, .primitive _ ts => by
    simp only [compileTerm, slotsTerm, compileArgs_snd L ops next pc ts]
  | ops, next, pc, _, .field _ t => by
    simp only [compileTerm, slotsTerm]
    rw [subOf_snd (compileTerm_snd L ops (next + 1) pc (.slot next) t)]
  | ops, next, pc, _, .case t alts ars => by
    simp only [compileTerm, slotsTerm, compileAlts_snd,
      subOf_snd (compileTerm_snd L ops (next + 1) pc (.slot next) t)]
    omega
  | ops, next, pc, _, .letIn t b => by
    simp only [compileTerm, slotsTerm, compileTerm_snd L _ _ _ _ b,
      subOf_snd (compileTerm_snd L ops (next + 1) pc (.slot next) t)]
    omega
  | ops, next, pc, _, .call _ ts => by
    simp only [compileTerm, slotsTerm, compileArgs_snd L ops next pc ts]
  | ops, next, pc, _, .closure _ ts => by
    simp only [compileTerm, slotsTerm, compileArgs_snd L ops next pc ts]
  | ops, next, pc, _, .applyClosure t ts => by
    simp only [compileTerm, slotsTerm, compileArgs_snd L _ _ _ ts,
      subOf_snd (compileTerm_snd L ops (next + 1) pc (.slot next) t)]
    omega

/-- The slot counter after arguments' code. -/
theorem compileArgs_snd (L : Layout) : ∀ (ops : List Operand) (next pc : ℕ) (ts : List Term),
    (compileArgs L ops next pc ts).2.2 = next + slotsArgs ts
  | _, _, _, [] => rfl
  | ops, next, pc, t :: ts => by
    simp only [compileArgs, slotsArgs, compileArgs_snd L _ _ _ ts,
      subOf_snd (compileTerm_snd L ops (next + 1) pc (.slot next) t)]
    omega

/-- The slot counter after `case` alternatives' code. -/
theorem compileAlts_snd (L : Layout) : ∀ (ops : List Operand) (next pc endPc : ℕ) (dest : Dest)
    (ars : List ℕ) (alts : List Term),
    (compileAlts L ops next pc endPc dest ars alts).2.2 = next + slotsAlts ars alts
  | _, _, _, _, _, _, [] => rfl
  | ops, next, pc, endPc, dest, ars, a :: as => by
    simp only [compileAlts, slotsAlts, compileAlts_snd L ops _ _ endPc dest ars.tail as,
      compileTerm_snd]
    omega
end

theorem compileTerm_length_pc (L : Layout) (ops : List Operand) (next pc pc' : ℕ) (dest : Dest)
    (t : Term) :
    (compileTerm L ops next pc dest t).1.length = (compileTerm L ops next pc' dest t).1.length := by
  rw [length_compileTerm, length_compileTerm]

theorem compileTerm_next_le (L : Layout) (ops : List Operand) (next pc : ℕ) (dest : Dest)
    (t : Term) : next ≤ (compileTerm L ops next pc dest t).2 := by
  rw [compileTerm_snd]; omega

/-! ## The layout -/

section Layout

variable {P : MachineProgram}

theorem layoutOf_poolBase : (layoutOf P).poolBase = regEnd := rfl
theorem layoutOf_poolSize :
    (layoutOf P).poolSize = (layoutOf P).maxFrame + termsMax recordWidth P.toList + 3 := rfl
theorem layoutOf_tagBase : (layoutOf P).tagBase = (layoutOf P).poolBase + (layoutOf P).poolSize :=
  rfl
theorem layoutOf_tagCount : (layoutOf P).tagCount = 2 + termsMax emptyTag P.toList := rfl
theorem layoutOf_jtBase : (layoutOf P).jtBase = (layoutOf P).tagBase + (layoutOf P).tagCount := rfl
theorem layoutOf_heapBase : (layoutOf P).heapBase = (layoutOf P).jtBase + (layoutOf P).jtSize := rfl
theorem layoutOf_jtSize : (layoutOf P).jtSize = ((termsLits P.toList).map litCells).sum := rfl
theorem layoutOf_jt (i : ℕ) :
    (layoutOf P).jt i = (litData (layoutOf P).jtBase (termsLits P.toList)).getD i 0 := rfl
theorem layoutOf_litAddr (v : MachineValue) :
    (layoutOf P).litAddr v = litAddrIn v (layoutOf P).jtBase (termsLits P.toList) := rfl
theorem layoutOf_capMax : (layoutOf P).capMax = termsMax closureWidth P.toList := rfl
theorem layoutOf_argCap : (layoutOf P).argCap =
    max 1 (max (termsMax callWidth P.toList)
      ((layoutOf P).capMax + termsMax applyWidth P.toList)) :=
  rfl
theorem layoutOf_maxFrame : (layoutOf P).maxFrame = 2 + (layoutOf P).argCap + slotsMax P.toList :=
  rfl
theorem layoutOf_entry (f : ℕ) : (layoutOf P).entry f = preludeLen (layoutOf P) + epilogueLen +
    ((P.toList.map (bodyLen (layoutOf P).argCap)).take f).sum := rfl

theorem layoutOf_frameSize {f : ℕ} {b : Term} (hf : P[f]? = some b) :
    (layoutOf P).frameSize f = 2 + (layoutOf P).argCap + slotsTerm b := by
  simp [layoutOf, hf]

theorem one_le_argCap : 1 ≤ (layoutOf P).argCap := by rw [layoutOf_argCap]; omega

theorem two_le_tagCount : 2 ≤ (layoutOf P).tagCount := by rw [layoutOf_tagCount]; omega

theorem regEnd_le_heapBase : regEnd ≤ (layoutOf P).heapBase := by
  rw [layoutOf_heapBase, layoutOf_jtBase, layoutOf_tagBase, layoutOf_poolBase]; omega

theorem slotsTerm_le_slotsMax {bs : List Term} {b : Term} (hb : b ∈ bs) :
    slotsTerm b ≤ slotsMax bs := by
  induction bs with
  | nil => cases hb
  | cons c bs ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_max_left _ _
    · exact le_trans (ih hb) (le_max_right _ _)

theorem two_add_argCap_le_frameSize (f : ℕ) :
    2 + (layoutOf P).argCap ≤ (layoutOf P).frameSize f := by
  simp only [layoutOf]; omega

theorem frameSize_le_maxFrame (f : ℕ) : (layoutOf P).frameSize f ≤ (layoutOf P).maxFrame := by
  rw [layoutOf_maxFrame]
  cases hf : P[f]? with
  | none => simp [layoutOf, hf]
  | some b =>
    rw [layoutOf_frameSize hf]
    have := slotsTerm_le_slotsMax (List.mem_of_getElem? (by simpa using hf : P.toList[f]? = _))
    omega

end Layout

/-! ## Program statistics of subterms -/

theorem le_termMax (g : Term → ℕ) (u : Term) : g u ≤ termMax g u := by
  cases u <;> simp [termMax]

theorem termMax_le_termsMax (g : Term → ℕ) {t : Term} {ts : List Term} (h : t ∈ ts) :
    termMax g t ≤ termsMax g ts := by
  induction ts with
  | nil => cases h
  | cons u ts ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem termMax_child (g : Term → ℕ) {u w : Term} (h : w ∈ Term.children u) :
    termMax g w ≤ termMax g u := by
  cases u with
  | position _ | literal _ => cases h
  | primitive _ ts | constructor _ ts | call _ ts | closure _ ts =>
    exact le_trans (termMax_le_termsMax g h) (le_max_right _ _)
  | field _ t =>
    rcases List.mem_singleton.1 h with rfl
    exact le_max_right _ _
  | case t alts _ =>
    simp only [termMax]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := termMax_le_termsMax g h; omega
  | letIn t b =>
    simp only [Term.children, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [termMax]
    rcases h with rfl | rfl <;> omega
  | applyClosure t ts =>
    simp only [termMax]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := termMax_le_termsMax g h; omega

theorem le_termMax_of_occurs (g : Term → ℕ) {t u : Term} (h : Occurs t u) : g t ≤ termMax g u := by
  induction h with
  | refl => exact le_termMax g _
  | child hw _ ih => exact le_trans ih (termMax_child g hw)

/-- A statistic of a term of `P` is at most its maximum over `P`. -/
theorem le_termsMax_of_inProgram (g : Term → ℕ) {P : MachineProgram} {t : Term}
    (h : InProgram P t) : g t ≤ termsMax g P.toList := by
  obtain ⟨f, b, hf, ho⟩ := h
  exact le_trans (le_termMax_of_occurs g ho)
    (termMax_le_termsMax g (List.mem_of_getElem? (by simpa using hf : P.toList[f]? = _)))

theorem Occurs.trans {t u w : Term} (h₁ : Occurs t u) (h₂ : Occurs u w) : Occurs t w := by
  induction h₂ with
  | refl => exact h₁
  | child hw _ ih => exact .child hw ih

/-- A child of a term of `P` is a term of `P`. -/
theorem InProgram.of_child {P : MachineProgram} {t u : Term} (h : InProgram P u)
    (hc : t ∈ Term.children u) : InProgram P t := by
  obtain ⟨f, b, hf, ho⟩ := h
  exact ⟨f, b, hf, Occurs.trans (.child hc .refl) ho⟩

section InProgram

variable {P : MachineProgram}

theorem argCap_of_call {f : ℕ} {ts : List Term} (h : InProgram P (.call f ts)) :
    ts.length ≤ (layoutOf P).argCap := by
  have := le_termsMax_of_inProgram callWidth h
  rw [layoutOf_argCap]; simp only [callWidth] at this; omega

theorem argCap_of_applyClosure {t : Term} {ts : List Term} (h : InProgram P (.applyClosure t ts)) :
    (layoutOf P).capMax + ts.length ≤ (layoutOf P).argCap := by
  have := le_termsMax_of_inProgram applyWidth h
  rw [layoutOf_argCap]; simp only [applyWidth] at this; omega

theorem capMax_of_closure {f : ℕ} {ts : List Term} (h : InProgram P (.closure f ts)) :
    ts.length ≤ (layoutOf P).capMax := by
  have := le_termsMax_of_inProgram closureWidth h
  rw [layoutOf_capMax]; simpa [closureWidth] using this

/-- The pool covers the frame offsets and a term's record offsets (`recordWidth`) past `2`. -/
theorem recordWidth_le_poolSize {t : Term} (h : InProgram P t) :
    (layoutOf P).maxFrame + recordWidth t + 3 ≤ (layoutOf P).poolSize := by
  have := le_termsMax_of_inProgram recordWidth h
  rw [layoutOf_poolSize]; omega

theorem getD_le_foldr_max (ars : List ℕ) (k : ℕ) : ars.getD k 0 ≤ ars.foldr max 0 := by
  induction ars generalizing k with
  | nil => simp
  | cons a ars ih =>
    cases k with
    | zero => simp
    | succ k => simpa using le_trans (ih k) (le_max_right _ _)

theorem emptyTag_lt_tagCount {t : Term} (h : InProgram P t) :
    emptyTag t < (layoutOf P).tagCount := by
  have := le_termsMax_of_inProgram emptyTag h
  rw [layoutOf_tagCount]; omega

theorem closureFree_of_inProgram (hP : RamSupported P = true) {v : MachineValue}
    (h : InProgram P (.literal v)) : closureFree v = true := by
  have hb := le_termsMax_of_inProgram badLiteral h
  simp only [RamSupported, Bool.and_eq_true, beq_iff_eq] at hP
  rw [hP.1] at hb
  by_contra hc
  simp [badLiteral, hc] at hb

end InProgram

/-! ## Literals in the static data -/

theorem litEncList_words_length (q : ℕ) (vs : List MachineValue) :
    (litEncList q vs).1.length = vs.length := by
  induction vs generalizing q with
  | nil => rfl
  | cons v vs ih => simp [litEncList, ih]

mutual
theorem litEnc_length : ∀ (p : ℕ) (v : MachineValue), (litEnc p v).2.length = litCells v
  | _, .nat _ | _, .closure _ _ => rfl
  | p, .constructor _ fs => by
    simp [litEnc, litCells, litEncList_length (p + 1 + fs.length) fs, litEncList_words_length]
    omega
  | p, .array ⟨xs⟩ => by
    simp [litEnc, litCells, litEncList_length (p + 1 + xs.length) xs, litEncList_words_length]
    omega

theorem litEncList_length : ∀ (q : ℕ) (vs : List MachineValue),
    (litEncList q vs).2.length = litCellsList vs
  | _, [] => rfl
  | q, v :: vs => by
    simp [litEncList, litCellsList, litEnc_length q v, litEncList_length (q + litCells v) vs]
end

theorem litData_length (base : ℕ) (vs : List MachineValue) :
    (litData base vs).length = (vs.map litCells).sum := by
  induction vs generalizing base with
  | nil => rfl
  | cons v vs ih => simp [litData, litEnc_length, ih]

mutual
theorem valEq_refl : ∀ v : MachineValue, valEq v v = true
  | .nat _ => by simp [valEq]
  | .constructor _ fs => by simp [valEq, valsEq_refl fs]
  | .array ⟨xs⟩ => by simp [valEq, valsEq_refl xs]
  | .closure _ us => by simp [valEq, valsEq_refl us]

theorem valsEq_refl : ∀ vs : List MachineValue, valsEq vs vs = true
  | [] => rfl
  | v :: vs => by simp [valsEq, valEq_refl v, valsEq_refl vs]
end

mutual
theorem valEq_sound : ∀ (v w : MachineValue), valEq v w = true → v = w
  | .nat a, w, h => by
    match w, h with
    | .nat b, h => simp only [valEq, beq_iff_eq] at h; rw [h]
  | .constructor k fs, w, h => by
    match w, h with
    | .constructor k' fs', h =>
      simp only [valEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, valsEq_sound fs fs' h.2]
  | .array ⟨xs⟩, w, h => by
    match w, h with
    | .array ⟨ys⟩, h => rw [valsEq_sound xs ys h]
  | .closure f us, w, h => by
    match w, h with
    | .closure g vs, h =>
      simp only [valEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, valsEq_sound us vs h.2]

theorem valsEq_sound : ∀ (vs ws : List MachineValue), valsEq vs ws = true → vs = ws
  | [], [], _ => rfl
  | v :: vs, w :: ws, h => by
    simp only [valsEq, Bool.and_eq_true] at h
    rw [valEq_sound v w h.1, valsEq_sound vs ws h.2]
end

/-- The memory holds the cells `cs` from `p`, frozen. -/
def Holds (D : ℕ → Prop) (m : ℕ → ℕ) (p : ℕ) (cs : List ℕ) : Prop :=
  ∀ i (h : i < cs.length), D (p + i) ∧ m (p + i) = cs[i]

theorem holds_append {D : ℕ → Prop} {m : ℕ → ℕ} {p : ℕ} {cs ds : List ℕ} :
    Holds D m p (cs ++ ds) ↔ Holds D m p cs ∧ Holds D m (p + cs.length) ds := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (cs.length + i) (by simp; omega)
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
      rwa [← Nat.add_assoc] at this
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hc : i < cs.length
    · rw [List.getElem_append_left hc]; exact h₁ i hc
    · have := h₂ (i - cs.length) (by simp at hi; omega)
      rw [List.getElem_append_right (by omega)]
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this

theorem holds_cons {D : ℕ → Prop} {m : ℕ → ℕ} {p c : ℕ} {cs : List ℕ} :
    Holds D m p (c :: cs) ↔ (D p ∧ m p = c) ∧ Holds D m (p + 1) cs := by
  rw [← List.singleton_append, holds_append]
  refine and_congr ⟨fun h ↦ by simpa using h 0 (by simp), fun h i hi ↦ ?_⟩ Iff.rfl
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi; simpa using h

mutual
/-- A closure-free value's records, held frozen from `p`, represent it. -/
theorem valRep_litEnc (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) : ∀ (p : ℕ) (v : MachineValue),
    closureFree v = true → Holds D m p (litEnc p v).2 → ValRep L D m (litEnc p v).1 v
  | _, .nat n, _, _ => .nat n
  | p, .constructor k fs, hc, hh => by
    simp only [litEnc] at hh ⊢
    rw [holds_cons, holds_append, litEncList_words_length] at hh
    exact .ctor hh.1.1 hh.1.2
      (fieldsRep_litEnc L D m (p + 1 + fs.length) (p + 1) fs hc hh.2.1 hh.2.2)
  | p, .array ⟨xs⟩, hc, hh => by
    simp only [litEnc] at hh ⊢
    rw [holds_cons, holds_append, litEncList_words_length] at hh
    exact .array hh.1.1 hh.1.2
      (fieldsRep_litEnc L D m (p + 1 + xs.length) (p + 1) xs hc hh.2.1 hh.2.2)
  | _, .closure _ _, hc, _ => by simp [closureFree] at hc

/-- Closure-free values' words held from `r`, their records from `q`: they represent the values. -/
theorem fieldsRep_litEnc (L : Layout) (D : ℕ → Prop) (m : ℕ → ℕ) : ∀ (q r : ℕ)
    (vs : List MachineValue), closureFreeList vs = true → Holds D m r (litEncList q vs).1 →
    Holds D m q (litEncList q vs).2 → FieldsRep L D m r vs
  | _, r, [], _, _, _ => .nil r
  | q, r, v :: vs, hc, hw, hs => by
    simp only [litEncList] at hw hs
    rw [holds_cons] at hw
    rw [holds_append, litEnc_length] at hs
    simp only [closureFreeList, Bool.and_eq_true] at hc
    refine .cons hw.1.1 ?_ (fieldsRep_litEnc L D m (q + litCells v) (r + 1) vs hc.2 hw.2 hs.2)
    rw [hw.1.2]
    exact valRep_litEnc L D m q v hc.1 hs.1
end

theorem litAddrIn_holds {D : ℕ → Prop} {m : ℕ → ℕ} {v : MachineValue} :
    ∀ {base : ℕ} {lits : List MachineValue}, v ∈ lits → Holds D m base (litData base lits) →
      Holds D m (litAddrIn v base lits) (litEnc (litAddrIn v base lits) v).2
  | _, [], hv, _ => by cases hv
  | base, w :: ws, hv, hh => by
    simp only [litData] at hh
    rw [holds_append, litEnc_length] at hh
    simp only [litAddrIn]
    split
    · next he => rw [← valEq_sound w v he]; exact hh.1
    · next he =>
      have hv' : v ∈ ws := by
        rcases List.mem_cons.1 hv with rfl | hv
        · simp [valEq_refl] at he
        · exact hv
      exact litAddrIn_holds hv' hh.2

theorem litAddrIn_le {v : MachineValue} : ∀ {base : ℕ} {lits : List MachineValue},
    litAddrIn v base lits ≤ base + (lits.map litCells).sum
  | _, [] => Nat.zero_le _
  | base, w :: ws => by
    simp only [litAddrIn, List.map_cons, List.sum_cons]
    split
    · omega
    · have := litAddrIn_le (v := v) (base := base + litCells w) (lits := ws); omega

theorem termLits_le_termsLits {t : Term} {ts : List Term} (h : t ∈ ts) :
    termLits t ⊆ termsLits ts := by
  induction ts with
  | nil => cases h
  | cons u ts ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [termsLits]
    · intro x hx; simp [termsLits, ih h hx]

theorem termLits_child {u w : Term} (h : w ∈ Term.children u) : termLits w ⊆ termLits u := by
  cases u with
  | position _ | literal _ => cases h
  | primitive _ ts | constructor _ ts | call _ ts | closure _ ts =>
    exact termLits_le_termsLits h
  | field _ t =>
    rcases List.mem_singleton.1 h with rfl
    exact fun x hx ↦ by simpa [termLits] using hx
  | case t alts _ =>
    rcases List.mem_cons.1 h with rfl | h
    · intro x hx; simp [termLits, hx]
    · intro x hx; simp [termLits, termLits_le_termsLits h hx]
  | letIn t b =>
    simp only [Term.children, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> intro x hx <;> simp [termLits, hx]
  | applyClosure t ts =>
    rcases List.mem_cons.1 h with rfl | h
    · intro x hx; simp [termLits, hx]
    · intro x hx; simp [termLits, termLits_le_termsLits h hx]

theorem mem_termLits_of_occurs {v : MachineValue} {u : Term} (h : Occurs (.literal v) u)
    (hd : isDataLit v = true) : v ∈ termLits u := by
  induction h with
  | refl => simp [termLits, hd]
  | child hw _ ih => exact termLits_child hw ih

/-- A literal's records lie in the static data, below the heap. -/
theorem litAddr_le_heapBase {P : MachineProgram} (v : MachineValue) :
    (layoutOf P).litAddr v ≤ (layoutOf P).heapBase := by
  rw [layoutOf_litAddr, layoutOf_heapBase, layoutOf_jtSize]; exact litAddrIn_le

/-- The static data holds the literals' records. -/
theorem StaticOK.holds_data {P : MachineProgram} {D : ℕ → Prop} {m : ℕ → ℕ}
    (hS : StaticOK (layoutOf P) D m) :
    Holds D m (layoutOf P).jtBase (litData (layoutOf P).jtBase (termsLits P.toList)) := by
  intro i hi
  have hi' : i < (layoutOf P).jtSize := by rwa [layoutOf_jtSize, ← litData_length]
  obtain ⟨hD, hm⟩ := hS.2.2 i hi'
  refine ⟨hD, ?_⟩
  rw [hm, layoutOf_jt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **A literal of a supported program** is represented by its word (`litWord`), reading the
static cells: a number itself, a constructor without fields its tag record, any other value its
records in the static data. -/
theorem valRep_literal {P : MachineProgram} (hP : RamSupported P = true) {v : MachineValue}
    (h : InProgram P (.literal v)) {D : ℕ → Prop} {m : ℕ → ℕ} (hS : StaticOK (layoutOf P) D m) :
    ValRep (layoutOf P) D m (litWord (layoutOf P) v) v := by
  have hc := closureFree_of_inProgram hP h
  have hdata : isDataLit v = true → ValRep (layoutOf P) D m ((layoutOf P).litAddr v) v := by
    intro hd
    obtain ⟨f, b, hf, ho⟩ := h
    have hv : v ∈ termsLits P.toList := termLits_le_termsLits
      (List.mem_of_getElem? (by simpa using hf : P.toList[f]? = _)) (mem_termLits_of_occurs ho hd)
    have hh := litAddrIn_holds hv hS.holds_data
    rw [layoutOf_litAddr]
    have hr := valRep_litEnc (layoutOf P) D m _ v hc hh
    rcases v with _ | ⟨_, _ | _⟩ | ⟨_⟩ | _
    · simp [isDataLit] at hd
    · simp [isDataLit] at hd
    · exact hr
    · exact hr
    · simp [closureFree] at hc
  rcases v with n | ⟨k, _ | ⟨f, fs⟩⟩ | ⟨xs⟩ | _
  · exact .nat n
  · have hk := emptyTag_lt_tagCount h
    obtain ⟨hD, hm⟩ := hS.2.1 k hk
    exact .ctor hD hm (.nil _)
  · exact hdata rfl
  · exact hdata rfl
  · simp [closureFree] at hc

/-! ## The program's code -/

theorem codeAt_of_eq {Q A c B : List Instruction} {pc : ℕ} (h : Q = A ++ c ++ B)
    (hpc : pc = A.length) : CodeAt Q pc c := by
  intro i hi
  subst h hpc
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem compileBody_length (L : Layout) (f pc : ℕ) (b : Term) :
    (compileBody L f pc b).length = bodyLen L.argCap b := by
  simp [compileBody, bodyLen, prologueI, returnI, length_compileTerm, argOps_isSlot]; omega

theorem bodiesCode_length (L : Layout) (f : ℕ) (bs : List Term) :
    (bodiesCode L f bs).length = (bs.map (bodyLen L.argCap)).sum := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih => simp [bodiesCode, compileBody_length, ih]

theorem dataI_length (base : ℕ) (cs : List ℕ) : (dataI base cs).length = cs.length := by
  induction cs generalizing base with
  | nil => rfl
  | cons c cs ih => simp [dataI, ih]

theorem preludeCode_length (P : MachineProgram) :
    (preludeCode (layoutOf P) P).length = preludeLen (layoutOf P) := by
  simp [preludeCode, preludeLen, readInputI, callCoreI, dataI_length, litData_length,
    layoutOf_jtSize]
  omega

@[simp] theorem epilogueCode_length (L : Layout) (pc endPc : ℕ) :
    (epilogueCode L pc endPc).length = epilogueLen := by
  simp [epilogueCode, epilogueLen]

theorem compile_length (P : MachineProgram) : (compile P).length = compileLength P := by
  simp [compile, compileLength, preludeCode_length, bodiesCode_length]; omega

/-- The code of a supported program is shorter than `2^64`. -/
theorem compileLength_lt {P : MachineProgram} (hP : RamSupported P = true) :
    compileLength P < 2 ^ 64 := by
  simp only [RamSupported, Bool.and_eq_true, decide_eq_true_eq] at hP
  exact hP.2

/-- The static cells sit below the end of the code, so below `2^64` in a supported program. -/
theorem heapBase_lt_compileLength (P : MachineProgram) :
    (layoutOf P).heapBase < compileLength P := by
  simp only [compileLength, preludeLen, layoutOf_heapBase, layoutOf_jtBase, layoutOf_tagBase,
    layoutOf_poolBase, regEnd, epilogueLen]
  omega

theorem compile_prelude_at (P : MachineProgram) :
    CodeAt (compile P) 0 (preludeCode (layoutOf P) P) :=
  codeAt_of_eq (A := [])
    (B := epilogueCode (layoutOf P) (preludeLen (layoutOf P)) (compileLength P) ++
      bodiesCode (layoutOf P) 0 P.toList) (by simp [compile, List.append_assoc]) rfl

theorem compile_epilogue_at (P : MachineProgram) :
    CodeAt (compile P) (preludeLen (layoutOf P))
      (epilogueCode (layoutOf P) (preludeLen (layoutOf P)) (compileLength P)) :=
  codeAt_of_eq (B := bodiesCode (layoutOf P) 0 P.toList) rfl (preludeCode_length P).symm

theorem bodiesCode_split (L : Layout) {bs : List Term} {i : ℕ} {b : Term} (hb : bs[i]? = some b)
    (f : ℕ) : ∃ A B, bodiesCode L f bs = A ++ compileBody L (f + i) (L.entry (f + i)) b ++ B ∧
      A.length = ((bs.map (bodyLen L.argCap)).take i).sum := by
  induction bs generalizing i f with
  | nil => cases hb
  | cons c bs ih =>
    cases i with
    | zero =>
      cases hb
      exact ⟨[], bodiesCode L (f + 1) bs, by simp [bodiesCode], rfl⟩
    | succ i =>
      obtain ⟨A, B, hAB, hA⟩ := ih (by simpa using hb) (f + 1)
      refine ⟨compileBody L f (L.entry f) c ++ A, B, ?_, ?_⟩
      · rw [bodiesCode, hAB, show f + 1 + i = f + (i + 1) by omega]
        simp [List.append_assoc]
      · simp [hA, compileBody_length]

theorem compile_body_at {P : MachineProgram} (_hP : RamSupported P = true) {f : ℕ} {b : Term}
    (hf : P[f]? = some b) :
    CodeAt (compile P) ((layoutOf P).entry f)
      (compileBody (layoutOf P) f ((layoutOf P).entry f) b) := by
  obtain ⟨A, B, hAB, hA⟩ :=
    bodiesCode_split (layoutOf P) (by simpa using hf : P.toList[f]? = _) 0
  rw [Nat.zero_add] at hAB
  refine codeAt_of_eq (A := preludeCode (layoutOf P) P ++
    epilogueCode (layoutOf P) (preludeLen (layoutOf P)) (compileLength P) ++ A) (B := B) ?_ ?_
  · simp only [compile, hAB, List.append_assoc]
  · simp [preludeCode_length, hA, layoutOf_entry]; omega

/-- A body's slots fit in its frame. -/
theorem compileTerm_slots_le_temps {P : MachineProgram} (_hP : RamSupported P = true) {f : ℕ}
    {b : Term} (hf : P[f]? = some b) (pc : ℕ) :
    (compileTerm (layoutOf P) (argOps (layoutOf P)) (2 + (layoutOf P).argCap) pc .res b).2 ≤
      (layoutOf P).frameSize f := by
  rw [compileTerm_snd, layoutOf_frameSize hf]

/-! ## Code per construct

From the code of a node at `pc`, the code of each child and of the node's own snippets at their
offsets. -/

section Decompose

variable {Q : Program} {L : Layout} {ops : List Operand} {next pc : ℕ} {dest : Dest}

theorem compileTerm_leaf {t : Term} (ht : isLeaf t = true) :
    compileTerm L ops next pc dest t = (leafI L (leafOp L ops t) dest, next) := by
  match t, ht with
  | .position _, _ | .literal _, _ | .constructor _ [], _ => rfl

theorem operand?_of_leaf {t : Term} (ht : isLeaf t = true) :
    operand? L ops t = some (leafOp L ops t) := by
  simp [operand?, ht]

theorem operand?_of_not_leaf {t : Term} (ht : isLeaf t = false) : operand? L ops t = none := by
  simp [operand?, ht]

theorem subTerm_of_leaf {t : Term} (ht : isLeaf t = true) :
    subTerm L ops next pc t = ([], leafOp L ops t, next) := by
  simp [subTerm, operand?_of_leaf ht, subOf]

theorem subTerm_of_not_leaf {t : Term} (ht : isLeaf t = false) :
    subTerm L ops next pc t = ((compileTerm L ops (next + 1) pc (.slot next) t).1, .slot next,
      (compileTerm L ops (next + 1) pc (.slot next) t).2) := by
  simp [subTerm, operand?_of_not_leaf ht, subOf]

theorem codeAt_leaf {t : Term} (ht : isLeaf t = true)
    (h : CodeAt Q pc (compileTerm L ops next pc dest t).1) :
    CodeAt Q pc (leafI L (leafOp L ops t) dest) := by
  rwa [compileTerm_leaf ht] at h

theorem codeAt_args_cons {t : Term} {ts : List Term}
    (h : CodeAt Q pc (compileArgs L ops next pc (t :: ts)).1) :
    let r := subTerm L ops next pc t
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) (compileArgs L ops r.2.2 (pc + r.1.length) ts).1 :=
  codeAt_append.1 h

theorem codeAt_primitive {o : PrimitiveOperation} {ts : List Term}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.primitive o ts)).1) :
    let r := compileArgs L ops next pc ts
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) (primI L o r.2.1 (pc + r.1.length) dest) :=
  codeAt_append.1 h

theorem codeAt_primI {o : PrimitiveOperation} {os : List Operand} {p : ℕ}
    (h : CodeAt Q p (primI L o os p dest)) :
    CodeAt Q p (fetchAllI L os) ∧
      CodeAt Q (p + (fetchAllI L os).length) (primBodyI L o (p + (fetchAllI L os).length) dest) :=
  codeAt_append.1 h

theorem codeAt_constructor {k : ℕ} {t : Term} {ts : List Term}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.constructor k (t :: ts))).1) :
    let r := compileArgs L ops next pc (t :: ts)
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) (ctorI L k r.2.1 dest) :=
  codeAt_append.1 h

theorem codeAt_field {i : ℕ} {t : Term}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.field i t)).1) :
    let r := subTerm L ops next pc t
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) (fieldI L i r.2.1 dest) :=
  codeAt_append.1 h

theorem codeAt_letIn {t b : Term}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.letIn t b)).1) :
    let r := subTerm L ops next pc t
    CodeAt Q pc r.1 ∧
      CodeAt Q (pc + r.1.length) (compileTerm L (r.2.1 :: ops) r.2.2 (pc + r.1.length) dest b).1 :=
  codeAt_append.1 h

theorem codeAt_call {f : ℕ} {ts : List Term}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.call f ts)).1) :
    let r := compileArgs L ops next pc ts
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) (callI L f r.2.1 (pc + r.1.length) dest) :=
  codeAt_append.1 h

theorem codeAt_closure {f : ℕ} {ts : List Term}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.closure f ts)).1) :
    let r := compileArgs L ops next pc ts
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) (closureI L f r.2.1 dest) :=
  codeAt_append.1 h

theorem codeAt_applyClosure {t : Term} {ts : List Term}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.applyClosure t ts)).1) :
    let r := subTerm L ops next pc t
    let s := compileArgs L ops r.2.2 (pc + r.1.length) ts
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) s.1 ∧
      CodeAt Q (pc + r.1.length + s.1.length) (applyI L r.2.1 s.2.1 (pc + r.1.length + s.1.length)
        dest) := by
  obtain ⟨h₁, h₂⟩ := codeAt_append.1 h
  obtain ⟨h₁, h₃⟩ := codeAt_append.1 h₁
  exact ⟨h₁, h₃, by simpa [List.length_append, Nat.add_assoc] using h₂⟩

/-- A `case`: the scrutinee's code, `fetch rP; load rG rP`, the dispatch at `pcD`, the
alternatives from `pcA`, whose code ends at the node's end. -/
theorem codeAt_case {t : Term} {alts : List Term} {ars : List ℕ}
    (h : CodeAt Q pc (compileTerm L ops next pc dest (.case t alts ars)).1) :
    let r := subTerm L ops next pc t
    let pcD := pc + r.1.length + (flOf r.2.1.isSlot + 1)
    let pcA := pcD + dispatchLen alts.length
    let a := compileAlts L ops r.2.2 pcA (pcA + lenAlts (ops.map Operand.isSlot) ars alts) dest
      ars alts
    CodeAt Q pc r.1 ∧ CodeAt Q (pc + r.1.length) (fetchI L rP r.2.1 ++ [.load rG rP]) ∧
      CodeAt Q pcD (dispatchI pcD a.2.1) ∧ CodeAt Q pcA a.1 := by
  intro r pcD pcA a
  have hD : pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length = pcD := by
    simp [pcD, fetchI_length]
  have h' : CodeAt Q pc (r.1 ++ (fetchI L rP r.2.1 ++ [.load rG rP]) ++
      dispatchI (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length) a.2.1 ++
      a.1) := by
    have e : pcA = pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length +
        dispatchLen alts.length := by rw [hD]
    simp only [a, e]
    exact h
  rw [hD] at h'
  obtain ⟨h₁, h₄⟩ := codeAt_append.1 h'
  obtain ⟨h₁, h₃⟩ := codeAt_append.1 h₁
  obtain ⟨h₁, h₂⟩ := codeAt_append.1 h₁
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rwa [List.length_append, ← Nat.add_assoc, hD] at h₃
  · rwa [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc, hD,
      dispatchI_length, compileAlts_starts_length] at h₄

/-- A `case`'s code ends at its alternatives' end. -/
theorem case_end {t : Term} {alts : List Term} {ars : List ℕ} :
    let r := subTerm L ops next pc t
    pc + (compileTerm L ops next pc dest (.case t alts ars)).1.length =
      pc + r.1.length + (flOf r.2.1.isSlot + 1) + dispatchLen alts.length +
        lenAlts (ops.map Operand.isSlot) ars alts := by
  intro r
  rw [length_compileTerm]
  simp only [lenTerm, r, subTerm]
  rw [subOf_length (length_compileTerm L ops (next + 1) pc (.slot next) t), subOf_isSlot]
  omega

theorem compileTerm_case_snd {t : Term} {alts : List Term} {ars : List ℕ} :
    (compileTerm L ops next pc dest (.case t alts ars)).2 =
      (subTerm L ops next pc t).2.2 + slotsAlts ars alts := by
  rw [compileTerm_snd, slotsTerm, subTerm, subOf_snd (compileTerm_snd L ops (next + 1) pc _ t)]
  omega

theorem dispatchI_nil (p : ℕ) : dispatchI p [] = [] := rfl
theorem dispatchI_single (p l : ℕ) : dispatchI p [l] = [] := rfl
theorem dispatchI_pair (p l₀ l₁ : ℕ) : dispatchI p [l₀, l₁] = jnzI rG l₁ := rfl

theorem codeAt_flatMap_jmpI {p k ℓ : ℕ} {ls : List ℕ} (h : CodeAt Q p (ls.flatMap jmpI))
    (hk : ls[k]? = some ℓ) : CodeAt Q (p + 2 * k) (jmpI ℓ) := by
  induction ls generalizing p k with
  | nil => cases hk
  | cons l ls ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨h₁, h₂⟩ := codeAt_append.1 h
    cases k with
    | zero => cases hk; simpa using h₁
    | succ k =>
      have := ih h₂ (by simpa using hk)
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2] using this

/-- The dispatch on three alternatives or more: `rT := p + 4 + 2·m[rG]`, then the trampoline of
alternative `k` at `p + 4 + 2k`. -/
theorem codeAt_dispatch {p k ℓ : ℕ} {starts : List ℕ} (h : CodeAt Q p (dispatchI p starts))
    (h3 : 3 ≤ starts.length) (hk : starts[k]? = some ℓ) :
    CodeAt Q p [.const rT (p + 4), .op .add rT rT rG, .op .add rT rT rG, .jumpIf rOne rT] ∧
      CodeAt Q (p + 4 + 2 * k) (jmpI ℓ) := by
  match starts, h3, h with
  | l0 :: l1 :: l2 :: ls, _, h =>
    obtain ⟨h₁, h₂⟩ := codeAt_append.1 h
    exact ⟨h₁, codeAt_flatMap_jmpI h₂ hk⟩

theorem compileAlts_start {ops : List Operand} {next pc endPc : ℕ} {ars : List ℕ}
    {alts : List Term} {k : ℕ} (hk : k < alts.length) :
    (compileAlts L ops next pc endPc dest ars alts).2.1[k]? =
      some (pc + lenAlts (ops.map Operand.isSlot) ars (alts.take k)) := by
  induction alts generalizing ars next pc k with
  | nil => cases hk
  | cons a as ih =>
    cases k with
    | zero => simp [compileAlts, lenAlts]
    | succ k =>
      simp only [compileAlts, List.getElem?_cons_succ, List.take_succ_cons, lenAlts]
      rw [ih (by simpa using hk)]
      simp [List.length_append, fieldsI_length, length_compileTerm, fieldOps_isSlot]
      omega

theorem getD_succ_tail (ars : List ℕ) (k : ℕ) : ars.getD (k + 1) 0 = ars.tail.getD k 0 := by
  cases ars <;> simp

theorem getD_zero_eq_headD (ars : List ℕ) : ars.getD 0 0 = ars.headD 0 := by
  cases ars <;> simp

/-- Alternative `k` of a `case`: at `ℓ` its fields into slots from `s`, its body at `ℓ + 4·ar`
into `dest` (its fields' slots in front of the environment), the jump to the end after it. -/
theorem codeAt_alt {ops : List Operand} {next pc endPc : ℕ} {ars : List ℕ} {alts : List Term}
    {k : ℕ} {b : Term} (h : CodeAt Q pc (compileAlts L ops next pc endPc dest ars alts).1)
    (hb : alts[k]? = some b) :
    let ks := ops.map Operand.isSlot
    let ar := ars.getD k 0
    let ℓ := pc + lenAlts ks ars (alts.take k)
    let s := next + slotsAlts ars (alts.take k)
    CodeAt Q ℓ (fieldsI L s ar) ∧
      CodeAt Q (ℓ + 4 * ar) (compileTerm L (fieldOps s ar ++ ops) (s + ar) (ℓ + 4 * ar) dest b).1 ∧
      CodeAt Q (ℓ + 4 * ar + lenTerm (List.replicate ar true ++ ks) b) (jmpI endPc) := by
  induction alts generalizing ars next pc k with
  | nil => cases hb
  | cons a as ih =>
    obtain ⟨hc, hr⟩ := codeAt_append.1 h
    cases k with
    | zero =>
      cases hb
      obtain ⟨hc, hj⟩ := codeAt_append.1 hc
      obtain ⟨hf, hb⟩ := codeAt_append.1 hc
      simp only [List.take_zero, lenAlts, slotsAlts, Nat.add_zero, getD_zero_eq_headD]
      refine ⟨hf, by simpa [fieldsI_length] using hb, ?_⟩
      simpa [fieldsI_length, length_compileTerm, fieldOps_isSlot, Nat.add_assoc] using hj
    | succ k =>
      have := ih hr (by simpa using hb)
      simp only [List.take_succ_cons, lenAlts, slotsAlts, getD_succ_tail] at this ⊢
      simp only [List.length_append, fieldsI_length, length_compileTerm, List.map_append,
        fieldOps_isSlot, jmpI_length, compileTerm_snd] at this
      simpa only [Nat.add_assoc] using this

/-- Alternative `k`'s slots lie within the alternatives'. -/
theorem slotsAlts_take_le {ars : List ℕ} {alts : List Term} {k : ℕ} {b : Term}
    (hb : alts[k]? = some b) :
    slotsAlts ars (alts.take k) + ars.getD k 0 + slotsTerm b ≤ slotsAlts ars alts := by
  induction alts generalizing ars k with
  | nil => cases hb
  | cons a as ih =>
    cases k with
    | zero =>
      cases hb
      simp only [List.take_zero, slotsAlts, getD_zero_eq_headD]
      omega
    | succ k =>
      have := ih (ars := ars.tail) (by simpa using hb)
      simp only [List.take_succ_cons, slotsAlts, getD_succ_tail]
      omega

/-- Field `j < n` of a `case` alternative: `addr rP (1 + j); load rV rT; put (slot (s + j)) rV`. -/
theorem codeAt_fieldsI {s n j p : ℕ} (h : CodeAt Q p (fieldsI L s n)) (hj : j < n) :
    CodeAt Q (p + 4 * j) (addrI L rP (1 + j) ++ [.load rV rT] ++ putI L (.slot (s + j)) rV) := by
  induction n with
  | zero => cases hj
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := codeAt_append.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih h₁ hj
    · simpa [fieldsI_length] using h₂

/-- A body: its prologue at `pc`, its term's code into `rRes` at `pc + 1`, its return after. -/
theorem codeAt_body {f : ℕ} {b : Term} (h : CodeAt Q pc (compileBody L f pc b)) :
    CodeAt Q pc (prologueI L f) ∧
      CodeAt Q (pc + 1) (compileTerm L (argOps L) (2 + L.argCap) (pc + 1) .res b).1 ∧
      CodeAt Q (pc + 1 + lenTerm (List.replicate L.argCap true) b) (returnI L) := by
  obtain ⟨h₁, h₃⟩ := codeAt_append.1 h
  obtain ⟨h₁, h₂⟩ := codeAt_append.1 h₁
  refine ⟨h₁, h₂, ?_⟩
  have e :
      pc + (prologueI L f ++ (compileTerm L (argOps L) (2 + L.argCap) (pc + 1) .res b).1).length =
      pc + 1 + lenTerm (List.replicate L.argCap true) b := by
    simp [prologueI, length_compileTerm, argOps_isSlot]; omega
  rwa [e] at h₃

end Decompose

end

end LeanVM.Ram
