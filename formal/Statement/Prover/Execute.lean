module

public import Statement.LeanIsa
public import Std.Data.HashMap

/-!
# The executor

`execute prog input advice` runs `prog` on `input`, producing the execution the prover takes. The
memory starts empty and is written once: each instruction fills the cell its relation determines
(a `XOR`'s or a `MUL`'s result, a `MUL`'s one unknown operand, a `SET`'s cell, the unwritten side
of a `DEREF`, a `KECCAK`'s outputs), and a `DEREF` between two unwritten cells links them, a later
write to either reaching both. The hints a `pc` carries (`Hint`) run before its instruction: they
allocate (`St.nextFree`, a bump pointer from the end of `main`'s frame), pop witness streams, and
compute advice the instructions go on to check.

A `KECCAK` reads its cells, those its flags leave unread (`KeccakFlagBits.unread`) not accessed,
takes, if its flags ask for one (`KeccakFlagBits.free`), the value the last `keccakFree` hint popped
(`St.free`), once, refused if it sets a bit past the value (`hintedValue`), and records it with the
step's registers (`Execution.keccakFree`); it forms its input (`keccakInput`) and writes its
output's cells its flags name. A stream write puts the output's value at its byte of the two
output cells, the cells' other bytes as they were (zero if unwritten), and writes both once.

Nothing here is trusted for soundness: a run that halts gives a valid execution whatever the
program, its hints and its streams (`lean_vm`, `LeanVM/Prover/ExecuteSound.lean`). For completeness
it is: `GuestExecutionComplete` says this executor runs the guest to completion, which is about the
deployed executor only as far as this one is read as a faithful copy of it. Every cell a hint reads
or writes is checked below `maxCells` (`cellAt`, `runAt`, a run's last cell too), as an
instruction's are, so the memory a run uses stays within `maxCells` without a check at its end. A
`DEREF` link puts its two cells in one class, which holds one value, so every link's two cells
agree by construction and nothing checks them; the links are recorded (`Mem.links`) for the proofs
alone. Two checks cannot fail and are kept only to mirror the deployed executor: the instruction
fetch in `step` and the public input's writes in `execute`.

Where it agrees with the deployed executor: on a program of fewer than `2^30` instructions
(`logSize < 30`) whose instructions all decode, with hints of the shapes the compiler emits (bit
and digit counts at most `64`, one or two limbs) at `pc`s inside the program, one hint list a `pc`
at most, and streams of distinct names, both halt with the same execution or neither does, but for
one difference: an instruction reading an unwritten cell fails here, where the deployed executor
reads zero and records the read, an execution its prover refuses. The compiler's programs and the
guest are such programs, and the differential tests compare the two on them
(`lake exe leanvm-execute`, `lake exe guest-run --rust`). Elsewhere they differ:
* an instruction that does not decode (`decode`: an operand no `g^o` with `o < 2^28`) fails here
  before the run, reached or not. The deployed executor faults on reaching it, but for a `DEREF`
  whose offset `o2` (a 32-bit word) is `2^28` or more: when the pointer has no logarithm in range,
  it reads the cell of the product `p·g^o2`'s logarithm, which a pointer such as `g^(-c)` brings
  in range, and runs on; on such a program the two differ even where the instruction is reached;
* a stream given twice is a fault there, and here the last one counts;
* a hint asking other than one or two limbs (`fieldLimbs`), or more bits than a word holds in
  `bitDecompose` or `windowsExp`, makes it panic; `log2Ceil`, `bitDecomposeExp` and
  `digitDecomposeExp` have no such check, and in a release build (no overflow checks) their
  shifts wrap there for counts past `127`; between `65` and `128` the two can differ: its count
  of `boundedDlog`'s giant steps wraps for `nbits` from `81`, `2^(nbits - 81)` of them where this
  takes `2^(nbits - 17)`, and `digitDecomposeExp`'s mask wraps to `0` at `digitBits = 128`;
* hints at a `pc` outside the program are dropped here, where it panics, and two lists at one
  `pc`, which it cannot represent, keep the last here;
* a program of `2^30` instructions makes its table of powers fail;
* a print hint is none here, and there it faults when its cell lies past `maxCells`.
-/

@[expose] public section

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

/-! ## Limits -/

/-- The cells a run addresses, the most a committed stack holds. -/
def maxCells : Nat := 2 ^ 28

/-- The most steps a run takes: `2^30` committed words over the narrowest table's `7`
columns. -/
def maxSteps : Nat := 2 ^ 30 / 7

/-! ## Discrete logarithms -/

/-- `g⁻¹`. -/
def gInv : K := K.ofBits 0x800000000000000D

/-- Exponents by the lane of their power. -/
abbrev Idx : Type := Std.HashMap UInt64 Nat

/-- `I` with `k + step·i ↦` its power for `i < n`, from `y = g^k` (`gs = g^step`). -/
def fill (gs : K) (step : Nat) : Nat → Nat → K → Idx → Idx
  | 0, _, _, I => I
  | n + 1, k, y, I => fill gs step n (k + step) (y * gs) (I.insert y.lane k)

/-- The baby steps: `g^j ↦ j` for `j < 2^17`. -/
def baby : Idx := fill g 1 (2 ^ 17) 0 1 ∅

/-- The giant step, `g^(-2^17)`. -/
def giant : K := gInv ^ 2 ^ 17

/-- Baby-step giant-step from `y = x · g^(-2^17·a)`, for `n` giant steps. -/
def bsgs : Nat → Nat → K → Option Nat
  | 0, _, _ => none
  | n + 1, a, y =>
    match baby[y.lane]? with
    | some j => some (2 ^ 17 * a + j)
    | none => bsgs n (a + 1) (y * giant)

/-- A `k` with `g^k = x`, searching `k < 2^nbits` (for `nbits ≤ 17`, `k < 2^17`). -/
def boundedDlog (x : K) (nbits : Nat) : Option Nat :=
  bsgs (if 17 < nbits then 2 ^ (nbits - 17) else 1) 0 x

/-- `y · g^j = x` with `y · g^(-i)` in the coarse index for some `i < n`: its exponent plus
`j + i`. -/
def resolve (coarse : Idx) : Nat → Nat → K → Option Nat
  | 0, _, _ => none
  | n + 1, j, y =>
    match coarse[y.lane]? with
    | some k => some (k + j)
    | none => resolve coarse n (j + 1) (y * gInv)

/-- The logarithm table of a run: the exponents announced (frame and buffer bases, resolved
lookups) and every multiple of `64` below `cover` (`top = g^cover`). -/
structure Dlog where
  noted : Idx
  coarse : Idx
  cover : Nat
  top : K

/-- The empty table. -/
def Dlog.empty : Dlog := ⟨∅, ∅, 0, 1⟩

/-- Cover the multiples of `64` up to `n`. -/
def Dlog.grow (D : Dlog) (n : Nat) : Dlog :=
  if D.cover ≤ n then
    let ⟨noted, coarse, cover, top⟩ := D
    let m := (n - cover) / 64 + 1
    ⟨noted, fill (g ^ 64) 64 m cover top coarse, cover + 64 * m, g ^ (cover + 64 * m)⟩
  else D

/-- Announce `k`: record it as the exponent of `g^k`. -/
def Dlog.note (D : Dlog) (k : Nat) : Dlog :=
  let ⟨noted, coarse, cover, top⟩ := D
  ⟨noted.insert (g ^ k).lane k, coarse, cover, top⟩

/-- The `k < bound` with `g^k = x`: announced, or within `64` above a covered multiple of `64`,
or by a bounded discrete logarithm; announced once found. -/
def Dlog.log (D : Dlog) (x : K) (bound : Nat) : Option Nat × Dlog :=
  match D.noted[x.lane]? with
  | some k => (if k < bound then some k else none, D)
  | none =>
    match (resolve D.coarse 64 0 x).orElse fun _ ↦
        boundedDlog x (log2Ceil bound) with
    | some k => if k < bound then (some k, D.note k) else (none, D)
    | none => (none, D)

/-! ## The advice -/

/-- Where a hint's run of cells starts. -/
inductive BitsDest where
  /-- Frame cells `fp + base + k`. -/
  | stack (base : Nat)
  /-- Heap cells from the pointer at `fp + ptr`. -/
  | heap (ptr : Nat)

/-- A hint, its offsets relative to `fp`. -/
inductive Hint where
  /-- Announce `fp + offset`'s address (no effect on the run). -/
  | frameAddress (offset : Nat)
  /-- Reserve `n` frames of `size` cells and `tail` more, the final, untaken call's frame, of which
  that call writes only the first `tail` cells; `n` the exponent of `[fp + stop] · startInverse`,
  its base written to `fp + ptr`. -/
  | allocFrames (ptr size stop : Nat) (startInverse : K) (tail : Nat)
  /-- Reserve `size` cells, its base written to `fp + ptr`. -/
  | alloc (ptr size : Nat)
  /-- Reserve the exponent of `[fp + size]` cells, its base written to `fp + ptr`. -/
  | allocDyn (ptr size : Nat)
  /-- Reserve `sizes[k]` cells, `k` the exponent of `[fp + sel]`, its base written to
  `fp + ptr`: a dispatched call's frame, sized by the arm it selects. -/
  | allocArm (ptr sel : Nat) (sizes : List Nat)
  /-- Write the address of `fp + cell` to `fp + ptr`. -/
  | cellAddress (ptr cell : Nat)
  /-- Pop `stream`'s next entry, of `len` words, into `fp + base + k`. -/
  | witnessStack (stream : String) (base len : Nat)
  /-- Pop `stream`'s next entry, of `len` words, into the heap from the pointer at `fp + ptr`,
  plus `lo`. -/
  | witnessHeap (stream : String) (ptr lo len : Nat)
  /-- Write `g^max(⌈log₂ v⌉, floor)` to `fp + dst`, `v` the integer of the `nbits` bits at
  `bits`. -/
  | log2Ceil (bits : BitsDest) (dst nbits floor : Nat)
  /-- Write the low `nbits` bits of `[fp + value]` to `bits`. -/
  | bitDecompose (value : Nat) (bits : BitsDest) (nbits : Nat)
  /-- Write the `nbits` bits of the exponent of `[fp + value]` to `bits`. -/
  | bitDecomposeExp (value : Nat) (bits : BitsDest) (nbits : Nat)
  /-- Write `g^d` for the `ndigits` digits `d` of `digitBits` bits of the exponent of
  `[fp + value]` (below `2^nbits`) from bit `start`, or from the exponent of `[fp + startCell]`. -/
  | digitDecomposeExp (value : Nat) (dst : BitsDest) (nbits ndigits digitBits start : Nat)
      (startCell : Option Nat)
  /-- Write `g^n` for `count` windows `n` of `width` bits of `[fp + value]` from bit `start`, to
  `dest` from cell `pos`. -/
  | windowsExp (value : Nat) (dest : BitsDest) (pos start width count : Nat)
  /-- Write the first `len` limbs of `[fp + value]` to `fp + base + j`. -/
  | fieldLimbs (value base len : Nat)
  /-- Write `[fp + value]⁻¹`, or `0`, to `fp + dst`. -/
  | inverse (value dst : Nat)
  /-- Pop `stream`'s next entry, of two words, as the next hinted `KECCAK` value
  (`hintedValue`). -/
  | keccakFree (stream : String)

/-- What a run needs besides the program and its public input: `main`'s frame size (where
allocation starts), the hints by `pc`, and the witness streams by name, each its entries in the
order the program pops them. -/
structure Advice where
  mainFrame : Nat
  hints : List (Nat × List Hint)
  streams : List (String × List (List E))

/-! ## Faults -/

/-- Why a run has no execution. -/
inductive Fault where
  | conflict (cell : Nat) (had new : E)
  | unwrittenRead (cell : Nat)
  | wildPointer (value : E)
  | notInK (what : String) (value : E)
  | notAGPower (what : String) (value : K)
  | backSolveThroughZero
  | witness (problem : String)
  | outOfMemory
  | haltOutsideMain (fp : Nat)
  | stepLimit
  | badInstruction
  /-- A `KECCAK` cell holds bits its read form pins otherwise (`keccakInput`'s guards). -/
  | keccakInput (cell : Nat)

/-! ## The memory -/

/-- A cell: unwritten, written, or in a link class. -/
inductive Cell where
  | free
  | lit (v : E)
  | cls (k : Nat)
  deriving Inhabited

/-- The write-once memory: its cells, the link classes' values and members, every link made (read
by no part of the run: a record for the proofs), and one past the highest cell accessed or reserved
(`used`). -/
structure Mem where
  cells : Array Cell
  vals : Array (Option E)
  members : Array (Array Nat)
  links : Array (Nat × Nat)
  used : Nat

/-- The value of cell `c`, if written. -/
def Mem.get (m : Mem) (c : Nat) : Option E :=
  match m.cells[c]? with
  | some (.lit v) => some v
  | some (.cls k) => (m.vals[k]?).join
  | _ => none

/-- Whether cell `c` is written. -/
def Mem.written (m : Mem) (c : Nat) : Bool := (m.get c).isSome

/-- A hint's read: an unwritten cell reads as zero. -/
def Mem.peek (m : Mem) (c : Nat) : E := (m.get c).getD 0

/-- Cover cell `c`: count it in `used`. -/
def Mem.ensure (m : Mem) (c : Nat) : Mem := { m with used := max m.used (c + 1) }

/-- Set cell `c`, growing the array. -/
def Mem.setCell (m : Mem) (c : Nat) (x : Cell) : Mem :=
  let ⟨cells, vals, members, links, used⟩ := m
  let cells := if c < cells.size then cells
    else cells ++ Array.replicate (max (c + 1) (2 * cells.size) - cells.size) .free
  ⟨cells.set! c x, vals, members, links, used⟩

/-- Write `v` to cell `c`, once: a written cell must hold `v`; a cell in a class writes the
class. -/
def Mem.put (m : Mem) (c : Nat) (v : E) : Except Fault Mem :=
  let m := m.ensure c
  match m.cells[c]? with
  | some (.lit w) => if w = v then pure m else throw (.conflict c w v)
  | some (.cls k) =>
    match (m.vals[k]?).join with
    | some w => if w = v then pure m else throw (.conflict c w v)
    | none =>
      let ⟨cells, vals, members, links, used⟩ := m
      pure ⟨cells, vals.set! k (some v), members, links, used⟩
  | _ => pure (m.setCell c (.lit v))

/-- An instruction's read: a written cell's value. -/
def Mem.read (m : Mem) (c : Nat) : Except Fault E :=
  match m.get c with
  | some v => pure v
  | none => throw (.unwrittenRead c)

/-- Move class `j`'s cells into class `i`. -/
def Mem.merge (m : Mem) (i j : Nat) : Mem :=
  let ⟨cells, vals, members, links, used⟩ := m
  let js := members[j]?.getD #[]
  let cells := js.foldl (fun cs c ↦ match cs[c]? with
    | some (.cls k) => if k = j then cs.set! c (.cls i) else cs
    | _ => cs) cells
  ⟨cells, vals, (members.set! j #[]).modify i (· ++ js), links, used⟩

/-- Add the unwritten cell `c` to class `i`. -/
def Mem.join (m : Mem) (c i : Nat) : Mem :=
  let ⟨cells, vals, members, links, used⟩ := m.setCell c (.cls i)
  ⟨cells, vals, members.modify i (·.push c), links, used⟩

/-- Link the unwritten cells `a` and `b`, the smaller class into the larger. -/
def Mem.link (m : Mem) (a b : Nat) : Mem :=
  let ⟨cells, vals, members, links, used⟩ := m
  let m : Mem := ⟨cells, vals, members, links.push (a, b), max used (max a b + 1)⟩
  match m.cells[a]?, m.cells[b]? with
  | some (.cls i), some (.cls j) =>
    if i = j then m
    else if (m.members[j]?.getD #[]).size ≤ (m.members[i]?.getD #[]).size then m.merge i j
    else m.merge j i
  | some (.cls i), _ => m.join b i
  | _, some (.cls j) => m.join a j
  | _, _ =>
    let ⟨cells, vals, members, links, used⟩ := m
    let k := vals.size
    (Mem.join ⟨cells, vals.push none, members.push #[], links, used⟩ a k).join b k

/-! ## The run -/

/-- An instruction, its operands as offsets: `o = g^offset`. A `KECCAK`'s thirteen cells and its
first output cell, from `fp`. -/
inductive Op where
  | xor (a b c : Nat)
  | mul (a b c : Nat)
  | set (o : Nat) (k : E)
  | deref (o1 o2 o3 : Nat) (mode : DerefMode)
  | jump (c d f : Nat)
  | keccak (ins : Array Nat) (out : Nat) (imm : K) (flags : KeccakFlags)

/-- An operand's offset. -/
def offOf (o : K) : Option Nat := boundedDlog o 28

/-- An instruction's offsets. -/
def decode : LeanIsaInstruction → Option Op
  | .xor a b c => return .xor (← offOf a) (← offOf b) (← offOf c)
  | .mulNative a b c => return .mul (← offOf a) (← offOf b) (← offOf c)
  | .setConstant o k => return .set (← offOf o) k
  | .deref o1 o2 o3 mode => return .deref (← offOf o1) (← offOf o2) (← offOf o3) mode
  | .jump c d f => return .jump (← offOf c) (← offOf d) (← offOf f)
  | .keccak om orun ob8 ocap oout imm flags => do
    let ins ← (List.finRange 13).mapM fun c ↦ offOf (keccakCellOffset om orun ob8 ocap c)
    return .keccak ins.toArray (← offOf oout) imm flags

/-- The program and advice, tabulated. -/
structure Ctx where
  ops : Array Op
  hints : Array (List Hint)
  streams : Std.HashMap String (Array (List E))

/-- The state of a run: besides the memory and the registers, the hinted values the `KECCAK` steps
so far took, in run order, each with its step's `pc` and `fp`, and the hinted entry the next
`KECCAK` that takes one takes. -/
structure St where
  mem : Mem
  dl : Dlog
  pc : Nat
  fp : Nat
  nextFree : Nat
  cursor : Std.HashMap String Nat
  steps : Nat
  keccakFree : Array (Nat × Nat × Vector UInt8 18)
  free : Option (E × E)

/-- Cell `base + off`, if below `maxCells`. -/
def cellAt (base off : Nat) : Except Fault Nat :=
  if base + off < maxCells then pure (base + off) else throw .outOfMemory

/-- The first of the `len` cells from `base + off`, if they lie below `maxCells`. -/
def runAt (base off len : Nat) : Except Fault Nat :=
  if base + off + len ≤ maxCells then pure (base + off) else throw .outOfMemory

/-- A word in `K`, or `notInK`. -/
def inK (what : String) (v : E) : Except Fault K :=
  if v.limb 1 = 0 then pure (v.limb 0) else throw (.notInK what v)

/-- A word as the integer `limb 0 + 2^64 · limb 1`. -/
def wordNat (v : E) : Nat := (v.limb 0).lane.toNat + 2 ^ 64 * (v.limb 1).lane.toNat

/-- `0` or `1` as a word. -/
def bitWord (b : Bool) : E := if b then 1 else 0

/-- The empty memory. -/
def Mem.empty : Mem := ⟨#[], #[], #[], #[], 0⟩

/-- Change the memory, taking it out of the state first so that it is changed in place. -/
@[inline] def St.withMem (s : St) (f : Mem → Except Fault Mem) : Except Fault St := do
  let mem := s.mem
  let s := { s with mem := .empty }
  pure { s with mem := ← f mem }

/-- `Dlog.log` on the state's table, changed in place. -/
@[inline] def St.log (s : St) (x : K) (bound : Nat) : Option Nat × St :=
  let dl := s.dl
  let s := { s with dl := .empty }
  let (k, dl) := dl.log x bound
  (k, { s with dl })

/-- `Dlog.log`, failing with `fault` where there is no logarithm. -/
@[inline] def St.logOr (s : St) (x : K) (bound : Nat) (fault : Fault) : Except Fault (Nat × St) :=
  match s.log x bound with
  | (some k, s) => pure (k, s)
  | (none, _) => throw fault

/-- The cell a `DEREF` through pointer `p` reads at offset `o`: the `a < maxCells` with
`g^a = p · g^o`, unique since logarithms below `maxCells` are. It is `b + o` when `p = g^b` with
`b + o < maxCells` (an allocation notes `b`), else the product's logarithm. -/
def St.derefCell (s : St) (p : K) (o : Nat) (fault : Fault) : Except Fault (Nat × St) :=
  match s.log p maxCells with
  | (some b, s') =>
    if b + o < maxCells then pure (b + o, s') else s'.logOr (p * g ^ o) maxCells fault
  | (none, _) => s.logOr (p * g ^ o) maxCells fault

/-- Write `vs` from cell `b`. -/
def putRun (b : Nat) (vs : List E) (m : Mem) : Except Fault Mem :=
  vs.zipIdx.foldlM (fun m (v, k) ↦ m.put (b + k) v) m

/-- The base of a heap run: the exponent of the pointer at cell `c`. -/
def heapBase (s : St) (c : Nat) (what : String) : Except Fault (Nat × St) := do
  let p ← inK what (s.mem.peek c)
  s.logOr p maxCells (.notAGPower what p)

/-- Where a hint's run of `len` cells starts. -/
def bitsBase (s : St) (d : BitsDest) (len : Nat) (what : String) : Except Fault (Nat × St) :=
  match d with
  | .stack base => return (← runAt s.fp base len, s)
  | .heap ptr => do
    let (b, s) ← heapBase s (← cellAt s.fp ptr) what
    return (← runAt b 0 len, s)

/-- The exponent of a word below `2^nbits`, by a bounded discrete logarithm. -/
def expOf (what : String) (v : E) (nbits : Nat) : Except Fault Nat := do
  let x ← inK what v
  match boundedDlog x nbits with
  | some n => pure n
  | none => throw (.notAGPower what x)

/-- Reserve `size` cells, their base written to `fp + ptr` once; the last below `maxCells`. -/
def allocate (s : St) (ptr size : Nat) : Except Fault St := do
  let cell ← cellAt s.fp ptr
  let base := s.nextFree
  let next := base + size
  if maxCells < next then throw .outOfMemory
  let s ← s.withMem fun m ↦
    (if base < next then m.ensure (next - 1) else m).put cell (ofK (g ^ base))
  let dl := s.dl
  let s := { s with dl := .empty }
  pure { s with nextFree := next, dl := (dl.grow next).note base }

/-- Pop stream `name`'s next entry, of `len` words. -/
def pop (C : Ctx) (s : St) (name : String) (len : Nat) : Except Fault (List E × St) := do
  let some entries := C.streams[name]? | throw (.witness s!"no witness stream `{name}`")
  let i := s.cursor.getD name 0
  let some e := entries[i]? | throw (.witness s!"witness stream `{name}` exhausted")
  if e.length ≠ len then
    throw (.witness s!"witness `{name}` entry {i}: length {e.length}, not {len}")
  let cursor := s.cursor
  let s := { s with cursor := ∅ }
  pure (e, { s with cursor := cursor.insert name (i + 1) })

/-- Run a hint. -/
def runHint (C : Ctx) (s : St) : Hint → Except Fault St
  | .frameAddress offset => do
    let c ← cellAt s.fp offset
    let dl := s.dl
    let s := { s with dl := .empty }
    pure { s with dl := dl.note c }
  | .alloc ptr size => allocate s ptr size
  | .allocDyn ptr size => do
    let sz ← inK "HeapBuf size" (s.mem.peek (← cellAt s.fp size))
    let (n, s) ← s.logOr sz maxCells (.notAGPower "HeapBuf size" sz)
    allocate s ptr n
  | .allocArm ptr sel sizes => do
    let x ← inK "dispatch selector" (s.mem.peek (← cellAt s.fp sel))
    let (k, s) ← s.logOr x maxCells (.notAGPower "dispatch selector" x)
    let some n := sizes[k]? | throw (.notAGPower "dispatch selector" x)
    allocate s ptr n
  | .cellAddress ptr cell => do
    let c ← cellAt s.fp cell
    let p ← cellAt s.fp ptr
    s.withMem (·.put p (ofK (g ^ c)))
  | .allocFrames ptr size stop startInverse tail => do
    let span := (← inK "loop bound" (s.mem.peek (← cellAt s.fp stop))) * startInverse
    if span = 0 then throw (.notAGPower "loop bound" span)
    let (n, s) ← s.logOr span maxCells (.notAGPower "loop bound" span)
    allocate s ptr (size * n + tail)
  | .witnessStack name base len => do
    let b ← runAt s.fp base len
    let (v, s) ← pop C s name len
    s.withMem (putRun b v)
  | .witnessHeap name ptr lo len => do
    let (h, s) ← heapBase s (← cellAt s.fp ptr) "hint_witness heap pointer"
    let b ← runAt h lo len
    let (v, s) ← pop C s name len
    s.withMem (putRun b v)
  | .log2Ceil bits dst nbits floor => do
    let (b, s) ← bitsBase s bits nbits "log2_ceil pointer"
    let word := (List.range nbits).foldl
      (fun w j ↦ if s.mem.peek (b + j) = 0 then w else w + 2 ^ j) 0
    let cl := if word ≤ 1 then 0 else Nat.log2 (word - 1) + 1
    let d ← cellAt s.fp dst
    s.withMem (·.put d (ofK (g ^ max cl floor)))
  | .bitDecompose value bits nbits => do
    let v := wordNat (s.mem.peek (← cellAt s.fp value))
    let (b, s) ← bitsBase s bits nbits "decompose pointer"
    s.withMem (putRun b ((List.range nbits).map fun j ↦ bitWord (v.testBit j)))
  | .bitDecomposeExp value bits nbits => do
    let n ← expOf "hint_decompose_bits_exponent value" (s.mem.peek (← cellAt s.fp value)) nbits
    let (b, s) ← bitsBase s bits nbits "hint_decompose_bits_exponent pointer"
    s.withMem (putRun b ((List.range nbits).map fun j ↦ bitWord (n.testBit j)))
  | .windowsExp value dest pos start width count => do
    let v := wordNat (s.mem.peek (← cellAt s.fp value))
    let (b, s) ← bitsBase s dest (pos + count) "windows pointer"
    let window (i : Nat) : Nat := (v >>> (start + i * width)) % 2 ^ width
    s.withMem (putRun (b + pos) ((List.range count).map fun i ↦ ofK (g ^ window i)))
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => do
    let n ← expOf "hint_decompose_digits_exponent value" (s.mem.peek (← cellAt s.fp value)) nbits
    let st ← match startCell with
      | none => pure start
      | some c => expOf "hint_decompose_digits_exponent start" (s.mem.peek (← cellAt s.fp c)) 7
    let (b, s) ← bitsBase s dst ndigits "hint_decompose_digits_exponent pointer"
    let digit (j : Nat) : Nat :=
      let at' := st + digitBits * j
      if 128 ≤ at' then 0 else (n >>> at') % 2 ^ digitBits
    s.withMem (putRun b ((List.range ndigits).map fun j ↦ ofK (g ^ digit j)))
  | .fieldLimbs value base len => do
    let v := s.mem.peek (← cellAt s.fp value)
    let b ← runAt s.fp base len
    s.withMem (putRun b ((List.range len).map fun j ↦ ofK (if j = 0 then v.limb 0 else v.limb 1)))
  | .inverse value dst => do
    let v := s.mem.peek (← cellAt s.fp value)
    let d ← cellAt s.fp dst
    s.withMem (·.put d (if v = 0 then 0 else v⁻¹))
  | .keccakFree name => do
    let (v, s) ← pop C s name 2
    pure { s with free := some (v.getD 0 0, v.getD 1 0) }

/-- A `KeccakFree` entry `(a, b)` as a hinted value of `bytes` bytes (`18`, an encoding's counter
`4`): the first `18` of its `32` bytes, `a`'s first; none if a byte past the first `bytes` is not
zero. -/
def hintedValue (a b : E) (bytes : Nat) : Option (Vector UInt8 18) :=
  let all := a.toBytes ++ b.toBytes
  if (all.drop bytes).all (· == 0) then some (Vector.ofFn fun i : Fin 18 ↦ all.getD i.val 0)
  else none

/-- Execute an instruction: fill the cells its relation determines, then check it. -/
def runOp (C : Ctx) (s : St) : Op → Except Fault St
  | .xor a b c => do
    let (ca, cb, cc) := (← cellAt s.fp a, ← cellAt s.fp b, ← cellAt s.fp c)
    let v := (← s.mem.read ca) + (← s.mem.read cb)
    let s ← s.withMem fun m ↦ return ((← m.put cc v).ensure ca).ensure cb
    pure { s with pc := s.pc + 1 }
  | .mul a b c => do
    let (ca, cb, cc) := (← cellAt s.fp a, ← cellAt s.fp b, ← cellAt s.fp c)
    -- A `MUL` whose result is written and one operand not solves for that operand.
    let s ← s.withMem fun m ↦ do
      let m ← if m.written cc && m.written ca != m.written cb then do
          let (known, unknown) := if m.written ca then (ca, cb) else (cb, ca)
          let vk := m.peek known
          if vk = 0 then throw .backSolveThroughZero
          m.put unknown (m.peek cc * vk⁻¹)
        else pure m
      let v := (← m.read ca) * (← m.read cb)
      return ((← m.put cc v).ensure ca).ensure cb
    pure { s with pc := s.pc + 1 }
  | .set o k => do
    let c ← cellAt s.fp o
    let s ← s.withMem (·.put c k)
    pure { s with pc := s.pc + 1 }
  | .deref o1 o2 o3 mode => do
    let a1 ← cellAt s.fp o1
    let p ← s.mem.read a1
    if p.limb 1 ≠ 0 then throw (.wildPointer p)
    let (a2, s) ← s.derefCell (p.limb 0) o2 (.wildPointer p)
    let a3 ← cellAt s.fp o3
    let (pc, fp) := (s.pc, s.fp)
    let s ← s.withMem fun m ↦ do
      let m ← match mode with
        | .cell =>
          if m.written a2 then m.put a3 (m.peek a2)
          else if m.written a3 then m.put a2 (m.peek a3)
          else pure (m.link a2 a3)
        | .pc => m.put a2 (ofK (g ^ (pc + 2)))
        | .fp => m.put a2 (ofK (g ^ fp))
      return ((m.ensure a1).ensure a2).ensure a3
    pure { s with pc := pc + 1 }
  | .jump c d f => do
    let (ac, ad, af) := (← cellAt s.fp c, ← cellAt s.fp d, ← cellAt s.fp f)
    let vc ← inK "JUMP condition" (← s.mem.read ac)
    let vd ← inK "JUMP target" (← s.mem.read ad)
    let vf ← inK "JUMP fp" (← s.mem.read af)
    let s ← s.withMem fun m ↦ return ((m.ensure ac).ensure ad).ensure af
    if vc = 0 then return { s with pc := s.pc + 1 }
    let (pc, s) ← s.logOr vd C.ops.size (.notAGPower "JUMP target" vd)
    let (fp, s) ← s.logOr vf maxCells (.notAGPower "JUMP fp" vf)
    pure { s with pc, fp }
  | .keccak ins out imm f => do
    -- The cells the flags access, each one's address then its word; an unread one `0`.
    let input ← (List.finRange 13).mapM fun c ↦ do
      if f.unread c then pure (0, 0) else
        let cell ← cellAt s.fp (ins.getD c.val 0)
        pure (cell, ← s.mem.read cell)
    let cellNo (c : Nat) : Nat := (input.getD c (0, 0)).1
    let read := (List.finRange 13).filter fun c ↦ !f.unread c
    let cellOf (c : Fin 13) : E := (input.getD c.val (0, 0)).2
    let (v, s) ← if f.free then
        match s.free with
        | some (a, b) =>
          let bytes := if f.enc then 4 else 18
          match hintedValue a b bytes with
          | some v => pure (v, { s with free := none })
          | none => throw (.witness s!"a KECCAK's hinted value sets a bit past its {bytes} bytes")
        | none => throw (.witness "a KECCAK with no hinted value")
      else pure (Vector.replicate 18 0, s)
    -- The cell named: a stream write's cell `0`, `dig`'s cell `1`, the other flags' cell `4`.
    let some input := keccakInput f cellOf imm v.toList
      | throw (.keccakInput (cellNo (if f.sw.isSome then 0 else if f.dig then 1 else 4)))
    let output := keccakF1600 input
    let base ← cellAt s.fp out
    let writes ← if f.st then
        (List.finRange 13).mapM fun c ↦ do
          pure (← cellAt s.fp (out + c.val), cellsOfState output f.outOdd c)
      else match f.sw with
      | some c => do
        let next ← cellAt s.fp (out + 1)
        let bytes := (s.mem.peek base).toBytes ++ (s.mem.peek next).toBytes
        let bytes := bytes.take (2 * c.val) ++ outputValue output ++ bytes.drop (2 * c.val + 18)
        let word (i : Nat) : K := K.ofLane (Protocol.KeccakHash.littleEndianLane bytes i)
        pure [(base, E.ofLimbs (word 0) (word 1)), (next, E.ofLimbs (word 2) (word 3))]
      | none => do
        let w0 := if f.w0 then [(base, firstOutputCell output)] else []
        let w1 ← if f.w1 then do pure [(← cellAt s.fp (out + 1), secondOutputCell f.trunc output)]
          else pure []
        pure (w0 ++ w1)
    let s ← s.withMem fun m ↦ do
      let m ← writes.foldlM (fun m (c, v) ↦ m.put c v) m
      return (read.map (cellNo ·.val) ++ writes.map (·.1)).foldl Mem.ensure m
    let keccakFree := if f.free then s.keccakFree.push (s.pc, s.fp, v) else s.keccakFree
    pure { s with pc := s.pc + 1, keccakFree }

/-- One step: the hints at `pc`, then its instruction. The fetch cannot fail, since `loop` steps
only at a `pc` within the program. -/
def step (C : Ctx) (s : St) : Except (Nat × Fault) St := do
  let pc := s.pc
  let s ← ((C.hints[pc]?.getD []).foldlM (runHint C) s).mapError (pc, ·)
  let some op := C.ops[pc]? | throw (pc, .badInstruction)
  let s ← (runOp C s op).mapError (pc, ·)
  pure { s with steps := s.steps + 1 }

/-- Run until the halting state (`pc` the last slot, `fp = 0`), at most `n` more steps. -/
def loop (C : Ctx) : Nat → St → Except (Nat × Fault) St
  | n, s =>
    let ending := C.ops.size - 1
    if s.pc = ending ∧ s.fp = 0 then pure s
    else if ending < s.pc then throw (ending, .haltOutsideMain s.fp)
    else match n with
      | 0 => throw (s.pc, .stepLimit)
      | n + 1 => do loop C n (← step C s)

/-- The program tabulated: its instructions decoded, its hints by `pc`, its streams by name. -/
def Ctx.of (prog : LeanIsaProgram) (adv : Advice) : Except (Nat × Fault) Ctx := do
  let ops ← (List.finRange (2 ^ prog.logSize)).mapM fun i ↦
    (decode (prog.instructions i)).elim (throw (i.val, .badInstruction)) pure
  let hints := adv.hints.foldl (fun hs (pc, h) ↦ hs.setIfInBounds pc h)
    (Array.replicate (2 ^ prog.logSize) [])
  pure ⟨ops.toArray, hints, Std.HashMap.ofList (adv.streams.map fun (n, es) ↦ (n, es.toArray))⟩

/-- The final memory image: a written cell's value, zero elsewhere, over the least power of two
covering `used`. -/
def Mem.image (m : Mem) : (κ : Nat) × MemoryImage κ :=
  ⟨Nat.log2 m.used.nextPowerOfTwo, fun i ↦ m.peek i.val⟩

/-- The executor on the tabulated program `C` (`Ctx.of prog adv`): the run from the empty memory,
the public input written. The public input's writes to the empty memory cannot fail; they are
checked as any write is. -/
def executeIn (C : Ctx) (prog : LeanIsaProgram) (input : PublicInput) (adv : Advice) :
    Except (Nat × Fault) (Execution prog) := do
  if maxCells ≤ adv.mainFrame then throw (0, .outOfMemory)
  let mem : Mem := ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩
  let mem ← ((mem.put 0 input.word0).bind (·.put 1 input.word1)).mapError (0, ·)
  let s ← loop C maxSteps ⟨mem, Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0,
    adv.mainFrame, ∅, 0, #[], none⟩
  let ⟨κ, img⟩ := s.mem.image
  pure ⟨κ, img, s.steps, s.keccakFree.toList.map fun (pc, fp, v) ↦ (⟨g ^ pc, g ^ fp⟩, v)⟩

/-- **The executor**: run `prog` on `input` with `adv` (`executeIn` on the tabulated program);
the execution, or the `pc` and fault it failed at. -/
def execute (prog : LeanIsaProgram) (input : PublicInput) (adv : Advice) :
    Except (Nat × Fault) (Execution prog) := do
  executeIn (← Ctx.of prog adv) prog input adv

end LeanVM.Prover.Exec
