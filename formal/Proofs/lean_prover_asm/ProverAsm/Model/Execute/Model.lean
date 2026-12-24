module

public import Spec.Prover.Execute

/-!
# A model of `cpu/execute.rs`: the serial executor

The Rust-shaped model of the write-once interpreter of
`crates/prover/lean_vm_core/src/cpu/execute.rs` at leanVM commit `2905b462a7`, on its serial path:
`execute_once` (`execute.rs:820`) with `segments = false`, which runs `walk::<Mem>`
(`execute.rs:938`) to its end. `ProverAsm.Model.Execute.Equiv` proves it computes
`LeanVM.Prover.Exec.execute` (`formal/Spec/Prover/Execute.lean`).

What the model keeps of the Rust:

* `Mem` (`execute.rs:536`): the cells as a function from the index (the pages hold them; `pages`
  counts the pages reserved), each a word, an access count and a write state (`Cell`,
  `execute.rs:96`); `used`; the highest count; the links a `DEREF` made, cell by cell, as
  adjacency lists (`links`); the cells an instruction read unwritten (`unwrittenReads`); and the
  g-power table. A write to a linked cell spreads to its links by the depth-first walk of
  `Mem::spread` (`execute.rs:622`), whose stack is a list, its top the head.
* `walk` (`execute.rs:938`): the checks at the head of the loop, the hints of a `pc`
  (`runHint`), the cover of the g-powers the step may index, the bytecode count, and the
  instruction (`runOp`). Its loop is a recursion on the steps left, which the step limit bounds.
* `execute_once` (`executeOnce`): its checks, the memory it seeds, and the execution it returns.

What it leaves to other models, as parameters or as the statement's own functions:

* The g-power table `GPow` (`hints.rs:38`) is a type with its operations (`GPowTable`); what the
  equivalence assumes of it is `LawfulGPowTable`: `pow` after a `note` or a `grow_to` is the power,
  and `log_below` is the discrete logarithm below its bound (`dlogBelow`), under an invariant the
  operations keep, at indices below `MAX_INDEX`.
* The hint decoding: the `Plan` (`execute.rs:330`) is given, with the hints of each `pc`, each
  paired with the index of the stream it pops, and the streams `Plan::new` resolved from the
  witness by name. `bounded_dlog` (`hints.rs:244`) is the statement's `boundedDlog`, of which it
  is a transcription.
* `isa::keccak_input`, `keccak_f`, `isa::cells_of_state` and `isa::place_value`
  (`crates/isa/src/keccak.rs`) are the statement's `keccakInput`, `keccakF1600`, `cellsOfState`
  and the placed write's bytes (`placeValue`).
* The rows (`RowSet`, `cpu/trace.rs`) and the profile: the model records no row. It keeps the
  access counts and the bytecode counts, and the lanes each `KECCAK` reads (`keccak_steps`).
* A fault's report: the site, the hint's name and the messages' text.

Integers are `Nat`: the Rust's `u32` arithmetic on cells does not wrap below `MAX_CELLS`, and its
`u64` checks (`run_at`) are `Nat` comparisons. The one `u32` overflow the Rust checks,
`AllocFrames`' `checked_mul` and `checked_add`, is a comparison with `2^32`. The model is the
release build's behaviour where the Rust does not panic: an `assert!` of a hint's shape, a shift by
`128` or more, an index past a table, a `pc` past `MAX_INDEX`.
-/

namespace ProverAsm.Model.Execute

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## Limits -/

/-- `PAGE_LOG` (`execute.rs:80`). -/
def pageLog : Nat := 16

/-- `PAGE` (`execute.rs:81`). -/
def page : Nat := 2 ^ pageLog

/-- `MAX_CELLS` (`hints.rs:10`): `1 << (MAX_STACKED_LOG - 2)` with `MAX_STACKED_LOG = 30`. -/
def maxCells : Nat := 2 ^ 28

/-- `MAX_INDEX` (`hints.rs:14`): `1 << MAX_LOG_BYTECODE` with `MAX_LOG_BYTECODE = 30`. -/
def maxIndex : Nat := 2 ^ 30

/-- Cells index the g-power table. -/
theorem maxCells_le_maxIndex : maxCells ≤ maxIndex := Nat.pow_le_pow_right (by decide) (by decide)

/-- `MAX_STEPS` (`execute.rs:206`), with `MAX_STACKED_LOG = 30`, `MIN_COMMITTED_COLUMNS = 8` and
`ROW_CELLS = 30`. -/
def maxSteps : Nat := min (2 ^ 30 / 8) ((2 ^ 32 - 2) / 30)

/-! ## Faults -/

/-- `Fault::Witness`'s problems (`execute.rs:272`). -/
inductive WitnessFault where
  | missing
  | exhausted
  | length
  | givenTwice

/-- `Fault` (`execute.rs:170`), without the names and messages it reports. -/
inductive Fault where
  | conflict (cell : Nat) (had new : E)
  | wildPointer (value : E)
  | notInK (value : E)
  | notAGPower (value : K)
  | backSolveThroughZero
  | witness (problem : WitnessFault)
  | outOfMemory
  | haltOutsideMain (fp : Nat)
  | stepLimit
  | keccakInput

/-- `ExecError` (`execute.rs:160`): the `pc` and the fault, without the site. -/
structure ExecError where
  pc : Nat
  fault : Fault

/-! ## The g-power table -/

/-- `g^k = x` for the least `k < bound`: the discrete logarithm below `bound`, unique when `bound`
is at most `g`'s order. -/
def dlogBelow (x : K) (bound : Nat) : Option Nat := (List.range bound).find? fun k ↦ g ^ k == x

/-- The operations of the g-power table `GPow` (`hints.rs:38`) the interpreter calls. -/
class GPowTable (T : Type) where
  /-- `GPow::new` (`hints.rs:121`). -/
  new : Nat → T
  /-- `GPow::note` (`hints.rs:171`). -/
  note : T → Nat → T
  /-- `GPow::grow_to` (`hints.rs:152`). -/
  growTo : T → Nat → T
  /-- `GPow::pow` (`hints.rs:146`). -/
  pow : T → Nat → K
  /-- `GPow::log_below` (`hints.rs:187`). -/
  logBelow : T → K → Nat → Option Nat × T

/-- What the executor's model assumes of the g-power table: an invariant its operations keep, at
indices below `MAX_INDEX`, under which `pow` after a `note` or a `grow_to` of the index is the
power and `log_below` is `dlogBelow`. -/
class LawfulGPowTable (T : Type) [GPowTable T] where
  Inv : T → Prop
  inv_new {n : Nat} : n < maxIndex → Inv (GPowTable.new n)
  inv_note {t : T} {k : Nat} : Inv t → k < maxIndex → Inv (GPowTable.note t k)
  inv_growTo {t : T} {k : Nat} : Inv t → k < maxIndex → Inv (GPowTable.growTo t k)
  inv_logBelow {t : T} {x : K} {bound : Nat} : Inv t → bound ≤ maxIndex →
    Inv (GPowTable.logBelow t x bound).2
  pow_note {t : T} {k : Nat} : Inv t → k < maxIndex → GPowTable.pow (GPowTable.note t k) k = g ^ k
  pow_growTo {t : T} {k : Nat} : Inv t → k < maxIndex →
    GPowTable.pow (GPowTable.growTo t k) k = g ^ k
  logBelow_fst {t : T} {x : K} {bound : Nat} : Inv t → bound ≤ maxIndex →
    (GPowTable.logBelow t x bound).1 = dlogBelow x bound

/-! ## The memory -/

/-- `State` (`execute.rs:84`): a cell's write state. -/
inductive CellState where
  | unwritten
  | linked
  | written
  deriving DecidableEq

/-- `Cell` (`execute.rs:96`): a word, its access count, its write state. -/
structure Cell where
  word : E
  count : Nat
  state : CellState
  deriving DecidableEq

/-- `Cell::UNWRITTEN` (`execute.rs:104`): all zero. -/
def Cell.unwritten : Cell := ⟨0, 0, .unwritten⟩

/-- `Mem` (`execute.rs:536`): the cells (`pages` pages of `PAGE` hold them), one past the highest
cell accessed or reserved, the highest access count, the links, the cells read unwritten, and the
g-power table. -/
structure Mem (T : Type) where
  cells : Nat → Cell
  pages : Nat
  used : Nat
  counts : Nat
  links : Nat → List Nat
  unwrittenReads : Array Nat
  g : T

namespace Mem

variable {T : Type}

/-- The memory `execute_once` starts from (`execute.rs:838`). -/
def new (g : T) : Mem T := ⟨fun _ ↦ .unwritten, 0, 0, 0, fun _ ↦ [], #[], g⟩

/-- `Mem::reserve` (`execute.rs:567`): pages up to the one holding `upto`. -/
def reserve (m : Mem T) (upto : Nat) : Mem T := { m with pages := max m.pages (upto / page + 1) }

/-- `Mem::grow` (`execute.rs:561`). -/
def grow (m : Mem T) (idx : Nat) : Mem T := ({ m with used := idx + 1 } : Mem T).reserve idx

/-- `Machine::ensure` for `Mem` (`execute.rs:661`): cover cell `idx`. -/
def ensure (m : Mem T) (idx : Nat) : Mem T := if m.used ≤ idx then m.grow idx else m

/-- Replace cell `c`. -/
def setCell (m : Mem T) (c : Nat) (x : Cell) : Mem T :=
  { m with cells := fun i ↦ if i = c then x else m.cells i }

/-- Replace cell `c`'s links. -/
def setLinks (m : Mem T) (c : Nat) (l : List Nat) : Mem T :=
  { m with links := fun i ↦ if i = c then l else m.links i }

/-- `Mem::covered` (`execute.rs:589`). -/
def covered (m : Mem T) (c : Nat) : Option Cell := if c < m.used then some (m.cells c) else none

/-- `Mem::is_written` (`execute.rs:599`). -/
def isWritten (m : Mem T) (c : Nat) : Bool :=
  match m.covered c with
  | some x => x.state == .written
  | none => false

/-- `Mem::word` (`execute.rs:603`): a hint's read. -/
def word (m : Mem T) (c : Nat) : E :=
  match m.covered c with
  | some x => x.word
  | none => 0

/-- `Mem::store` (`execute.rs:608`): `put` on one cell; whether it was linked. -/
def store (m : Mem T) (c : Nat) (v : E) : Except Fault (Bool × Mem T) :=
  let m := m.ensure c
  let x := m.cells c
  if x.state = .written ∧ x.word ≠ v then throw (.conflict c (m.word c) v)
  else pure (x.state == .linked, m.setCell c { x with word := v, state := .written })

/-- One pass of `Mem::spread`'s inner loop (`execute.rs:626`): store `v` in the cells `ps`,
pushing those that were linked. -/
def spreadTo (v : E) : List Nat → List Nat × Mem T → Except Fault (List Nat × Mem T)
  | [], acc => pure acc
  | p :: ps, (todo, m) => do
    let (linked, m) ← m.store p v
    spreadTo v ps (if linked then p :: todo else todo, m)

/-- `Mem::spread`'s loop (`execute.rs:624`), on at most `n` more cells of its stack. -/
def spreadLoop (v : E) : Nat → List Nat → Mem T → Except Fault (Mem T)
  | 0, _, m => pure m
  | _ + 1, [], m => pure m
  | n + 1, c :: todo, m => do
    let (todo, m) ← spreadTo v (m.links c) (todo, m.setLinks c [])
    spreadLoop v n todo m

/-- `Mem::spread` (`execute.rs:622`): carry `v` from cell `c` to every cell linked to it. Each
pass takes a cell off the stack and pushes only cells that were linked, which it writes, so `used + 1`
passes cover the stack. -/
def spread (m : Mem T) (c : Nat) (v : E) : Except Fault (Mem T) := spreadLoop v (m.used + 1) [c] m

/-- `Machine::put` for `Mem` (`execute.rs:688`): write-once store, carried to every cell linked to
this one. -/
def put (m : Mem T) (c : Nat) (v : E) : Except Fault (Mem T) := do
  let (linked, m) ← m.store c v
  if linked then m.spread c v else pure m

/-- One direction of `Mem::link` (`execute.rs:633`). -/
def linkTo (m : Mem T) (x y : Nat) : Mem T :=
  let m := m.ensure x
  let m := if (m.cells x).state = .unwritten then m.setCell x { m.cells x with state := .linked }
    else m
  m.setLinks x (m.links x ++ [y])

/-- `Mem::link` (`execute.rs:633`). -/
def link (m : Mem T) (a b : Nat) : Mem T := (m.linkTo a b).linkTo b a

/-- `Machine::read` for `Mem` (`execute.rs:674`): an instruction's read, the word and the count
before it; an unwritten cell reads as zero, which is then written there, and is recorded. -/
def read (m : Mem T) (c : Nat) : E × Nat × Mem T :=
  let m := m.ensure c
  let x := m.cells c
  let m := m.setCell c { x with state := .written, count := x.count + 1 }
  let m := { m with counts := max m.counts (x.count + 1) }
  let m := if x.state = .written then m else { m with unwrittenReads := m.unwrittenReads.push c }
  (x.word, x.count, m)

/-- `Machine::bump` for `Mem` (`execute.rs:697`): the count before it, which it advances. -/
def bump (m : Mem T) (c : Nat) : Nat × Mem T :=
  let m := m.ensure c
  let x := m.cells c
  (x.count, { m.setCell c { x with count := x.count + 1 } with counts := max m.counts (x.count + 1) })

/-- `Machine::put_counted` (`execute.rs:524`). -/
def putCounted (m : Mem T) (c : Nat) (v : E) : Except Fault (Nat × Mem T) := do
  let m ← m.put c v
  pure (m.bump c)

/-- `Machine::deref_cell` for `Mem` (`execute.rs:708`): carry a written side to the other, or link
two unwritten sides. -/
def derefCell (m : Mem T) (a2 a3 : Nat) : Except Fault (Mem T) :=
  if m.isWritten a2 then m.put a3 (m.word a2)
  else if m.isWritten a3 then m.put a2 (m.word a3)
  else pure (m.link a2 a3)

variable [GPowTable T]

/-- `Machine::g_note` for `Mem`. -/
def gNote (m : Mem T) (k : Nat) : Mem T := { m with g := GPowTable.note m.g k }

/-- `Machine::g_grow` for `Mem`. -/
def gGrow (m : Mem T) (k : Nat) : Mem T := { m with g := GPowTable.growTo m.g k }

/-- `Machine::g_pow` for `Mem`. -/
def gPow (m : Mem T) (k : Nat) : K := GPowTable.pow m.g k

/-- `Machine::g_log_below` for `Mem`. -/
def gLogBelow (m : Mem T) (x : K) (bound : Nat) : Option Nat × Mem T :=
  let (k, g) := GPowTable.logBelow m.g x bound
  (k, { m with g })

/-- `g_log_below`, or `fault` where there is no logarithm (`ok_or_else` at its call sites). -/
def gLogOr (m : Mem T) (x : K) (bound : Nat) (fault : Fault) : Except Fault (Nat × Mem T) :=
  match m.gLogBelow x bound with
  | (some k, m) => pure (k, m)
  | (none, _) => throw fault

end Mem

/-! ## Cells and words -/

/-- `in_k` (`execute.rs:262`), through `F192::as_base`. -/
def inK (v : E) : Except Fault K := if v.c1 = 0 ∧ v.c2 = 0 then pure v.c0 else throw (.notInK v)

/-- `run_at` (`execute.rs:737`): the first of the `len` cells from `base + offset`, if they lie
below `MAX_CELLS`. -/
def runAt (base offset len : Nat) : Except Fault Nat :=
  if base + offset + len ≤ maxCells then pure (base + offset) else throw .outOfMemory

/-- `cell_at` (`execute.rs:732`). -/
def cellAt (base offset : Nat) : Except Fault Nat := runAt base offset 1

/-- `heap_base` (`execute.rs:726`): the exponent of the pointer at `cell`. -/
def heapBase {T : Type} [GPowTable T] (m : Mem T) (cell : Nat) : Except Fault (Nat × Mem T) := do
  let p ← inK (m.word cell)
  m.gLogOr p maxCells (.notAGPower p)

/-- `bits_base` (`execute.rs:748`): where a run of `len` cells a hint writes starts. -/
def bitsBase {T : Type} [GPowTable T] (m : Mem T) (fp : Nat) (dest : Exec.BitsDest) (len : Nat) :
    Except Fault (Nat × Mem T) :=
  match dest with
  | .stack base => return (← runAt fp base len, m)
  | .heap ptr => do
    let (h, m) ← heapBase m (← cellAt fp ptr)
    return (← runAt h 0 len, m)

/-- `word_bit` (`execute.rs:233`): bit `j` of a word read as a 192-bit integer. -/
def wordBit (w : E) (j : Nat) : Nat := ([w.c0, w.c1, w.c2].getD (j / 64) 0).lane.toNat >>> (j % 64) % 2

/-- `F192::from(F64(n))`: the word of a lane. -/
def wordOf (n : Nat) : E := ofK (K.ofLane (UInt64.ofNat n))

/-! ## The program -/

/-- `isa::Op` (`crates/isa/src/lib.rs:78`), its offsets frame-relative cell offsets. `KECCAK`'s
flags are the statement's, whose placed write at `c` is the Rust's at byte `2c`. -/
inductive Op where
  | xor (a b c : Nat)
  | mul (a b c : Nat)
  | set (o : Nat) (k : E)
  | deref (o1 o2 o3 : Nat) (mode : DerefMode)
  | jump (oc od of : Nat)
  | keccak (m : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags)

instance : Inhabited Op := ⟨.xor 0 0 0⟩

/-- `CELLS` (`crates/isa/src/keccak.rs:14`): per cell a `KECCAK` reads, its operand and the step
past it. -/
def keccakCells : List (Nat × Nat) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (6, 0), (6, 1), (6, 2),
    (6, 3), (8, 0), (8, 1), (9, 0), (9, 1)]

/-- `KeccakOp::offsets` (`crates/isa/src/keccak.rs:44`): the ten offsets in the order of their
bytecode slots. -/
def keccakOffsets (m : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2) : List Nat :=
  [m[0], m[1], m[2], m[3], tail, b8, cap, out, x[0], x[1]]

/-- `KeccakOp::cell_parts` (`crates/isa/src/keccak.rs:59`): read `c`'s offset and step. -/
def cellParts (offsets : List Nat) (c : Nat) : Nat × Nat :=
  let (o, s) := keccakCells.getD c (0, 0)
  (offsets.getD o 0, s)

/-- `isa::keccak_input` (`crates/isa/src/keccak.rs`) on the reads' two low limbs: the statement's
`keccakInput` on the cells they make, top limb zero. -/
def keccakInputOf (flags : KeccakFlags) (reads : List (K × K)) : Option KeccakState :=
  keccakInput flags fun c ↦ let (a, b) := reads.getD c.val (0, 0); E.ofLimbs a b 0

/-- `isa::place_value` (`crates/isa/src/keccak.rs`), the words alone: the cells of limbs `prior`
with the output's value at byte `2c`, their other bytes their own. -/
def placeValue (prior : List (K × K)) (output : KeccakState) (c : Fin 8) : List (K × K) :=
  let bytes := prior.flatMap fun (a, b) ↦ K.toBytes a ++ K.toBytes b
  let bytes := bytes.take (2 * c.val) ++ outputValue output ++
    bytes.drop (2 * c.val + keccakValueBytes)
  let word (i : Nat) : K := K.ofLane (LeanVM.Protocol.KeccakHash.littleEndianLane bytes i)
  (List.range prior.length).map fun k ↦ (word (2 * k), word (2 * k + 1))

/-- `RHint` (`crates/isa/src/lib.rs:217`), without `Print`'s label. -/
inductive RHint where
  | frameAddress (offset : Nat)
  | allocFrames (ptr size stop : Nat) (startInverse : K) (tail : Nat)
  | alloc (ptr size : Nat)
  | allocDyn (ptr size : Nat)
  | allocArm (ptr sel : Nat) (sizes : List Nat)
  | cellAddress (ptr cell : Nat)
  | witnessStack (name : String) (base len : Nat)
  | witnessHeap (name : String) (ptr lo len : Nat)
  | log2Ceil (bits : Exec.BitsDest) (dst nbits floor : Nat)
  | bitDecompose (value : Nat) (bits : Exec.BitsDest) (nbits : Nat)
  | bitDecomposeExp (value : Nat) (bits : Exec.BitsDest) (nbits : Nat)
  | digitDecomposeExp (value : Nat) (dst : Exec.BitsDest) (nbits ndigits digitBits start : Nat)
      (startCell : Option Nat)
  | windowsExp (value : Nat) (dest : Exec.BitsDest) (pos start width count : Nat)
  | fieldLimbs (value base len : Nat)
  | inverse (value dst : Nat)
  | print (cell : Nat)

/-- `Stream` (`execute.rs:271`): a witness stream's entries, if the witness has it, and the next
one to pop. -/
structure Stream where
  entries : Option (Array (List E))
  next : Nat

/-- `Stream::pop` (`execute.rs:279`): the next entry, of `len` values. -/
def Stream.pop (s : Stream) (len : Nat) : Except Fault (List E × Stream) :=
  match s.entries with
  | none => throw (.witness .missing)
  | some entries =>
    match entries[s.next]? with
    | none => throw (.witness .exhausted)
    | some e => if e.length ≠ len then throw (.witness .length) else pure (e, { s with next := s.next + 1 })

/-- A `pc`'s hint list in the `Plan` (`execute.rs:330`): its hints, each with the stream it pops
(any index for a hint that pops none), and the stream a loop may pop there once per iteration. -/
structure HintList where
  hints : List (RHint × Nat)
  mark : Option Nat

/-- `Plan` (`execute.rs:330`), with the streams `Plan::new` returns: the bytecode, `main`'s frame,
the hint list of each `pc` that has one, the streams. -/
structure Plan where
  prog : Array Op
  mainFrame : Nat
  lists : Nat → Option HintList
  streams : Array Stream

/-- The hints at `pc`. -/
def Plan.hintsAt (plan : Plan) (pc : Nat) : List (RHint × Nat) :=
  match plan.lists pc with
  | some l => l.hints
  | none => []

/-- `Stop` (`execute.rs:454`): where a walk stops early, before the hints of a `pc`. -/
inductive Stop where
  | never
  | first
  | at (pc stream pops : Nat)

/-- `Run` (`execute.rs:468`) without its rows and profile: the registers, the streams' cursors,
the bytecode counts. -/
structure Run where
  pc : Nat
  fp : Nat
  nextFree : Nat
  steps : Nat
  streams : Array Stream
  bytecodeCount : Nat → Nat

/-- Whether `walk` stops at `r.pc` (`execute.rs:962`). -/
def Plan.reached (plan : Plan) (stop : Stop) (r : Run) : Bool :=
  match plan.lists r.pc with
  | none => false
  | some l =>
    match stop with
    | .never => false
    | .first => match l.mark with
      | some s => (r.streams[s]?.map (·.next)) == some 0
      | none => false
    | .at pc s pops => r.pc == pc && (r.streams[s]?.map (·.next)) == some pops

/-! ## The hints -/

section Interp

variable {T : Type} [GPowTable T]

/-- Pop stream `sid`'s next entry, of `len` values (`streams[stream as usize].pop(len)`). -/
def popStream (streams : Array Stream) (sid len : Nat) : Except Fault (List E × Array Stream) :=
  match streams[sid]? with
  | none => throw (.witness .missing)
  | some s => do
    let (e, s) ← s.pop len
    pure (e, streams.set! sid s)

/-- The loop `for (k, &value) in values.iter().enumerate() { m.put(base + k, value)? }`. -/
def putRun (m : Mem T) (b : Nat) (vs : List E) : Except Fault (Mem T) :=
  vs.zipIdx.foldlM (fun m (v, k) ↦ m.put (b + k) v) m

/-- The loop `for j in 0..n { m.put(b + j, f(j))? }`. -/
def putEach (m : Mem T) (b n : Nat) (f : Nat → E) : Except Fault (Mem T) :=
  (List.range n).foldlM (fun m j ↦ m.put (b + j) (f j)) m

/-- An allocation's tail (`execute.rs:1063`): write the base `g^next_free` to the pointer cell
and reserve `size` cells, the last below `MAX_CELLS`. -/
def allocate (m : Mem T) (r : Run) (ptr size : Nat) : Except Fault (Mem T × Run) := do
  let cell ← cellAt r.fp ptr
  let base := r.nextFree
  let nextFree ← runAt base size 0
  let m := m.gGrow nextFree
  let m := m.gNote base
  let m := if base < nextFree then m.ensure (nextFree - 1) else m
  let m ← m.put cell (ofK (m.gPow base))
  pure (m, { r with nextFree })

/-- Window `i` of `width` bits of `v` from bit `start` (`execute.rs:1157`). -/
def window (v : E) (start width i : Nat) : Nat :=
  (List.range width).foldl (fun n j ↦ n ||| wordBit v (start + i * width + j) <<< j) 0

/-- A hint (`execute.rs:1004-1211`), at frame `r.fp`, with the stream `sid` it pops. -/
def runHint (m : Mem T) (r : Run) (h : RHint) (sid : Nat) : Except Fault (Mem T × Run) :=
  let fp := r.fp
  match h with
  | .frameAddress offset => do
    let c ← cellAt fp offset
    pure (m.gNote c, r)
  | .cellAddress ptr cell => do
    let c ← cellAt fp cell
    let m := m.gGrow c
    let a := m.gPow c
    let p ← cellAt fp ptr
    pure (← m.put p (ofK a), r)
  | .alloc ptr size => allocate m r ptr size
  | .allocFrames ptr size stop startInverse tail => do
    let span := (← inK (m.word (← cellAt fp stop))) * startInverse
    if span = 0 then throw (.notAGPower span)
    let (n, m) ← m.gLogOr span maxCells (.notAGPower span)
    if size * n < 2 ^ 32 ∧ size * n + tail < 2 ^ 32 then allocate m r ptr (size * n + tail)
    else throw .outOfMemory
  | .allocDyn ptr size => do
    let sz ← inK (m.word (← cellAt fp size))
    let (n, m) ← m.gLogOr sz maxCells (.notAGPower sz)
    allocate m r ptr n
  | .allocArm ptr sel sizes => do
    let x ← inK (m.word (← cellAt fp sel))
    let (k, m) ← m.gLogOr x maxCells (.notAGPower x)
    let some n := sizes[k]? | throw (.notAGPower x)
    allocate m r ptr n
  | .print cell => do
    let _ ← cellAt fp cell
    pure (m, r)
  | .witnessStack _ base len => do
    let b ← runAt fp base len
    let (vs, streams) ← popStream r.streams sid len
    pure (← putRun m b vs, { r with streams })
  | .witnessHeap _ ptr lo len => do
    let (h, m) ← heapBase m (← cellAt fp ptr)
    let b ← runAt h lo len
    let (vs, streams) ← popStream r.streams sid len
    pure (← putRun m b vs, { r with streams })
  | .log2Ceil bits dst nbits floor => do
    let (b, m) ← bitsBase m fp bits nbits
    let word := (List.range nbits).foldl (fun w j ↦ if m.word (b + j) = 0 then w else w ||| 1 <<< j) 0
    -- `u128::BITS - (word - 1).leading_zeros()`.
    let cl := if word ≤ 1 then 0 else Nat.log2 (word - 1) + 1
    let d ← cellAt fp dst
    pure (← m.put d (ofK (g ^ max cl floor)), r)
  | .bitDecompose value bits nbits => do
    let v := m.word (← cellAt fp value)
    let (bb, m) ← bitsBase m fp bits nbits
    pure (← putEach m bb nbits fun j ↦ wordOf (wordBit v j), r)
  | .bitDecomposeExp value bits nbits => do
    let x ← inK (m.word (← cellAt fp value))
    let some n := Exec.boundedDlog x nbits | throw (.notAGPower x)
    let (bb, m) ← bitsBase m fp bits nbits
    pure (← putEach m bb nbits fun j ↦ wordOf (n >>> j &&& 1), r)
  | .windowsExp value dest pos start width count => do
    let v := m.word (← cellAt fp value)
    let (bb, m) ← bitsBase m fp dest (min (pos + count) (2 ^ 32 - 1))
    pure (← putEach m (bb + pos) count fun i ↦ ofK (g ^ window v start width i), r)
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell => do
    let x ← inK (m.word (← cellAt fp value))
    let some n := Exec.boundedDlog x nbits | throw (.notAGPower x)
    let s ← match startCell with
      | none => pure start
      | some c => do
        let y ← inK (m.word (← cellAt fp c))
        let some s := Exec.boundedDlog y 7 | throw (.notAGPower y)
        pure s
    let (bb, m) ← bitsBase m fp dst ndigits
    let mask := 2 ^ digitBits - 1
    pure (← putEach m bb ndigits fun j ↦
      let fr := s + digitBits * j
      ofK (g ^ if 128 ≤ fr then 0 else n >>> fr &&& mask), r)
  | .fieldLimbs value base len => do
    let v := m.word (← cellAt fp value)
    let b ← runAt fp base len
    pure (← putEach m b len fun j ↦ ofK ([v.c0, v.c1, v.c2].getD j 0), r)
  | .inverse value dst => do
    let v := m.word (← cellAt fp value)
    let d ← cellAt fp dst
    pure (← m.put d (if v = 0 then 0 else v⁻¹), r)

/-! ## The instructions -/

/-- `F192::as_base`: a word in `K`, its low limb. -/
def asBase (v : E) : Option K := if v.c1 = 0 ∧ v.c2 = 0 then some v.c0 else none

/-- `XOR` and `MUL` (`execute.rs:1225`): a `MUL` whose result is written and exactly one operand
not back-solves that operand; then the operands are read and the result written. -/
def runArith (isXor : Bool) (m : Mem T) (r : Run) (a b c : Nat) : Except Fault (Mem T × Run) := do
  let fp := r.fp
  let aa ← cellAt fp a
  let ab ← cellAt fp b
  let ac ← cellAt fp c
  let m ← if !isXor && m.isWritten ac then
      let ha := m.isWritten aa
      let hb := m.isWritten ab
      if ha != hb then do
        let vk := m.word (if ha then aa else ab)
        if vk = 0 then throw .backSolveThroughZero
        m.put (if ha then ab else aa) (m.word ac * vk⁻¹)
      else pure m
    else pure m
  let (va, _, m) := m.read aa
  let (vb, _, m) := m.read ab
  let (_, m) ← m.putCounted ac (if isXor then va + vb else va * vb)
  pure (m, { r with pc := r.pc + 1 })

/-- `KECCAK`'s reads (`execute.rs:1391`): each read cell's word, its top limb zero. -/
def keccakReads (m : Mem T) : List Nat → Except Fault (List (K × K) × Mem T)
  | [] => pure ([], m)
  | c :: cs => do
    let (w, _, m) := m.read c
    if w.c2 ≠ 0 then throw .keccakInput
    let (ws, m) ← keccakReads m cs
    pure ((w.c0, w.c1) :: ws, m)

/-- `KECCAK`'s writes (`execute.rs:1406`), from cell `base` of frame `fp`'s output run: a placed
write keeps the cells' other bytes; otherwise the state's first `written` cells. -/
def keccakWrite (m : Mem T) (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    Except Fault (Mem T) :=
  match flags.place with
  | some c => do
    let outs ← (List.range flags.written).mapM fun j ↦ cellAt base j
    let prior := outs.map fun a ↦ ((m.word a).c0, (m.word a).c1)
    (outs.zip (placeValue prior output c)).foldlM
      (fun m (a, (w0, w1)) ↦ do let (_, m) ← m.putCounted a (E.ofLimbs w0 w1 0); pure m) m
  | none => (List.range flags.written).foldlM (fun m j ↦ do
      let (_, m) ← m.putCounted (← cellAt base j)
        (cellsOfState output flags.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)
      pure m) m

/-- An instruction (`execute.rs:1216-1450`), at `r.pc` and `r.fp`; a `KECCAK` appends the lanes it
reads to `ks`. -/
def runOp (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    Op → Except Fault (Mem T × Run × Array KeccakState)
  | .xor a b c => do
    let (m, r) ← runArith true m r a b c
    pure (m, r, ks)
  | .mul a b c => do
    let (m, r) ← runArith false m r a b c
    pure (m, r, ks)
  | .set o k => do
    let (_, m) ← m.putCounted (← cellAt r.fp o) k
    pure (m, { r with pc := r.pc + 1 }, ks)
  | .deref o1 o2 o3 mode => do
    let fp := r.fp
    let a1 ← cellAt fp o1
    let (p, _, m) := m.read a1
    let some pAddr := asBase p | throw (.wildPointer p)
    let (a2, m) ← match m.gLogBelow pAddr maxCells with
      | (some b, m) =>
        if b + o2 < maxCells then pure (b + o2, m)
        else m.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p)
      | (none, m) => m.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p)
    let a3 ← cellAt fp o3
    let m ← match mode with
      | .cell => m.derefCell a2 a3
      | .pc => let m := m.gNote (r.pc + 2); m.put a2 (ofK (m.gPow (r.pc + 2)))
      | .fp => let m := m.gNote fp; m.put a2 (ofK (m.gPow fp))
    let (_, m) := m.bump a2
    let (_, m) := m.bump a3
    pure (m, { r with pc := r.pc + 1 }, ks)
  | .jump oc od of => do
    let fp := r.fp
    let ac ← cellAt fp oc
    let ad ← cellAt fp od
    let af ← cellAt fp of
    let (vc, _, m) := m.read ac
    let c ← inK vc
    let (vd, _, m) := m.read ad
    let d ← inK vd
    let (vf, _, m) := m.read af
    let f ← inK vf
    if c ≠ 0 then
      let (pc, m) ← m.gLogOr d plan.prog.size (.notAGPower d)
      let (fp, m) ← m.gLogOr f maxCells (.notAGPower f)
      pure (m, { r with pc, fp }, ks)
    else pure (m, { r with pc := r.pc + 1 }, ks)
  | .keccak mo tail b8 cap out x flags => do
    let fp := r.fp
    let offsets := keccakOffsets mo tail b8 cap out x
    let cells ← (List.range 17).mapM fun c ↦ do
      let (o, s) := cellParts offsets c
      cellAt (← cellAt fp o) s
    let (reads, m) ← keccakReads m cells
    let some lanes := keccakInputOf flags reads | throw .keccakInput
    let base ← cellAt fp out
    let m ← keccakWrite m base flags (keccakF1600 lanes)
    pure (m, { r with pc := r.pc + 1 }, ks.push lanes)

/-- One step of `walk` past its checks (`execute.rs:984-1450`): the hints at `pc`, the cover of
the g-powers the step may index, the bytecode count, the instruction. -/
def stepAt (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    Except Fault (Mem T × Run × Array KeccakState) := do
  let (m, r) ← (plan.hintsAt r.pc).foldlM (fun (m, r) (h, sid) ↦ runHint m r h sid) (m, r)
  let m := m.gGrow (max (r.pc + 2) r.fp)
  let r := { r with bytecodeCount := fun i ↦ if i = r.pc then r.bytecodeCount i + 1 else r.bytecodeCount i }
  runOp plan ks m r plan.prog[r.pc]!

/-- The test at the head of `walk`'s loop (`execute.rs:960`): `true` in the halting state, an
error past the last slot, `false` to go on. -/
def walkHead (plan : Plan) (r : Run) : Except ExecError Bool :=
  let ending := plan.prog.size - 1
  if r.pc = ending ∧ r.fp = 0 then pure true
  else if ending < r.pc then throw ⟨ending, .haltOutsideMain r.fp⟩
  else pure false

/-- One pass of `walk`'s loop past the stop test (`execute.rs:983-1451`): the step limit, then
`stepAt`, then the step count. -/
def walkStep (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    Except ExecError (Mem T × Run × Array KeccakState) :=
  if maxSteps ≤ r.steps then throw ⟨r.pc, .stepLimit⟩
  else
    match stepAt plan ks m r with
    | .error f => throw ⟨r.pc, f⟩
    | .ok (m', r', ks') => pure (m', { r' with steps := r.steps + 1 }, ks')

/-- `walkStep` advances the step count by one. -/
theorem walkStep_steps {plan : Plan} {ks ks' : Array KeccakState} {m m' : Mem T} {r r' : Run}
    (h : walkStep plan ks m r = .ok (m', r', ks')) : r'.steps = r.steps + 1 ∧ r.steps < maxSteps := by
  unfold walkStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, by omega⟩

/-- `walk` (`execute.rs:938`): run until the program halts (`false`) or reaches `stop` (`true`). -/
def walk (plan : Plan) (stop : Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    Except ExecError (Bool × Mem T × Run × Array KeccakState) :=
  match walkHead plan r with
  | .error e => throw e
  | .ok true => pure (false, m, r, ks)
  | .ok false =>
    if plan.reached stop r then pure (true, m, r, ks)
    else
      match hs : walkStep plan ks m r with
      | .error e => throw e
      | .ok (m', r', ks') =>
        have := walkStep_steps hs
        walk plan stop ks' m' r'
termination_by maxSteps - r.steps
decreasing_by omega

/-! ## The run -/

/-- `Memory` (`execute.rs:113`): the cells and the pages holding them, `len` cells long. -/
structure Memory where
  cells : Nat → Cell
  pages : Nat
  len : Nat

/-- `Memory::word` (`execute.rs:131`): cell `i`'s word, zero past the last page. -/
def Memory.word (mem : Memory) (i : Nat) : E := if i / page < mem.pages then (mem.cells i).word else 0

/-- `Execution` (`execute.rs:44`) without its trace, with the lanes each `KECCAK` read. -/
structure Execution where
  mem : Memory
  cycles : Nat
  memUsed : Nat
  unconstrainedReads : Array Nat
  keccakSteps : Array KeccakState

/-- Whether a witness stream's name repeats an earlier one's (`execute.rs:829`). -/
def givenTwice {α : Type} (w : List (String × α)) : Bool :=
  (List.range w.length).any fun i ↦
    match w[i]? with
    | some (n, _) => (w.take i).any (·.1 == n)
    | none => false

/-- `execute_once` (`execute.rs:820`) with `segments = false`: one serial run, from the plan and
the streams `Plan::new` built from `witness`. -/
def executeOnce (T : Type) [GPowTable T] (plan : Plan) (witness : List (String × List (List E)))
    (input : E × E) : Except ExecError Execution := do
  if maxCells ≤ plan.mainFrame then throw ⟨0, .outOfMemory⟩
  if givenTwice witness then throw ⟨0, .witness .givenTwice⟩
  let n0 := max plan.mainFrame 2
  let m : Mem T := (Mem.new (GPowTable.new (max (plan.prog.size + 2) plan.mainFrame))).ensure (n0 - 1)
  let m ← (m.put 0 input.1).mapError (⟨0, ·⟩)
  let m ← (m.put 1 input.2).mapError (⟨0, ·⟩)
  let r : Run := ⟨0, 0, plan.mainFrame, 0, plan.streams, fun _ ↦ 0⟩
  let (_, m, r, ks) ← walk plan .never #[] m r
  pure ⟨⟨m.cells, m.pages, m.used.nextPowerOfTwo⟩, r.steps, m.used, m.unwrittenReads, ks⟩

end Interp

end

end ProverAsm.Model.Execute
