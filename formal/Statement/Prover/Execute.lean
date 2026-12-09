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

A `KECCAK` that writes a token (`more`) leaves its token cell unwritten, in a link class tagged
with the step (`Mem.putToken`), and fails on a cell holding a value or a token
(`tokenCellWritten`). A token is only copied or continued: a `DEREF`, a `XOR` with zero or a `MUL`
by one copies it (`Mem.copy`), linking the destination into its class, and a `MUL` whose result
holds it back-solves for its unknown operand (by one, its copy; by itself, one); reading it as a
word, writing over it, or copying it over a value or another token fails (`tokenAsData`). A
linked `KECCAK` (`KeccakFlagBits.linked`) finds the step it continues through its token cell's
class, and that step's output (`St.live`), each token once (`notAToken`). A `KECCAK` that takes a
hinted value (`KeccakFlagBits.free`) takes the one the last `keccakFree` hint popped (`St.free`),
once, refused if it sets a bit past the value (`hintedValue`); the table records it with the step's
registers (`Execution.keccakRows`), zeros for a step that takes none. The message cells its flags
skip are not accessed. A stream write puts the output's value at its byte of the two output
cells, the cells' other bytes as they were (zero if unwritten), and writes both once.
After the run the steps are ordered (`keccakOrder`: each chain whole, then by the run order of its
first step) and every token class written `g^(p + 1)`, `p` its writer's position. So the ordered
steps hold as `KeccakRowsHold` asks: a continued step sits right after the step whose token it
reads, so its previous state is that step's output, the token it reads is `g^(p + 1)` for the
writer at `p`, its own position less one, and each writer's token cell holds `g^(p + 1)`; a fresh
step takes nothing from its previous state. The deployed executor writes a placeholder value to
a token cell and later rewrites every cell holding one; on the programs below the two give the
same execution.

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
* a token: there a token cell holds, during the run, a placeholder word (the cell's index under a
  tag drawn at random for the run, so that no other word equals it), which a hint reads, where here
  a hint reads a token cell as zero; at the run's end every cell holding a token's placeholder
  takes the token's value. Faults agree but for words equal to a placeholder, which the random tag
  makes improbable: there a token is recognized by its word, here by its class.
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
  /-- A continued `KECCAK` reads, in its token cell, no token, or one already continued. -/
  | notAToken (cell : Nat)
  /-- A token used as data: read as a word, written over, or copied over a value or another
  token. A token is only copied or continued. -/
  | tokenAsData (cell : Nat)
  /-- A `KECCAK` writes a token to a cell already holding a value or a token. -/
  | tokenCellWritten (cell : Nat)
  /-- A `KECCAK` cell holds bits its read form pins otherwise (`keccakInput`'s guards, a stream
  write's cell `0`). -/
  | keccakInput (cell : Nat)

/-! ## The memory -/

/-- A cell: unwritten, written, or in a link class. -/
inductive Cell where
  | free
  | lit (v : E)
  | cls (k : Nat)
  deriving Inhabited

/-- The write-once memory: its cells, the link classes' values and members, every link made (read
by no part of the run: a record for the proofs), one past the highest cell accessed or reserved
(`used`), and the link classes holding a token, each tagged with the `KECCAK` step that wrote it
(`tags`). A token class holds no value until the run ends (`execute`): a write to it fails, and so
does an instruction's read, as of any unwritten cell. -/
structure Mem where
  cells : Array Cell
  vals : Array (Option E)
  members : Array (Array Nat)
  links : Array (Nat × Nat)
  used : Nat
  tags : Array (Option Nat)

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
  let ⟨cells, vals, members, links, used, tags⟩ := m
  let cells := if c < cells.size then cells
    else cells ++ Array.replicate (max (c + 1) (2 * cells.size) - cells.size) .free
  ⟨cells.set! c x, vals, members, links, used, tags⟩

/-- Write `v` to cell `c`, once: a written cell must hold `v`; a cell in a class writes the
class; a token class takes no write. -/
def Mem.put (m : Mem) (c : Nat) (v : E) : Except Fault Mem :=
  let m := m.ensure c
  match m.cells[c]? with
  | some (.lit w) => if w = v then pure m else throw (.conflict c w v)
  | some (.cls k) =>
    match (m.vals[k]?).join with
    | some w => if w = v then pure m else throw (.conflict c w v)
    | none =>
      if (m.tags[k]?).join.isSome then throw (.tokenAsData c)
      else
        let ⟨cells, vals, members, links, used, tags⟩ := m
        pure ⟨cells, vals.set! k (some v), members, links, used, tags⟩
  | _ => pure (m.setCell c (.lit v))

/-- Move class `j`'s cells into class `i`, which takes `j`'s token if `i` has none. -/
def Mem.merge (m : Mem) (i j : Nat) : Mem :=
  let ⟨cells, vals, members, links, used, tags⟩ := m
  let js := members[j]?.getD #[]
  let cells := js.foldl (fun cs c ↦ match cs[c]? with
    | some (.cls k) => if k = j then cs.set! c (.cls i) else cs
    | _ => cs) cells
  let tags := if (tags[i]?).join.isSome then tags else tags.set! i (tags[j]?).join
  ⟨cells, vals, (members.set! j #[]).modify i (· ++ js), links, used, tags.set! j none⟩

/-- Add the unwritten cell `c` to class `i`. -/
def Mem.join (m : Mem) (c i : Nat) : Mem :=
  let ⟨cells, vals, members, links, used, tags⟩ := m.setCell c (.cls i)
  ⟨cells, vals, members.modify i (·.push c), links, used, tags⟩

/-- A new class of the cells `cs`, unwritten, with the token `tag`. -/
def Mem.newClass (m : Mem) (cs : List Nat) (tag : Option Nat) : Mem :=
  let ⟨cells, vals, members, links, used, tags⟩ := m
  let k := vals.size
  cs.foldl (fun m c ↦ m.join c k)
    ⟨cells, vals.push none, members.push #[], links, used, tags.push tag⟩

/-- The token cell `c`'s class holds, if any. -/
def Mem.tokenOf (m : Mem) (c : Nat) : Option Nat :=
  match m.cells[c]? with
  | some (.cls k) => (m.tags[k]?).join
  | _ => none

/-- Whether cell `c` holds a value or a token. -/
def Mem.held (m : Mem) (c : Nat) : Bool := m.written c || (m.tokenOf c).isSome

/-- An instruction's operand: a written cell's value, or `none` for a token. -/
def Mem.operand (m : Mem) (c : Nat) : Except Fault (Option E) :=
  match m.get c with
  | some v => pure (some v)
  | none => if (m.tokenOf c).isSome then pure none else throw (.unwrittenRead c)

/-- An instruction's read of a word: a written cell's value; a token is no word. -/
def Mem.read (m : Mem) (c : Nat) : Except Fault E :=
  match m.get c with
  | some v => pure v
  | none => throw (if (m.tokenOf c).isSome then .tokenAsData c else .unwrittenRead c)

/-- Link the unwritten cells `a` and `b`, the smaller class into the larger. Two token classes
stay apart: such a link fails (`linkOk`). -/
def Mem.link (m : Mem) (a b : Nat) : Mem :=
  let ⟨cells, vals, members, links, used, tags⟩ := m
  let m : Mem := ⟨cells, vals, members, links.push (a, b), max used (max a b + 1), tags⟩
  match m.cells[a]?, m.cells[b]? with
  | some (.cls i), some (.cls j) =>
    if i = j then m
    else if (m.members[j]?.getD #[]).size ≤ (m.members[i]?.getD #[]).size then m.merge i j
    else m.merge j i
  | some (.cls i), _ => m.join b i
  | _, some (.cls j) => m.join a j
  | _, _ => m.newClass [a, b] none

/-- Whether linking `a` and `b` keeps one token a class: not both in token classes, unless the
same one. -/
def Mem.linkOk (m : Mem) (a b : Nat) : Bool :=
  match m.tokenOf a, m.tokenOf b with
  | some i, some j => i == j
  | _, _ => true

/-- Copy cell `src`, holding a value or a token, to `dst`: a value is written there; a token
links `dst` into its class, unless `dst` holds a value or another token. -/
def Mem.copy (m : Mem) (src dst : Nat) : Except Fault Mem :=
  match m.get src with
  | some v => m.put dst v
  | none =>
    if m.written dst || !m.linkOk src dst then throw (.tokenAsData dst) else pure (m.link src dst)

/-- A `XOR`'s or a `MUL`'s result `op va vb` written to `cc`, `one` the operation's identity: a
token rides a copy across the identity and is otherwise no data. -/
def Mem.combine (m : Mem) (op : E → E → E) (one : E) (ca cb cc : Nat) : Except Fault Mem := do
  match ← m.operand ca, ← m.operand cb with
  | some va, some vb => m.put cc (op va vb)
  | none, some vb => if vb = one then m.copy ca cc else throw (.tokenAsData ca)
  | some va, none => if va = one then m.copy cb cc else throw (.tokenAsData cb)
  | none, none => throw (.tokenAsData ca)

/-- A `MUL` whose result `cc` is held and exactly one operand not solves for that operand: a
token's quotient by one is its copy, by itself one. -/
def Mem.backSolve (m : Mem) (ca cb cc : Nat) : Except Fault Mem :=
  if m.held cc && m.held ca != m.held cb then
    let (known, unknown) := if m.held ca then (ca, cb) else (cb, ca)
    match m.get cc, m.get known with
    | some vc, some vk =>
      if vk = 0 then throw .backSolveThroughZero else m.put unknown (vc * vk⁻¹)
    | some _, none => throw (.tokenAsData known)
    | none, some vk =>
      if vk = 0 then throw .backSolveThroughZero
      else if vk = 1 then m.copy cc unknown
      else throw (.tokenAsData cc)
    | none, none =>
      if m.tokenOf cc = m.tokenOf known then m.put unknown 1 else throw (.tokenAsData known)
  else pure m

/-- A `DEREF`'s store between `a2` and `a3`: a held side copied to the other, else a link. -/
def Mem.store (m : Mem) (a2 a3 : Nat) : Except Fault Mem :=
  if m.held a2 then m.copy a2 a3
  else if m.held a3 then m.copy a3 a2
  else pure (m.link a2 a3)

/-- Write the token `tag` into the unwritten cell `c`: its class takes the tag, or a new class
holds it; a written cell or a token class fails. -/
def Mem.putToken (m : Mem) (c : Nat) (tag : Nat) : Except Fault Mem :=
  let m := m.ensure c
  match m.cells[c]? with
  | some (.lit _) => throw (.tokenCellWritten c)
  | some (.cls k) =>
    if (m.vals[k]?).join.isSome || (m.tags[k]?).join.isSome then throw (.tokenCellWritten c)
    else
      let ⟨cells, vals, members, links, used, tags⟩ := m
      pure ⟨cells, vals, members, links, used, tags.set! k (some tag)⟩
  | _ => pure (m.newClass [c] (some tag))

/-- Give each token class its value: the class tagged `w` the value `value w`. -/
def Mem.fillTokens (m : Mem) (value : Nat → E) : Mem :=
  let ⟨cells, vals, members, links, used, tags⟩ := m
  let vals := (List.range tags.size).foldl (fun vals k ↦ match (tags[k]?).join with
    | some w => vals.set! k (some (value w))
    | none => vals) vals
  ⟨cells, vals, members, links, used, tags⟩

/-! ## The run -/

/-- An instruction, its operands as offsets: `o = g^offset`. A `KECCAK`'s nine message cells, its
token cell and its first output cell, from `fp`. -/
inductive Op where
  | xor (a b c : Nat)
  | mul (a b c : Nat)
  | set (o : Nat) (k : E)
  | deref (o1 o2 o3 : Nat) (mode : DerefMode)
  | jump (c d f : Nat)
  | keccak (ins : Array Nat) (tok out : Nat) (imm : K) (flags : KeccakFlags)

/-- An operand's offset. -/
def offOf (o : K) : Option Nat := boundedDlog o 28

/-- An instruction's offsets. -/
def decode : LeanIsaInstruction → Option Op
  | .xor a b c => return .xor (← offOf a) (← offOf b) (← offOf c)
  | .mulNative a b c => return .mul (← offOf a) (← offOf b) (← offOf c)
  | .setConstant o k => return .set (← offOf o) k
  | .deref o1 o2 o3 mode => return .deref (← offOf o1) (← offOf o2) (← offOf o3) mode
  | .jump c d f => return .jump (← offOf c) (← offOf d) (← offOf f)
  | .keccak om orun ob8 otok oout imm flags => do
    let ins ← (List.finRange 9).mapM fun c ↦ offOf (keccakMessageOffset om orun ob8 c)
    return .keccak ins.toArray (← offOf otok) (← offOf oout) imm flags

/-- The program and advice, tabulated. -/
structure Ctx where
  ops : Array Op
  hints : Array (List Hint)
  streams : Std.HashMap String (Array (List E))

/-- A `KECCAK` step of a run: its `pc` and `fp`, the step whose token it continues, whether it
wrote a token, and the hinted value it took (zeros if none). -/
structure KStep where
  pc : Nat
  fp : Nat
  continues : Option Nat
  wrote : Bool
  free : Vector UInt8 18
  deriving Inhabited

/-- The state of a run: besides the memory and the registers, the `KECCAK` steps so far, in run
order, the output states of those whose token is not yet continued, by step, and the hinted entry
the next `KECCAK` that takes one takes. -/
structure St where
  mem : Mem
  dl : Dlog
  pc : Nat
  fp : Nat
  nextFree : Nat
  cursor : Std.HashMap String Nat
  steps : Nat
  keccak : Array KStep
  live : Std.HashMap Nat KeccakState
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
def Mem.empty : Mem := ⟨#[], #[], #[], #[], 0, #[]⟩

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
    let s ← s.withMem fun m ↦ return ((← m.combine (· + ·) 0 ca cb cc).ensure ca).ensure cb
    pure { s with pc := s.pc + 1 }
  | .mul a b c => do
    let (ca, cb, cc) := (← cellAt s.fp a, ← cellAt s.fp b, ← cellAt s.fp c)
    let s ← s.withMem fun m ↦ do
      let m ← m.backSolve ca cb cc
      return ((← m.combine (· * ·) 1 ca cb cc).ensure ca).ensure cb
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
        | .cell => m.store a2 a3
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
  | .keccak ins tok out imm f => do
    -- The message cells the flags access, each one's address then its word; a skipped one `0`.
    let input ← (List.finRange 9).mapM fun c ↦ do
      if f.skips c then pure (0, 0) else
        let cell ← cellAt s.fp (ins.getD c.val 0)
        pure (cell, ← s.mem.read cell)
    let cellNo (c : Nat) : Nat := (input.getD c (0, 0)).1
    let read := (List.finRange 9).filter fun c ↦ !f.skips c
    let cellOf (c : Fin 9) : E := (input.getD c.val (0, 0)).2
    let (v, s) ← if f.free then
        match s.free with
        | some (a, b) =>
          let bytes := if f.enc then 4 else 18
          match hintedValue a b bytes with
          | some v => pure (v, { s with free := none })
          | none => throw (.witness s!"a KECCAK's hinted value sets a bit past its {bytes} bytes")
        | none => throw (.witness "a KECCAK with no hinted value")
      else pure (Vector.replicate 18 0, s)
    let j := s.keccak.size
    -- A linked step takes the state its token's writer left, once.
    let (prev, continues, tokCells) ← if f.linked then do
        let c ← cellAt s.fp tok
        let some w := s.mem.tokenOf c | throw (.notAToken c)
        let some state := s.live[w]? | throw (.notAToken c)
        pure (state, some w, [c])
      else pure (zeroState, none, [])
    -- The flags guard one cell each: `dig`'s cell `1`, `nodeL`'s cell `5`, the others' cell `4`.
    let some input := keccakInput f cellOf imm prev v.toList
      | throw (.keccakInput (cellNo (if f.dig then 1 else if f.nodeL then 5 else 4)))
    let output := keccakF1600 input
    let base ← cellAt s.fp out
    let writes ← match f.sw with
      | some c => do
        if (cellOf 0).limb 0 ≠ 0 then throw (.keccakInput (cellNo 0))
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
    let more ← if f.more then do pure [← cellAt s.fp (out + 2)] else pure []
    let s ← s.withMem fun m ↦ do
      let m ← writes.foldlM (fun m (c, v) ↦ m.put c v) m
      let m ← more.foldlM (fun m c ↦ m.putToken c j) m
      return (read.map (cellNo ·.val) ++ tokCells ++ writes.map (·.1) ++ more).foldl Mem.ensure m
    let live := s.live
    let s := { s with live := ∅ }
    let live := match continues with
      | some w => live.erase w
      | none => live
    let live := if f.more then live.insert j output else live
    let row : KStep := ⟨s.pc, s.fp, continues, f.more, v⟩
    pure { s with pc := s.pc + 1, live := live, keccak := s.keccak.push row }

/-- A `KECCAK` row's fill words `(fill0, fill1)`, from its message cells `cells` (a skipped one
`0`) and the cells `a`, `b` at `[o_out]` and `[g · o_out]` after the run: without a stream write,
the message limb holding no lane (cell `0`'s low limb in the odd layout, cell `8`'s high one in
the even) and zero; under a stream write at byte `2c`, the output cells' limb the window leaves
whole (`b`'s high limb for `c < 4`, `a`'s low one else), and the bytes of the window's first and
last limbs outside it. -/
def keccakFill (f : KeccakFlags) (cells : Fin 9 → E) (a b : E) : K × K :=
  match f.sw with
  | none => (if f.odd then (cells 0).limb 0 else (cells 8).limb 1, 0)
  | some c =>
    let limbs : List UInt64 := [(a.limb 0).lane, (a.limb 1).lane, (b.limb 0).lane, (b.limb 1).lane]
    let o := 2 * (c.val % 4)
    let first := if 4 ≤ c.val then 1 else 0
    let bits (n : Nat) : UInt64 := if 8 ≤ n then 0xFFFFFFFFFFFFFFFF else UInt64.ofNat (2 ^ (8 * n) - 1)
    let mask (lo hi : Nat) : UInt64 := bits hi &&& ~~~bits lo
    (K.ofLane (limbs.getD (if 4 ≤ c.val then 0 else 3) 0),
      K.ofLane ((limbs.getD first 0 &&& mask 0 o) ||| (limbs.getD (first + 2) 0 &&& mask (o + 2) 8)))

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

/-! ## The `KECCAK` table's order -/

/-- The chain from step `j`: `j`, then the step continuing it, and so on (at most `fuel`). -/
def chainFrom (next : Array (Option Nat)) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, j => j :: match (next[j]?).join with
    | some k => chainFrom next fuel k
    | none => []

/-- **The `KECCAK` steps in the table's order**, by their index in run order: each chain whole, a
continued step right after the step whose token it continues, the chains in the order their first
steps ran. Every step is in one chain: a step continues an earlier one, each at most once. -/
def keccakOrder (ks : Array KStep) : List Nat :=
  let next := ks.toList.zipIdx.foldl (fun next (k, j) ↦ match k.continues with
    | some w => next.set! w (some j)
    | none => next) (Array.replicate ks.size none)
  (ks.toList.zipIdx.filter (·.1.continues.isNone)).flatMap fun (_, j) ↦ chainFrom next ks.size j

/-- Each step's position in `order`. -/
def positionsOf (n : Nat) (order : List Nat) : Array Nat :=
  order.zipIdx.foldl (fun a (j, p) ↦ a.set! j p) (Array.replicate n 0)

/-- The final memory image: a written cell's value, zero elsewhere, over the least power of two
covering `used`. -/
def Mem.image (m : Mem) : (κ : Nat) × MemoryImage κ :=
  ⟨Nat.log2 m.used.nextPowerOfTwo, fun i ↦ m.peek i.val⟩

/-- The executor on the tabulated program `C` (`Ctx.of prog adv`): the run from the empty memory,
the public input written, then the `KECCAK` steps put in the table's order (`keccakOrder`) and
each token, the class of the cell its writer at position `p` wrote, given its value `g^(p + 1)`.
The public input's writes to the empty memory cannot fail; they are checked as any write is. -/
def executeIn (C : Ctx) (prog : LeanIsaProgram) (input : PublicInput) (adv : Advice) :
    Except (Nat × Fault) (Execution prog) := do
  if maxCells ≤ adv.mainFrame then throw (0, .outOfMemory)
  let mem : Mem := ⟨#[], #[], #[], #[], max adv.mainFrame 2, #[]⟩
  let mem ← ((mem.put 0 input.word0).bind (·.put 1 input.word1)).mapError (0, ·)
  let s ← loop C maxSteps ⟨mem, Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0,
    adv.mainFrame, ∅, 0, #[], ∅, none⟩
  let order := keccakOrder s.keccak
  let position := positionsOf s.keccak.size order
  let mem := s.mem.fillTokens fun w ↦ ofK (g ^ (position.getD w 0 + 1))
  let ⟨κ, img⟩ := mem.image
  pure ⟨κ, img, s.steps, order.map fun j ↦
    let k := s.keccak.getD j default
    (⟨g ^ k.pc, g ^ k.fp⟩, k.free)⟩

/-- **The executor**: run `prog` on `input` with `adv` (`executeIn` on the tabulated program);
the execution, or the `pc` and fault it failed at. -/
def execute (prog : LeanIsaProgram) (input : PublicInput) (adv : Advice) :
    Except (Nat × Fault) (Execution prog) := do
  executeIn (← Ctx.of prog adv) prog input adv

end LeanVM.Prover.Exec
