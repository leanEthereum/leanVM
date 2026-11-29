/-
  Aggregation.Guest.Local.Check

  The local soundness check of a compiled function against its core body: every statement
  against its record, every witness an instruction of the code whose block's range holds the
  statement's block, read in a few lookups.
-/

module

public import Aggregation.Guest.Local.Tables
public import Aggregation.Guest.Local.Fold
public import Aggregation.Guest.Packed.RTree
public import Aggregation.Guest.Check

/-!
# The local soundness check

The window check (`Check.checkWin`) runs the executor over a function's code and walks the core
body along its segments, filing every atom it passes in a book and searching it. The local check
reads instead, for each statement, the record the generator wrote (`LCert.stmtS`, in the shared
atoms' encoding `AtomRec`, the control statements' `sKind`, …), and for each instruction a record names one lane of
the code (`LCert.lane`): the instruction, its run's block and that block's range. No book, no
environment, no executor.

**Data** (`LCert`): the layout, the code's lanes (`codeW` bits: the instruction, `insOf`, then
its run's block and that block's `cs`, `ce`, whether the offset acts, a `JUMP`'s zero node and the
next offset that acts) and the frame cell of each value (`cellAt`), both `RTree`s, the
justification nodes (`NodeRec`, an `RTree`), the control statements' side lists (`side`), each
block's deadline, exit and join (`ext`), each cut's position and offset (`cuts`), the header
(entry, numbers of parameters and returns, `main`), the ends of the arms in pre-order
(`Fold.lean`), and the statements' records in position order, which the walk pops one at a time
(`pop`).

**Justification nodes.** A known cell value `CellIs o v` (`v` zero, `g^e` or `fp·g^e`) is a node:
a `SET` that ran, the entry environment, a bounce, a product of a frame address node by a power of
`g` node, `main`'s power of `g` as its frame address. So is an atom of the window checker's book
(`atomOf`): an instruction that ran, a copy, an equality, a range check. A control statement's
facts are nodes it lists (`factsAt`): their atoms make a book and their cells an environment, on
which the window checker's tests run unchanged. Each holds once the run passed its point
`pt` (an entry fact from the start), and `nodeOk` checks it once: its witnesses ran by its point
(`domBy`), its children (earlier nodes) by then (`childAt`). A use names the node and tests its
point against the use: an atom's block (`nodeAt`), an anchor (`nodeBy`). A child or a use read as
a known cell (`childAt`, `nodeAt`, `nodeIs`, `nonzeroBy`, a zero condition) must be a known cell's
node (a tag below `tagIns`): an atom's node names no cell's word.

**Whole-vector checks**, once per function: the trees' shapes (`shapeOk`), the root block
(`rootOk`), the blocks' contexts distinct (`ctxOk`), their deadlines in their ranges (`extOk`), the
cuts at their starts' positions (`cutsOk`), the header (`headerOk`: the parameters in the cells
from `2`, the body ending in a `ret`), the code's lanes against `f.code` and the layout's runs
(`codeOk`), the paths straight (`spineOk`: an offset that does not act, neither an anchor nor an
arm's exit, is no `JUMP` but one of a condition known zero, and falls through on its block's path
or out of its block's range; each offset's next that acts), the cells against `Cert.locs`
(`cellsOk`), the nodes (`nodesOk`).

**The walk** (`foldL`): the state is the current block, its range, context and deadline, the
offset `lo` the run is at, the cuts passed, the bounds the calls so far established (`pb`), the
position of the `ret []` a tail call needs next (`tl`), and the records left. A statement's record names its
block and `lo` (`rFr`); when the statement's context is not the state's, the block's record is
read, its context compared (`Block.ctx`) and `lo` set: the block's start at its first position,
else the join of the branch statement just ended, by an arm of it the record names (`loIn`). At a
cut's position the run goes straight on to the cut's offset, past the witnesses of the body's atoms
before it, and is there (`cross`). A control statement's anchor is straight
on from `lo` (`straight`, by `laneNA`), and `lo` becomes where the statement resumes; at a block's
last position its exit is straight on from `lo` (`exitAt`), or the block returned. An atom's
witnesses (`AtomRec.wit`) must each be an instruction whose block's range holds the atom's block's
start and that lies before the block's limit (`witAt`, `lim`: the block's deadline, the next
cut's offset in the body; the run passes it, `Layout.visits`), and the instructions must imply
the atom on its values' cells (`atomOk`, the cases of `Check.atomOk`).
A control statement's anchor is a `JUMP` on its block's path whose target registers its nodes
give (`ctlOk`: an `ite`'s and a `match`'s arms, their contexts, parent, exits and joins, the
join on the block's path, a `match`'s table and selector's bound; a return and its bounds; a
call's and a dispatch's frame, return registers and returned words, its callee's contract on the
facts it names (`calleeOk`, `Check.callOk`); a tail call's next frame (`tailOk`)). A branch with an
arm that may return ends its block, which then may return (`xMr`), so no atom of the block rests
on an instruction past it.

**Kernel cost.** The state is taken apart by its recursor and rebuilt from its fields
(`enter`, `pop`): rebuilt from projections, each field would be a chain of projections through
every earlier state, re-evaluated at each read. A record and the lane a witness names are
evaluated where they are read (`seqN`): read lazily, each use of a field would shift its chunk
again. A large function is checked in ranges, each a declaration of its own (`codeRange`,
`partOk`): one declaration's kernel time grows faster than its positions.

**Status.** Every statement checked; a `match` whose table jump is not through a cell (kind `9`)
is rejected (the guest has none).
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Packed LeanVM.Guest.Core LeanVM.Semantics

@[expose] public section

/-! ## Lanes -/

def modeOf (m : ℕ) : DerefMode := bif Nat.beq m 0 then .cell else bif Nat.beq m 1 then .pc else .fp

def outOf (m : ℕ) : KeccakOutputCells := bif Nat.beq m 0 then .one else bif Nat.beq m 1 then .two else .all

/-- The instruction of a code lane, past its salt: a 3-bit opcode (`xor`, `mul`, `set`, `deref`,
`jump`, `keccak`), then its operands (offsets of 20 bits, a `DEREF`'s middle of 40, a `SET`'s limbs of 64). -/
def insOf (x : ℕ) : OffsetInstruction :=
  let t := fld x 20 3
  bif Nat.beq t 0 then .xor (fld x 23 20) (fld x 43 20) (fld x 63 20)
  else bif Nat.beq t 1 then .mul (fld x 23 20) (fld x 43 20) (fld x 63 20)
  else bif Nat.beq t 2 then .set (fld x 23 20) (fld x 43 64) (fld x 107 64)
  else bif Nat.beq t 3 then .deref (fld x 23 20) (fld x 43 40) (fld x 83 20) (modeOf (fld x 103 2))
  else bif Nat.beq t 4 then .jump (fld x 23 20) (fld x 43 20) (fld x 63 20)
  else .keccak (fld x 23 20) (fld x 43 20) (fld x 63 20) (fld x 83 20) (fld x 103 20) (fld x 123 20)
    (fld x 143 20) (fld x 163 20) (Nat.beq (fld x 183 1) 1) (Nat.beq (fld x 184 1) 1) (outOf (fld x 185 2))

/-- `insOf` with its operands evaluated first, for an instruction that enters a book. A lane's
numeral is hashed by its low limb, which lanes of one instruction share, so an operand left as a
field of the lane would make each of the kernel's cache lookups on it compare it with every such
lane's. -/
def insOfS (x : ℕ) : OffsetInstruction :=
  seqN (fld x 20 3) fun t ↦ seqN (fld x 23 20) fun a ↦ seqN (fld x 43 20) fun b ↦ seqN (fld x 63 20) fun c ↦
  bif Nat.beq t 0 then .xor a b c
  else bif Nat.beq t 1 then .mul a b c
  else bif Nat.beq t 2 then seqN (fld x 43 64) fun k0 ↦ seqN (fld x 107 64) fun k1 ↦ .set a k0 k1
  else bif Nat.beq t 3 then seqN (fld x 43 40) fun b ↦ seqN (fld x 83 20) fun c ↦ seqN (fld x 103 2) fun m ↦
    .deref a b c (modeOf m)
  else bif Nat.beq t 4 then .jump a b c
  else seqN (fld x 83 20) fun m3 ↦ seqN (fld x 103 20) fun tl ↦ seqN (fld x 123 20) fun b8 ↦
    seqN (fld x 143 20) fun cap ↦ seqN (fld x 163 20) fun out ↦ seqN (fld x 183 1) fun iO ↦
    seqN (fld x 184 1) fun oO ↦ seqN (fld x 185 2) fun oC ↦
    .keccak a b c m3 tl b8 cap out (Nat.beq iO 1) (Nat.beq oO 1) (outOf oC)

theorem insOfS_eq (x : ℕ) : insOfS x = insOf x := by
  simp only [insOfS, insOf, seqN_eq]

def modeNat : DerefMode → ℕ
  | .cell => 0
  | .pc => 1
  | .fp => 2

def outNat : KeccakOutputCells → ℕ
  | .one => 0
  | .two => 1
  | .all => 2

/-- Lane `x` holds `ins` (`laneIs_insOf`), field by field. -/
def laneIs (x : ℕ) : OffsetInstruction → Bool
  | .xor a b c => Nat.beq (fld x 20 3) 0 && Nat.beq (fld x 23 20) a && Nat.beq (fld x 43 20) b && Nat.beq (fld x 63 20) c
  | .mul a b c => Nat.beq (fld x 20 3) 1 && Nat.beq (fld x 23 20) a && Nat.beq (fld x 43 20) b && Nat.beq (fld x 63 20) c
  | .set o k0 k1 => Nat.beq (fld x 20 3) 2 && Nat.beq (fld x 23 20) o && Nat.beq (fld x 43 64) k0 && Nat.beq (fld x 107 64) k1
  | .deref a b c m => Nat.beq (fld x 20 3) 3 && Nat.beq (fld x 23 20) a && Nat.beq (fld x 43 40) b &&
      Nat.beq (fld x 83 20) c && Nat.beq (fld x 103 2) (modeNat m)
  | .jump a b c => Nat.beq (fld x 20 3) 4 && Nat.beq (fld x 23 20) a && Nat.beq (fld x 43 20) b && Nat.beq (fld x 63 20) c
  | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC => Nat.beq (fld x 20 3) 5 && Nat.beq (fld x 23 20) m0 &&
      Nat.beq (fld x 43 20) m1 && Nat.beq (fld x 63 20) m2 && Nat.beq (fld x 83 20) m3 && Nat.beq (fld x 103 20) tail &&
      Nat.beq (fld x 123 20) b8 && Nat.beq (fld x 143 20) cap && Nat.beq (fld x 163 20) out &&
      Nat.beq (fld x 183 1) iO.toNat && Nat.beq (fld x 184 1) oO.toNat && Nat.beq (fld x 185 2) (outNat oC)

theorem modeOf_modeNat (m : DerefMode) : modeOf (modeNat m) = m := by cases m <;> rfl

theorem outOf_outNat (o : KeccakOutputCells) : outOf (outNat o) = o := by cases o <;> rfl

theorem bool_of_bit {a : Bool} {y : ℕ} (h : Nat.beq y a.toNat = true) : Nat.beq y 1 = a := by
  rw [Nat.beq_eq] at h; subst h; cases a <;> rfl

/-- **A lane that `laneIs` accepts decodes to the instruction.** -/
theorem laneIs_insOf {x : ℕ} : ∀ {ins : OffsetInstruction}, laneIs x ins = true → insOf x = ins
  | .xor .., h | .mul .., h | .set .., h | .jump .., h => by
    simp only [laneIs, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    simp [insOf, h0, h1, h2, h3]
  | .deref .., h => by
    simp only [laneIs, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    simp [insOf, h0, h1, h2, h3, h4, modeOf_modeNat]
  | .keccak .., h => by
    simp only [laneIs, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    rw [Nat.beq_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h11
    simp [insOf, h0, h1, h2, h3, h4, h5, h6, h7, h8, h11, bool_of_bit h9, bool_of_bit h10, outOf_outNat]

/-- `keccakIns`, written out for the kernel (`keccakInsK_eq`). -/
def keccakInsK (m0 m1 m2 m3 tail b8 cap : ℕ) : List ℕ :=
  [m0, m1, m2, m3, tail, tail + 1, tail + 2, tail + 3, b8, cap, cap + 1, cap + 2, cap + 3]

theorem keccakInsK_eq (m0 m1 m2 m3 tail b8 cap : ℕ) :
    keccakInsK m0 m1 m2 m3 tail b8 cap = keccakIns m0 m1 m2 m3 tail b8 cap := by
  simp [keccakInsK, keccakIns, keccakInOff, List.range_succ]

/-- A code lane: a salt (`codeP` bits, its offset, which no check reads), the instruction (`insOf`,
168 bits), its run's block (16), the block's `cs`, `ce` (20 each), whether the offset acts
(`laneAct`, 1), a `JUMP`'s zero node (`laneZn`, 16) and the next offset that acts (`laneNA`, 20). -/
def codeW : ℕ := 281
/-- A code lane's first bits, its offset. The kernel hashes a numeral by its low 64 bits, which the
lanes of one instruction would share: salted, the lanes hash apart in the kernel's caches. -/
def codeP : ℕ := 20
/-- Lanes per leaf of the code's tree. -/
def codeC : ℕ := 16
/-- Statement records per chunk of `LCert.stmtS`. -/
def stmtC : ℕ := 17
/-- A statement's slot in `LCert.stmtS`: its position in `stmtP` bits, then its record (`slotRec`):
an `AtomRec` or a control statement's fields (`sKind`, …) below bit `229`, then the fields every
record has (`rFr`, `rArm`), then an atom's for the columns (`rKey`, `rN0`, `rN1`, bits `265` to `493`). -/
def stmtW : ℕ := 513
/-- A slot's first bits, its position, which no check reads. The kernel hashes a numeral by its low
64 bits, which the records of one kind of statement on the same cells share: led by the position,
the slots, and the walk's rests of a chunk (`St.ax`), hash apart in the kernel's caches. -/
def stmtP : ℕ := 20

/-- The record in slot `x`. Irreducible: the elaborator would otherwise unfold the shift of an
open slot. -/
@[irreducible] def slotRec (x : ℕ) : ℕ := Nat.shiftRight x stmtP

theorem slotRec_zero : slotRec 0 = 0 := by
  unfold slotRec
  exact Nat.zero_shiftRight _

def cellW : ℕ := 16
def cellC : ℕ := 256

/-! ## Justification nodes -/

/-- A node's kinds. A known cell `CellIs o v`: a `SET` that ran, an entry fact, a bounce, a product
of a frame address by a power of `g`, `main`'s power of `g` as its frame address. An atom
(`atomOf`): an instruction that ran, a copy (`MUL` by a cell known `1`), an equality (`XOR` into a
cell known `0`), a range check (`DEREF *(fp[x])`, `MUL fp[z] = fp[x]·fp[y]`, `DEREF *(fp[y])`,
`fp[z]` known `g^(k - 1)`). -/
def tagSet : ℕ := 0
def tagEntry : ℕ := 1
def tagBounce : ℕ := 2
def tagMulFpg : ℕ := 3
def tagMain : ℕ := 4
def tagIns : ℕ := 5
def tagCopy : ℕ := 6
def tagEq : ℕ := 7
def tagRange : ℕ := 8

/-- A justification node, holding once the run passed its point `pt` (an offset; an entry fact
holds from the start), from up to three witness offsets `w1`, `w2`, `w3` and two earlier nodes
`n1`, `n2`. A known cell's is `CellIs o (symOfNat st e)`; an atom's is `atomOf`'s, `o` and `e` its
cells (a range check's `x` and bound `k`). -/
structure NodeRec where
  tag : ℕ
  o : ℕ
  st : ℕ
  e : ℕ
  pt : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  n1 : ℕ
  n2 : ℕ

/-- Slots of 199 bits: `pt`, `w1` 20 each, `tag` 5, `o` 16, `st` 2, `e` 64, `w2`, `w3` 20 each, `n1`,
`n2` 16 each. The kernel hashes a numeral by its low 64 bits, so the slot starts with the fields
that tell nodes apart: with a field common to many nodes there (`e`, mostly `0`), their records'
hashes collide in the kernel's caches. -/
def nodeW : ℕ := 199
/-- Nodes per leaf of the nodes' tree. -/
def nodeC : ℕ := 8

def NodeRec.ofNat (x : ℕ) : NodeRec :=
  ⟨fld x 40 5, fld x 45 16, fld x 61 2, fld x 63 64, fld x 0 20, fld x 20 20, fld x 127 20, fld x 147 20,
    fld x 167 16, fld x 183 16⟩

/-- A control statement's soundness record, in its slot of `LCert.stmtS` (`slotRec`): `kind` 4
bits (`Cplc.ctlIte`, …), `blk` 16 and `anchor` 20 (where `CtlRec` has them), its first arm's block
`arm0` 16, six node indices `node k` of 16 bits, and three numbers `a`, `b`, `c` of 20 bits and
`d` of 16, by kind (`LCert.ctlOk`): a call's frame store `a`, callee entry `b`, side list `c`,
callee `d`; a tail call's next frame `a`; a `match`'s join `b`. -/
def sKind (x : ℕ) : ℕ := fld x 0 4
def sBlk (x : ℕ) : ℕ := fld x 4 16
def sAnchor (x : ℕ) : ℕ := fld x 20 20
def sArm0 (x : ℕ) : ℕ := fld x 40 16
def sNode (x k : ℕ) : ℕ := fld x (56 + 16 * k) 16
def sA (x : ℕ) : ℕ := fld x 152 20
def sB (x : ℕ) : ℕ := fld x 172 20
def sC (x : ℕ) : ℕ := fld x 192 20
def sD (x : ℕ) : ℕ := fld x 212 16
/-- A chained `match`'s (kind 7, no anchor of its own) position it chains from, table base and
number of arms, in its record's node slots. -/
def sPrev (x : ℕ) : ℕ := fld x 56 20
def sBase (x : ℕ) : ℕ := fld x 104 20
def sCount (x : ℕ) : ℕ := fld x 136 16
/-- `1` in a control statement's record, `0` in an atom's. -/
def rCtl (x : ℕ) : ℕ := fld x 228 1
/-- Every record's offset the run is at when the walk reaches its position (`St.lo`). -/
def rFr (x : ℕ) : ℕ := fld x 229 20
/-- At the first position after a branch statement, an arm of it (`LCert.enter`). -/
def rArm (x : ℕ) : ℕ := fld x 249 16

/-- Side lists' lanes: offsets of 20 bits, chunks of 64. -/
def sideW : ℕ := 20
def sideC : ℕ := 64

/-- A symbolic value from its tag (`0` zero, `1` a power of `g`, `2` a frame address) and exponent. -/
def symOfNat (st e : ℕ) : Exec.Sym := bif Nat.beq st 0 then .zero else bif Nat.beq st 1 then .gp e else .fpg e

/-- A node's value. -/
def NodeRec.sym (r : NodeRec) : Exec.Sym := symOfNat r.st r.e

def laneBid (x : ℕ) : ℕ := fld x 188 16
def laneCs (x : ℕ) : ℕ := fld x 204 20
def laneCe (x : ℕ) : ℕ := fld x 224 20
/-- `1` at an offset that acts: a control statement's anchor, or an arm's exit `JUMP`. -/
def laneAct (x : ℕ) : ℕ := fld x 244 1
/-- At a `JUMP` that does not act, the node saying its condition cell is zero. -/
def laneZn (x : ℕ) : ℕ := fld x 245 16
/-- The first offset from this one on that acts. -/
def laneNA (x : ℕ) : ℕ := fld x 261 20

/-- A block's offsets beside its layout record (`LCert.ext`): the deadline `dl` its atoms' witnesses
lie before (its `ce`, or a tail call's anchor plus one), the offset `xt` its run leaves by (its
exit `JUMP`, its `ce` falling through, or `done` when it returns), the join `jn` its run lands
at past its exit, and whether its run may return (`mr`: a `ret` or a tail call in it or a block
below it). Slots of `extW` bits: `dl`, `xt`, `jn` of 20 each, `mr` of 1. -/
def extW : ℕ := 61
def extC : ℕ := 16
def xDl (x : ℕ) : ℕ := fld x 0 20
def xXt (x : ℕ) : ℕ := fld x 20 20
def xJn (x : ℕ) : ℕ := fld x 40 20
def xMr (x : ℕ) : ℕ := fld x 60 1

/-- The resume offset after a `ret`, and an exit no run takes. -/
def done : ℕ := 2 ^ 20 - 1

/-! ## The witness book

The window checker's tests (`Check.lean`) search a book of atoms (`Check.Book`). A control
statement's record names the nodes its tests rest on; their atoms make a book (`bookW`'s filing)
and their known cells an environment, small and built where the test runs, so the window
checker's tests and their soundness lemmas apply unchanged. -/

/-- The atom of an instruction the run passed at pc `pc`. -/
def witAtom (pc : ℕ) : OffsetInstruction → Exec.Atom
  | .jump oc od of => .jump oc od of
  | .xor a b c => .instr pc (.xor a b c)
  | .mul a b c => .instr pc (.mul a b c)
  | .set o k0 k1 => .instr pc (.set o k0 k1)
  | .deref o1 o2 o3 m => .instr pc (.deref o1 o2 o3 m)
  | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC => .instr pc (.keccak m0 m1 m2 m3 tail b8 cap out iO oO oC)

/-- File `a` under `o`, at a depth that fits `o`. -/
noncomputable def addK (a : Exec.Atom) (B : Check.Book) (o : ℕ) : Check.Book := B.set (a :: Check.look B o) (o + 1) o

/-- File `a` under each of its keys. -/
noncomputable def addW (B : Check.Book) (a : Exec.Atom) : Check.Book := (Check.keys a).foldl (addK a) B

/-- **The book of witnesses' atoms.** -/
noncomputable def bookW (ws : List Exec.Atom) : Check.Book := ws.foldl addW .nil

/-- A function's local certificate. -/
structure LCert where
  lay : Layout
  code : RTree
  /-- The leaves of the code tree's left subtree (`RTree.chunk`). -/
  hc : ℕ
  cells : RTree
  hv : ℕ
  /-- The arms' ends, in pre-order (`foldL`). -/
  ends : List ℕ
  /-- The justification nodes (`NodeRec`), children before parents, and their count. -/
  nodes : RTree
  hn : ℕ
  nn : ℕ
  /-- The control statements' side lists (`sideW`-bit lanes, from a record's `c`): a call's return
  loads, then its facts (`factsAt`: a count, then nodes); a dispatch's return loads, its callees'
  indices, its facts; a `match`'s facts, then three exit nodes per arm; a tail call's and a
  return's facts. -/
  side : RTree
  hs : ℕ
  /-- Each block's `dl`, `xt`, `jn` (`extW`). -/
  blkx : RTree
  he : ℕ
  /-- Each cut's position and the offset the run is at there (`St.lo`), from cut `1`. -/
  cuts : List (ℕ × ℕ)
  /-- The function's entry pc, its numbers of parameters and returns, and whether it is `main`
  (`LocalOk` compares them with the code, the core function and the certificate). -/
  entry : ℕ
  nargs : ℕ
  nret : ℕ
  main : Bool
  /-- Each statement's record in position order (an atom's an `AtomRec`, a control statement's a
  `sKind`'s, each after its position in a slot of `stmtW` bits), in chunks of `stmtC`: the walk pops one at each statement.
  Only the fields the check reads are set: a record's block, an atom's witnesses, a control
  statement's anchor and (an `ite`'s) zero arm. -/
  stmtS : List ℕ

/-- The last statement of a list is a `ret`: the list never falls through its end. -/
def endsRet (ss : List Stmt) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false
    (fun s ss r ↦ bif ss.isEmpty then (match s with
      | .ret _ => true
      | _ => false) else r) ss

namespace LCert

variable (D : LCert)

noncomputable def lane (o : ℕ) : ℕ := RTree.get codeW codeC D.hc D.code o

/-- Block `b`'s offsets beside its layout record (`xDl`, `xXt`, `xJn`). -/
noncomputable def ext (b : ℕ) : ℕ := RTree.get extW extC D.he D.blkx b

/-- From offset `o` the run goes straight on to `t`: `o = t`, or no offset of `[o, t)` acts (`o` a code offset). -/
noncomputable def straight (o t : ℕ) : Bool :=
  Nat.beq o t || (Nat.blt o t && Nat.blt o D.lay.n && Nat.ble t (laneNA (D.lane o)))

/-- A block whose exit is `xt` is left from offset `lo`: it returned (`done`), or the run goes
straight on to the exit. -/
noncomputable def exitAt (xt lo : ℕ) : Bool := Nat.beq lo done || D.straight lo xt

noncomputable def cellAt (v : V) : ℕ := RTree.get cellW cellC D.hv D.cells v.idx

/-- Node `k`'s record. -/
noncomputable def node (k : ℕ) : NodeRec := NodeRec.ofNat (RTree.get nodeW nodeC D.hn D.nodes k)

/-- Offset `w` ran by the time the run reaches offset `p`: `w ≤ p`, its block's range holding `p`. -/
noncomputable def domBy (w p : ℕ) : Bool := Nat.blt w D.lay.n && Nat.ble w p && Nat.blt p (laneCe (D.lane w))

/-- Node record `c` is a known cell holding when the run reaches `p`: an entry fact, or its point
ran by `p`. -/
noncomputable def childAt (c : NodeRec) (p : ℕ) : Bool :=
  Nat.blt c.tag tagIns && (Nat.beq c.tag tagEntry || D.domBy c.pt p)

/-- **Node `k`**, against the code's lanes, the facts and its children (earlier nodes): its witnesses
ran by its point (`domBy`), its children by then (`childAt`). -/
noncomputable def nodeOk (F : Exec.Facts) (k : ℕ) : Bool :=
  seqN (RTree.get nodeW nodeC D.hn D.nodes k) fun x ↦
  let r := NodeRec.ofNat x
  seqN r.tag fun t ↦
  bif Nat.beq t tagSet then
    D.domBy r.w1 r.pt && (match insOf (D.lane r.w1) with
      | .set o k0 k1 => Nat.beq o r.o && (match F.symOf k0 k1 with
        | some s => Exec.Sym.beq s r.sym
        | none => false)
      | _ => false)
  else bif Nat.beq t tagEntry then
    (match (Exec.envOf F.env).get r.o with
      | some s => Exec.Sym.beq s r.sym
      | none => false)
  else bif Nat.beq t tagBounce then
    Nat.beq r.st 2 && Nat.beq r.e 0 && D.domBy r.w1 r.pt && D.domBy r.w2 r.pt &&
      (match insOf (D.lane r.w1), insOf (D.lane r.w2) with
        | .deref h 0 x .cell, .deref h' 0 _ .fp => Nat.beq x r.o && Nat.beq h' h
        | _, _ => false)
  else bif Nat.beq t tagMulFpg then
    seqN (RTree.get nodeW nodeC D.hn D.nodes r.n1) fun xa ↦
    seqN (RTree.get nodeW nodeC D.hn D.nodes r.n2) fun xb ↦
    let a := NodeRec.ofNat xa
    let b := NodeRec.ofNat xb
    Nat.blt r.n1 k && Nat.blt r.n2 k && Nat.beq r.st 2 && Nat.beq a.st 2 && Nat.beq b.st 1 &&
      Nat.beq r.e (a.e + b.e) && D.domBy r.w1 r.pt && D.childAt a r.pt && D.childAt b r.pt &&
      (match insOf (D.lane r.w1) with
        | .mul x y z => Nat.beq z r.o && Nat.beq x a.o && Nat.beq y b.o
        | _ => false)
  else bif Nat.beq t tagMain then
    seqN (RTree.get nodeW nodeC D.hn D.nodes r.n1) fun xa ↦
    let a := NodeRec.ofNat xa
    F.fpOne && Nat.blt r.n1 k && Nat.beq r.st 2 && Nat.beq a.st 1 && Nat.beq a.e r.e && Nat.beq a.o r.o &&
      D.childAt a r.pt
  else bif Nat.beq t tagIns then D.domBy r.w1 r.pt
  else
    seqN (RTree.get nodeW nodeC D.hn D.nodes r.n1) fun xa ↦
    let a := NodeRec.ofNat xa
    Nat.blt r.n1 k && D.domBy r.w1 r.pt && D.childAt a r.pt &&
    bif Nat.beq t tagCopy then
      Nat.beq a.st 1 && Nat.beq a.e 0 && (match insOf (D.lane r.w1) with
        | .mul x y z => Nat.beq z r.o && ((Nat.beq a.o y && Nat.beq x r.e) || (Nat.beq a.o x && Nat.beq y r.e))
        | _ => false)
    else bif Nat.beq t tagEq then
      Nat.beq a.st 0 && (match insOf (D.lane r.w1) with
        | .xor x y z => Nat.beq z a.o && Nat.beq x r.o && Nat.beq y r.e
        | _ => false)
    else bif Nat.beq t tagRange then
      Nat.beq a.st 1 && Nat.blt a.e (2 ^ 63) && Nat.beq r.e (a.e + 1) && D.domBy r.w2 r.pt && D.domBy r.w3 r.pt &&
        (match insOf (D.lane r.w1), insOf (D.lane r.w2), insOf (D.lane r.w3) with
          | .deref x 0 _ .cell, .mul x' y z, .deref y' 0 _ .cell =>
            Nat.beq x r.o && Nat.beq x' x && Nat.beq y' y && Nat.beq z a.o
          | _, _, _ => false)
    else false

/-- **The nodes**, each against what it cites. -/
noncomputable def nodesOk (F : Exec.Facts) : Bool := Layout.allBelow (D.nodeOk F) D.nn

/-- Node `k`, if its fact holds in a block of range `[cs, ce)`: an entry fact, or its point an
offset whose block's range holds `cs`, before `ce` (an offset the block's atoms may rest on). -/
noncomputable def nodeAt (k cs ce : ℕ) : Option NodeRec :=
  seqN (RTree.get nodeW nodeC D.hn D.nodes k) fun x ↦
  let r := NodeRec.ofNat x
  bif Nat.blt k D.nn && Nat.blt r.tag tagIns && (Nat.beq r.tag tagEntry || (Nat.blt r.pt D.lay.n &&
      (seqN (D.lane r.pt) fun y ↦ Nat.ble (laneCs y) cs && Nat.blt cs (laneCe y)) && Nat.blt r.pt ce)) then some r
  else none

/-- Side list lane `i`. -/
noncomputable def sideAt (i : ℕ) : ℕ := RTree.get sideW sideC D.hs D.side i

/-- Offset `w` ran before the run reached offset `x`: `w < x`, its block's range holding `x`. -/
noncomputable def ranBy (w x : ℕ) : Bool := Nat.blt w x && Nat.blt x (laneCe (D.lane w))

/-- Node `k`, if its fact holds when the run reaches offset `x`: an entry fact, or its point ran by
then. -/
noncomputable def nodeBy (k x : ℕ) : Option NodeRec :=
  seqN (RTree.get nodeW nodeC D.hn D.nodes k) fun y ↦
  let r := NodeRec.ofNat y
  bif Nat.blt k D.nn && (Nat.beq r.tag tagEntry || D.ranBy r.pt x) then some r else none

/-- The atom of an atom node (`tagIns` and after), its numbers evaluated first (`insOfS`); a known
cell's node is none. -/
noncomputable def atomOf (r : NodeRec) : Option Exec.Atom :=
  seqN r.o fun o ↦ seqN r.e fun e ↦
  bif Nat.beq r.tag tagIns then seqN r.w1 fun w ↦ seqN (D.entry + w) fun pc ↦ some (witAtom pc (insOfS (D.lane w)))
  else bif Nat.beq r.tag tagCopy then some (.copy o e)
  else bif Nat.beq r.tag tagEq then some (.eq o e)
  else bif Nat.beq r.tag tagRange then
    (match insOfS (D.lane r.w2) with
      | .mul _ y _ => some (.range o y e)
      | _ => none)
  else none

/-- The facts of the `k` nodes of the side list from `i`, each holding when the run reaches `x`,
added to the book `B` (an atom node's atom) and the environment `ψ` (a known cell's value). -/
noncomputable def factsFrom (x : ℕ) : ℕ → ℕ → Check.Book → Exec.Trie Exec.Sym → Option (Check.Book × Exec.Trie Exec.Sym) :=
  Nat.rec (motive := fun _ ↦ ℕ → Check.Book → Exec.Trie Exec.Sym → Option (Check.Book × Exec.Trie Exec.Sym))
    (fun _ B ψ ↦ some (B, ψ))
    (fun _ rest i B ψ ↦ seqN (D.sideAt i) fun n ↦
      Option.rec (motive := fun _ ↦ Option (Check.Book × Exec.Trie Exec.Sym)) none
        (fun r ↦ bif Nat.blt r.tag tagIns then (ψ.set r.sym (r.o + 1) r.o).seq fun ψ ↦ rest (i + 1) B ψ
          else Option.rec (motive := fun _ ↦ Option (Check.Book × Exec.Trie Exec.Sym)) none
            (fun a ↦ (addW B a).seq fun B ↦ rest (i + 1) B ψ) (D.atomOf r))
        (D.nodeBy n x))

/-- **The facts a control statement names**: the side list at `i` holds their number `k`, then
`k` nodes, each holding when the run reaches `x`; their book and environment (`factsFrom`). -/
noncomputable def factsAt (x i : ℕ) : Option (Check.Book × Exec.Trie Exec.Sym) :=
  seqN (D.sideAt i) fun k ↦ D.factsFrom x k (i + 1) .nil .nil

/-! ## Whole-vector checks -/

/-- The code from offset `o`, against the lanes of the current leaf `x` (`k` left in it), the
leaves `ls` after it, and the current run (its block `b`, range `[cs, ce)`, end `e`, index `r`). -/
noncomputable def codeFrom (code : List OffsetInstruction) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ _ ↦ true)
    (fun ins _ rest o x k ls b cs ce e r ↦
      -- the next leaf when this one is used up, the next run when this one has ended
      Bool.rec
        (List.rec (motive := fun _ ↦ Bool) false
          (fun x' ls' _ ↦ codeAt ins rest o x' codeC ls' b cs ce e r) ls)
        (codeAt ins rest o x k ls b cs ce e r) (Nat.blt 0 k))
  code
where
  /-- `ins` at `o` against lane `x`'s low bits. -/
  codeAt (ins : OffsetInstruction) (rest : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
      (o x k : ℕ) (ls : List ℕ) (b cs ce e r : ℕ) : Bool :=
    let go (b cs ce e r : ℕ) : Bool :=
      let y := Nat.mod x (Nat.pow 2 codeW)
      laneIs y ins && Nat.beq (laneBid y) b && Nat.beq (laneCs y) cs && Nat.beq (laneCe y) ce &&
        seqN (o + 1) fun o ↦ seqN (k - 1) fun k ↦ rest o (Nat.shiftRight x codeW) k ls b cs ce e r
    Bool.rec (go b cs ce e r)
      (let R := D.lay.run (r + 1)
       let B := D.lay.blk R.b
       Nat.beq R.x o && seqN R.b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦
         seqN (D.lay.rEnd (r + 1)) fun e ↦ go b cs ce e (r + 1)) (Nat.beq o e)

/-- **The code's lanes**: offset `o`'s is the instruction at `o`, and its run's block and range. -/
noncomputable def codeOk (f : CompiledFunction) : Bool :=
  let R := D.lay.run 0
  let B := D.lay.blk R.b
  Nat.beq f.code.length D.lay.n &&
    List.rec (motive := fun _ ↦ Bool) false
      (fun x ls _ ↦ seqN R.b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ seqN (D.lay.rEnd 0) fun e ↦
        D.codeFrom f.code 0 x codeC ls b cs ce e 0) (D.code.leaves)

/-- The lane after the current one: the next of leaf `x` (`k` lanes left in it), or the first of
the next leaf. -/
noncomputable def nextLane (x k : ℕ) (ls : List ℕ) : ℕ :=
  Bool.rec (List.rec (motive := fun _ ↦ ℕ) 0 (fun x' _ _ ↦ Nat.mod x' (Nat.pow 2 codeW)) ls)
    (Nat.mod (Nat.shiftRight x codeW) (Nat.pow 2 codeW)) (Nat.blt 1 k)

/-- An offset `o` of lane `y` that does not act: no `JUMP`, or one whose condition cell its zero
node (`laneZn`) gives when the run reaches `o`. -/
noncomputable def plainOk (o y : ℕ) : Bool :=
  match insOf y with
  | .jump oc _ _ => Option.rec (motive := fun _ ↦ Bool) false (fun r ↦ Nat.blt r.tag tagIns && Nat.beq r.o oc && Nat.beq r.st 0)
      (D.nodeBy (laneZn y) o)
  | _ => true

/-- **The paths are straight** at the `m` offsets from `o`, against the lanes of the current leaf
`x` (`k` left in it) and the leaves `ls` after it: an offset that acts is its own `laneNA`; one
that does not is `plainOk`, the next offset on its block's path or past its block's range, with
the next's `laneNA`. -/
noncomputable def spineFrom : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → List ℕ → Bool) (fun _ _ _ _ ↦ true)
    (fun _ rest o x k ls ↦
      Bool.rec
        (List.rec (motive := fun _ ↦ Bool) false (fun x' ls' _ ↦ spineAt rest o x' codeC ls') ls)
        (spineAt rest o x k ls) (Nat.blt 0 k))
where
  /-- Offset `o` against lane `x`'s low bits. -/
  spineAt (rest : ℕ → ℕ → ℕ → List ℕ → Bool) (o x k : ℕ) (ls : List ℕ) : Bool :=
    seqN (Nat.mod x (Nat.pow 2 codeW)) fun y ↦
    (bif Nat.beq (laneAct y) 1 then Nat.beq (laneNA y) o
     else D.plainOk o y && Nat.blt (o + 1) D.lay.n && (seqN (nextLane x k ls) fun z ↦
       (Nat.beq (laneBid z) (laneBid y) || Nat.beq (o + 1) (laneCe y)) && Nat.beq (laneNA y) (laneNA z))) &&
      seqN (o + 1) fun o ↦ seqN (k - 1) fun k ↦ rest o (Nat.shiftRight x codeW) k ls

/-- `spineFrom` at the `m` offsets from `a`, a multiple of `codeC`. -/
noncomputable def spineRange (a m : ℕ) : Bool :=
  Nat.beq (Nat.mod a codeC) 0 &&
    List.rec (motive := fun _ ↦ Bool) false (fun x ls _ ↦ D.spineFrom m a x codeC ls)
      (Core.dropR D.code.leaves (Nat.div a codeC))

/-- **The paths are straight**, at every offset. -/
noncomputable def spineOk : Bool := D.spineRange 0 D.lay.n

/-- **The trees' shapes**: the code's, the cells', the nodes', the side lists' and the blocks'
offsets'. -/
noncomputable def shapeOk : Bool :=
  RTree.treeOk D.code D.hc && RTree.treeOk D.cells D.hv && RTree.treeOk D.nodes D.hn &&
    RTree.treeOk D.side D.hs && RTree.treeOk D.blkx D.he

/-- **The root block** of a body of `n` positions: there is one, of context `⟨n, 0, 0⟩` (the walk's
first state, and `stAt`'s). -/
noncomputable def rootOk (n : ℕ) : Bool :=
  let B := D.lay.blk 0
  Nat.blt 0 D.lay.nb && Nat.beq B.se n && Nat.beq B.br 0 && Nat.beq B.sa 0

/-- The cells of `vs` are `base`, `base + 1`, …. -/
noncomputable def runFrom (vs : List V) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun v _ r base ↦ Nat.beq (D.cellAt v) base && r (base + 1)) vs

/-- **The blocks' contexts are distinct**: in block order, a block's first position is before the
next block's, or the block holds no statement and its first position is at most the next's (so a
statement's context names one block). Neighbours of one context (empty arms of one branch) have
one parent and one join. -/
noncomputable def ctxOk : Bool :=
  Layout.allBelow (fun c ↦
    let B := D.lay.blk c
    let B' := D.lay.blk (c + 1)
    Nat.blt B.sa B'.sa || Nat.beq B.sa B.se && Nat.ble B.sa B'.sa &&
      (bif Nat.beq B.sa B'.sa && Nat.beq B'.sa B'.se then
        Nat.beq B.br B'.br && Nat.beq B.par B'.par && Nat.beq (xJn (D.ext c)) (xJn (D.ext (c + 1)))
      else true))
    (D.lay.nb - 1)

/-- **The blocks' deadlines** are inside their ranges. -/
noncomputable def extOk : Bool := Layout.allBelow (fun c ↦ Nat.ble (xDl (D.ext c)) (D.lay.blk c).ce) D.lay.nb

/-- The cuts from top-level statement `k` at position `p` of the statements left: the starts `ts`
left (`Cut.start`) each a statement after the first, the cuts' records `ps` left each at its
statement's position. -/
noncomputable def cutsFrom : List Stmt → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool)
    (fun _ _ ts ps ↦ ts.isEmpty && ps.isEmpty)
    (fun s _ rest k p ts ps ↦
      List.rec (motive := fun _ ↦ Bool) (rest (k + 1) (p + size s) ts ps)
        (fun t ts' _ ↦ bif Nat.beq t k then
            Nat.blt 0 k && List.rec (motive := fun _ ↦ Bool) false
              (fun r ps' _ ↦ Nat.beq r.1 p && rest (k + 1) (p + size s) ts' ps') ps
          else rest (k + 1) (p + size s) ts ps) ts)

/-- **The cuts** (`LCert.cuts`): one per `Cert.cuts`, at its start's position, the starts
increasing, each offset in the code or `done` (a cut at a chained `match`, the run at none of its
offsets). -/
noncomputable def cutsOk (C : Check.Cert) (cf : Fn) : Bool :=
  cutsFrom cf.body 0 0 (C.cuts.map (·.start)) D.cuts && D.cuts.all (fun r ↦ Nat.ble r.2 D.lay.n || Nat.beq r.2 done)

/-- **The header**: the entry, the numbers of parameters and returns, `main`, as the code, the core
function and the certificate have them; the parameters in the cells from `2`; the body ending in a
`ret`. -/
noncomputable def headerOk (f : CompiledFunction) (cf : Fn) (C : Check.Cert) : Bool :=
  Nat.beq D.entry f.entryPc && Nat.beq D.nargs cf.params.length && Nat.beq D.nret C.nret &&
    (D.main == C.facts.fpOne) && D.runFrom cf.params 2 && endsRet cf.body

/-- **The cells**: value `v`'s is `Cert.locs`' (the cells' tree holds them, `RTree.Holds`). -/
noncomputable def cellsOk (C : Check.Cert) : Bool := RTree.lanesOk cellW cellC D.cells C.locs

/-! ## Statements -/

/-- The walk's state: the current block, its range, context and deadline (`xDl`), the offset `lo`
the run is at (where the block's last control statement resumes, `done` after a `ret`), the
cuts passed `ci` and the cuts left `cr` (`LCert.cuts`), the bounds the calls so far established
`pb` (each `(e, cell, n)`: `fp[cell] = g^k`, `k < n`, after a call in a block whose context ends at
`e`), the position `tl` the next statement must be at (`0`: none), and the statement records left:
the current chunk `ax` (`ak` records), the chunks after it. -/
structure St where
  b : ℕ
  cs : ℕ
  ce : ℕ
  c : Ctx
  dl : ℕ
  lo : ℕ
  ci : ℕ
  cr : List (ℕ × ℕ)
  pb : List (ℕ × ℕ × ℕ)
  tl : ℕ
  ax : ℕ
  ak : ℕ
  ar : List ℕ

/-- The record at position `p`, in its chunk `x` of the chunks from `p`'s. -/
noncomputable def recAtP (p : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0
    (fun x _ _ ↦ slotRec (Nat.mod (Nat.shiftRight x (stmtW * Nat.mod p stmtC)) (Nat.pow 2 stmtW)))
    (Core.dropR D.stmtS (Nat.div p stmtC))

/-- The offset the run is at when a block of context `⟨e, t, a⟩` is entered at position `q` by
record `y`: its start `cs` at its first position, else (back from a branch statement's arms) the
join of the branch statement of block `b` ending at `q`, named by an arm of it (`rArm y`) and read
from its own record, at a position before `q` (so one the walk checked): an `ite`'s nonzero arm's
end, the join `b` of a `match` (kinds `2`, `7`) ending at `q` (its record's `a`, which its check
pins); `done` after one whose arms are chained, where only the chained `match` may follow (`tl`). -/
noncomputable def loIn (b cs a q y : ℕ) : Option ℕ :=
  bif Nat.beq a q then some cs
  else seqN (rArm y) fun r ↦
    let A := D.lay.blk r
    seqN (D.recAtP A.br) fun yb ↦
    bif Nat.blt 0 r && Nat.blt r D.lay.nb && Nat.beq A.par b && Nat.blt A.br q && Nat.beq (rCtl yb) 1 &&
        Nat.beq (sBlk yb) b then
      bif Nat.beq (sKind yb) 1 then
        (let N := D.lay.blk (D.lay.blk (sArm0 yb)).hi
         bif Nat.beq N.se q then some N.ce else none)
      else bif (Nat.beq (sKind yb) 2 || Nat.beq (sKind yb) 7) && Nat.beq A.se q && Nat.beq (sA yb) q then
        some (sB yb) else none
    else none

/-- The state at a statement of block `b`, context `c`, position `q`, record `y`: the same block, or
`b` read, its context compared and `lo` set (`loIn`); either way the record's `rFr` is `lo`. The
state is taken apart by its recursor and rebuilt from its fields, never from projections of it,
so a field is never a chain of projections through the earlier states. -/
noncomputable def enter (st : St) (b : ℕ) (c : Ctx) (y q : ℕ) : Option St :=
  St.rec (motive := fun _ ↦ Option St) (fun b0 _ _ c0 _ lo0 ci cr pb tl ax ak ar ↦
    Ctx.rec (motive := fun _ ↦ Option St) (fun e0 t0 a0 ↦
      Ctx.rec (motive := fun _ ↦ Option St) (fun e t a ↦
        bif Nat.beq e0 e && Nat.beq t0 t && Nat.beq a0 a && Nat.beq b0 b then
          bif Nat.beq (rFr y) lo0 then some st else none
        else
          let B := D.lay.blk b
          bif Nat.blt b D.lay.nb && Nat.beq B.se e && Nat.beq B.br t && Nat.beq B.sa a then
            bindO (D.loIn b B.cs a q y) fun lo ↦
            bif Nat.beq (rFr y) lo then
              seqN b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ seqN (xDl (D.ext b)) fun dl ↦ seqN lo fun lo ↦
                some ⟨b, cs, ce, ⟨e, t, a⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩
            else none
          else none) c) c0) st

/-- The next statement record and the state after it. The record is left a term of its slot
(`slotRec`), so the kernel's caches hash its fields by the slot's position. -/
noncomputable def pop (st : St) : Option (ℕ × St) :=
  St.rec (motive := fun _ ↦ Option (ℕ × St)) (fun b cs ce c dl lo ci cr pb tl ax ak ar ↦
    Nat.rec (motive := fun _ ↦ Option (ℕ × St))
      (List.rec (motive := fun _ ↦ Option (ℕ × St)) none
        (fun x xs _ ↦ seqN (Nat.mod x (Nat.pow 2 stmtW)) fun y ↦ seqN (Nat.shiftRight x stmtW) fun ax ↦
          some (slotRec y, ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, stmtC - 1, xs⟩)) ar)
      (fun k _ ↦ seqN (Nat.mod ax (Nat.pow 2 stmtW)) fun y ↦ seqN (Nat.shiftRight ax stmtW) fun ax ↦
        some (slotRec y, ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, k, ar⟩)) ak) st

/-- At position `q`, a cut's: the run goes straight on from `lo` to its offset, now `lo`, the cut
passed. -/
noncomputable def cross (st : St) (q : ℕ) : Option St :=
  St.rec (motive := fun _ ↦ Option St) (fun b cs ce c dl lo ci cr pb tl ax ak ar ↦
    List.rec (motive := fun _ ↦ Option St) (some st)
      (fun r rs _ ↦ bif Nat.beq r.1 q then
          bif D.straight lo r.2 then seqN (ci + 1) fun ci ↦ seqN r.2 fun o ↦ some ⟨b, cs, ce, c, dl, o, ci, rs, pb, tl, ax, ak, ar⟩
          else none
        else some st) cr) st

/-- The offset the current block's atoms' witnesses lie before: the next cut's in the body, else
the block's deadline. A cut at a chained `match` (offset `done`) gives the start of the first arm
of the `match` it chains from (`sPrev` of the cut's record), past the chain's anchor. -/
noncomputable def lim (st : St) : ℕ :=
  bif Nat.beq st.b 0 then
    List.rec (motive := fun _ ↦ ℕ) st.dl
      (fun r _ _ ↦ bif Nat.beq r.2 done then (D.lay.blk (sArm0 (D.recAtP (sPrev (D.recAtP r.1))))).cs else r.2) st.cr
  else st.dl

/-- The state with the run at `lo`, the bounds `pb`, the tail position `tl`. -/
noncomputable def St.set (st : St) (lo : ℕ) (pb : List (ℕ × ℕ × ℕ)) (tl : ℕ) : St :=
  St.rec (motive := fun _ ↦ St) (fun b cs ce c dl _ ci cr _ _ ax ak ar ↦ ⟨b, cs, ce, c, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩) st

/-- The state with the run at `lo`. -/
noncomputable def St.at (st : St) (lo : ℕ) : St := st.set lo st.pb st.tl

/-- Witness `k` of an atom record: its instruction, if it is one whose block's range holds the
block's start `cs` and that lies before the block's end `ce`. -/
noncomputable def witAt (r : AtomRec) (k cs ce : ℕ) : Option OffsetInstruction :=
  seqN (r.wit k) fun w1 ↦
  bif Nat.beq w1 0 then none else
  seqN (w1 - 1) fun w ↦ seqN (D.lane w) fun x ↦
  bif Nat.blt w D.lay.n && Nat.ble (laneCs x) cs && Nat.blt cs (laneCe x) && Nat.blt w ce then some (insOf x)
  else none

/-- `p` of the witness `k`, `false` without one. -/
noncomputable def witIs (r : AtomRec) (k cs ce : ℕ) (p : OffsetInstruction → Bool) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false p (D.witAt r k cs ce)

def isSet (o k0 k1 : ℕ) : OffsetInstruction → Bool
  | .set o' a b => Nat.beq o' o && Nat.beq a k0 && Nat.beq b k1
  | _ => false

def isMul (d a b : ℕ) : OffsetInstruction → Bool
  | .mul x y z => Nat.beq z d && ((Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a))
  | _ => false

def isLoad (d p off : ℕ) : OffsetInstruction → Bool
  | .deref o1 o2 o3 .cell => Nat.beq o1 p && Nat.beq o2 off && Nat.beq o3 d
  | _ => false

/-- `fp[a] = fp[b]`: one cell, `MUL` of one by a `SET` one, or `XOR` into a `SET` zero. -/
noncomputable def sameOk (r : AtomRec) (cs ce a b : ℕ) : Bool :=
  Nat.beq a b || D.witIs r 0 cs ce fun
    | .mul x y z =>
      ((Nat.beq z a && Nat.beq x b) || (Nat.beq z b && Nat.beq x a)) && D.witIs r 1 cs ce (isSet y 1 0) ||
        ((Nat.beq z a && Nat.beq y b) || (Nat.beq z b && Nat.beq y a)) && D.witIs r 1 cs ce (isSet x 1 0)
    | .xor x y z => ((Nat.beq x a && Nat.beq y b) || (Nat.beq x b && Nat.beq y a)) && D.witIs r 1 cs ce (isSet z 0 0)
    | _ => false

/-- The cells of `vs` are `cs`. -/
noncomputable def cellsAre (vs : List V) (cs : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) (fun cs ↦ List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) cs)
    (fun v _ r cs ↦ List.rec (motive := fun _ ↦ Bool) false (fun c cs _ ↦ Nat.beq (D.cellAt v) c && r cs) cs) vs cs

/-- A frame address's base `fp[x] = fp·g^e`, by the node the record's `aux` names (plus one). -/
noncomputable def baseAt (r : AtomRec) (cs ce x : ℕ) : Option ℕ :=
  bif Nat.beq r.aux 0 then none else
  Option.rec (motive := fun _ ↦ Option ℕ) none
    (fun n ↦ bif Nat.beq n.o x && Nat.beq n.st 2 then some n.e else none) (D.nodeAt (r.aux - 1) cs ce)

/-- **An atom from its witnesses**, in a block of range `[cs, ce)`. -/
noncomputable def atomOk (F : Exec.Facts) (r : AtomRec) (cs ce : ℕ) : Atom → Bool
  | .const d x => D.witIs r 0 cs ce (isSet (D.cellAt d) (Check.limbNat x 0) (Check.limbNat x 1))
  | .add d a b => D.witIs r 0 cs ce fun
      | .xor x y z => Check.perm3 x y z (D.cellAt a) (D.cellAt b) (D.cellAt d)
      | _ => false
  | .mul d a b => D.witIs r 0 cs ce (isMul (D.cellAt d) (D.cellAt a) (D.cellAt b))
  | .copy d s => D.sameOk r cs ce (D.cellAt d) (D.cellAt s)
  | .assertEq a b => D.sameOk r cs ce (D.cellAt a) (D.cellAt b)
  | .load d p off => D.witIs r 0 cs ce (isLoad (D.cellAt d) (D.cellAt p) off)
  | .touch d p => D.witIs r 0 cs ce (isLoad (D.cellAt d) (D.cellAt p) 0)
  | .assertNe x i p =>
      let cp := D.cellAt p
      D.witIs r 0 cs ce (isMul cp (D.cellAt x) (D.cellAt i)) && D.witIs r 1 cs ce (isSet cp 1 0)
  | .rangeCheck x y t1 t2 k =>
      let cx := D.cellAt x
      let cy := D.cellAt y
      D.witIs r 0 cs ce (isLoad (D.cellAt t1) cx 0) && D.witIs r 1 cs ce (isMul (D.cellAt k) cx cy) &&
        D.witIs r 2 cs ce (isLoad (D.cellAt t2) cy 0)
  | .assertInK a b => D.witIs r 0 cs ce fun
      | .jump _ od of => Nat.beq od (D.cellAt a) && Nat.beq of (D.cellAt b)
      | _ => false
  | .keccak ins outs inOdd outOdd => D.witIs r 0 cs ce fun
      | .keccak m0 m1 m2 m3 tail b8 cap out iO oO oC =>
        (iO == inOdd) && (oO == outOdd) && D.cellsAre ins (keccakInsK m0 m1 m2 m3 tail b8 cap) &&
          D.cellsAre outs (keccakOuts out oC.cellCount) &&
          List.rec (motive := fun _ ↦ Bool) false (fun o _ _ ↦ Nat.beq (D.cellAt o) out) outs
      | _ => false
  | .frameAddr p run => D.witIs r 0 cs ce fun
      | .mul x y z => Nat.beq z (D.cellAt p) &&
          (match D.baseAt r cs ce x, D.witAt r 1 cs ce with
            | some e1, some (.set o k0 k1) => Nat.beq o y && Nat.beq k1 0 &&
                (match F.symOf k0 0 with
                  | some (.gp e2) => D.runFrom run (e1 + e2)
                  | _ => false)
            | _, _ => false)
      | _ => false
  | .hint _ => true

/-- A control statement's anchor: a `JUMP` on block `b`'s path. -/
noncomputable def anchorJump (x b : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let y := D.lane x
  bif Nat.blt x D.lay.n && Nat.beq (laneBid y) b then
    (match insOf y with
      | .jump oc od of => some (oc, od, of)
      | _ => none)
  else none

/-- Node `k` says `fp[o] = symOfNat st e` when the run reaches `x`. -/
noncomputable def nodeIs (k x o st e : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun r ↦ Nat.blt r.tag tagIns && Nat.beq r.o o && Nat.beq r.st st && Nat.beq r.e e)
    (D.nodeBy k x)

/-- Node `k` says `fp[o]` is a power of `g` (so nonzero) when the run reaches `x`. -/
noncomputable def nonzeroBy (k x o : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun r ↦ Nat.blt r.tag tagIns && Nat.beq r.o o && Nat.beq r.st 1)
    (D.nodeBy k x)

/-- A jump at `w` of block `b` to the function's offset `t`: taken (its condition a node's power of
`g`, node `n0`), to `g^(entry + t)` (node `n1`) in this frame (node `n2`). -/
noncomputable def goesN (w b t n0 n1 n2 : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false
    (fun j ↦ D.nonzeroBy n0 w j.1 && D.nodeIs n1 w j.2.1 1 (D.entry + t) && D.nodeIs n2 w j.2.2 2 0)
    (D.anchorJump w b)

/-- `goesN` by the nodes `k` to `k + 2` of record `y`. -/
noncomputable def goesTo (y w b t k : ℕ) : Bool := D.goesN w b t (sNode y k) (sNode y (k + 1)) (sNode y (k + 2))

/-- The call's frame and return at anchor `x` (the jump's `of` is the frame cell `q`): `DEREF
fp[q]·g^0 ← pc` just before it, run by then (so the callee returns to `x + 1`), and `DEREF fp[q]·g^1
← fp` at `a - 1` (`a` of the record) before it. The arguments' stores are facts of the call's
(`Check.storesOk`). -/
noncomputable def frameOk (y x q : ℕ) : Bool :=
  D.ranBy (x - 1) x && (match insOf (D.lane (x - 1)) with
    | .deref q' 0 _ .pc => Nat.beq q' q
    | _ => false) &&
  Nat.blt 0 (sA y) && D.ranBy (sA y - 1) x && (match insOf (D.lane (sA y - 1)) with
    | .deref q' 1 _ .fp => Nat.beq q' q
    | _ => false)

/-- A dispatch's frame and return at anchor `x` (the jump's `of` is the frame cell `q`): `DEREF
fp[q]·g^0 ← fp[c]` at `b - 1`, `fp[c]` the return pc `g^(entry + x + 1)` (node `0`), and `DEREF
fp[q]·g^1 ← fp` at `a - 1`, both before it (its table read sits between them and the jump). -/
noncomputable def dispFrameOk (y x q : ℕ) : Bool :=
  Nat.blt 0 (sB y) && D.ranBy (sB y - 1) x && (match insOf (D.lane (sB y - 1)) with
    | .deref q' 0 c .cell => Nat.beq q' q && D.nodeIs (sNode y 0) x c 1 (D.entry + x + 1)
    | _ => false) &&
  Nat.blt 0 (sA y) && D.ranBy (sA y - 1) x && (match insOf (D.lane (sA y - 1)) with
    | .deref q' 1 _ .fp => Nat.beq q' q
    | _ => false)

/-- The returned words read back from the frame `fp[q]` by the offsets of the side list from `i`,
each after the anchor `x`: `DEREF fp[q]·g^(2 + nargs + k) = fp[cell rets[k]]`; the offset past them
all and past `x`, where the call resumes. -/
noncomputable def loadsTo (i q nargs x : ℕ) (rets : List V) : Option ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → Option ℕ) (fun _ lo ↦ some lo)
    (fun v _ r k lo ↦ seqN (D.sideAt (i + k)) fun w ↦
      bif Nat.blt x w && Nat.blt w D.lay.n && (match insOf (D.lane w) with
        | .deref q' o c .cell => Nat.beq q' q && Nat.beq o (2 + nargs + k) && Nat.beq c (D.cellAt v)
        | _ => false) then r (k + 1) (bif Nat.blt lo (w + 1) then w + 1 else lo) else none) rets 0 (x + 1)

/-- The window checker's context of a control statement's tests after cut `i` (`Check.Cert.fxAt`'s):
the facts, the memory bounds (`C.mem`'s read once, the cut's `known` read once and `knownIf`), the
cut's `known` and `sems`. -/
noncomputable def fxAt (G : Check.Glob) (C : Check.Cert) (i : ℕ) : Check.Fx :=
  ⟨G.restrict C.callees, C.facts, 0, [], .nil, .nil, 0, 0, false, C.callees, C.post,
    C.mem.filter Check.memSmall ++ ((C.cutAt i).known.filter Check.memSmall ++ (C.cutAt i).knownIf),
    (C.cutAt i).known, (C.cutAt i).sems, none, 0, .nil⟩

/-- The bounds `(cell, n)` of `pb` (`St.pb`) after calls whose blocks' contexts hold position `q`. -/
def pbAt (pb : List (ℕ × ℕ × ℕ)) (q : ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ ↦ List (ℕ × ℕ)) []
    (fun p _ r ↦ bif Nat.blt q p.1 then p.2 :: r else r) pb

/-- The bounds the tests of the statement at position `q` know: the function's (`C.pre`) and those
after the calls before it whose blocks' contexts hold `q`. -/
def bndAt (C : Check.Cert) (st : St) (q : ℕ) : List (ℕ × ℕ) := C.pre ++ pbAt st.pb q

/-- **A callee's contract**: callee `j` (among the function's callees) at entry `e`, the call
`f args` into the frame `fp[q]` returning `nrets` words meeting it (`Check.callOk`) on the facts
`B`, `ψ` named at its anchor, pairs `ne` knows different. -/
noncomputable def calleeOk (G : Check.Glob) (C : Check.Cert) (st : St) (p : ℕ) (B : Check.Book)
    (ψ : Exec.Trie Exec.Sym) (ne : ℕ → ℕ → Bool) (sel : Option (ℕ × ℕ)) (j e : ℕ) (f : FnId) (q : ℕ)
    (args : List V) (nrets : ℕ) : Bool :=
  (G.restrict C.callees).good j && Nat.beq ((G.restrict C.callees).sig j).entry e &&
    Check.callOk (fxAt G C st.ci) B ψ (bndAt C st p) ne sel ((G.restrict C.callees).sig j) f q (args.map D.cellAt)
      nrets

/-- **A loop's tail call** to `s` at the next frame `fp·g^S`, guarded by `fp[oc]`, on the facts `B`,
`ψ` named at anchor `x` (`Check.tailOk`'s tests): the callee's index and arity, no returns, its
bounded arguments and semantic tuples (pairs `neAt oc` knows different), no bounds on memory or
after, the arguments, the self frame pointer cells and the return registers in the next frame; the
function returning nothing, not `main`. -/
noncomputable def tailOk (G : Check.Glob) (C : Check.Cert) (st : St) (p : ℕ) (B : Check.Book)
    (ψ : Exec.Trie Exec.Sym) (oc S : ℕ) (s : Check.Sig) (f : FnId) (args : List V) : Bool :=
  let X := fxAt G C st.ci
  let ca := args.map D.cellAt
  f == s.id && Nat.beq ca.length s.nargs && Nat.beq s.nret 0 && Nat.beq D.nret 0 && !D.main &&
    Check.preOk X.F ψ X.mem B (bndAt C st p) ca s.pre && s.mem.isEmpty && C.post.isEmpty &&
    Check.semOk B (Check.neAt B oc) none X.sems ca s.sem && Check.tailArgsOk B ψ S 2 ca &&
    s.env.all (fun p ↦ Exec.Sym.beq p.2 (.fpg 0) && Check.tailEnvOk B ψ S p.1) &&
    Check.nextHolds B ψ S 0 0 && Check.nextHolds B ψ S 1 1

/-- Slot `k` of the jump table holds pc `pc`. -/
def slotIs (G : Check.Glob) (k pc : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun t ↦ Nat.beq t pc) (G.jt.get k)

/-- A chained arm's exit, the `JUMP` at its last offset `w` of block `a` (its join `w`) through the
cell the next `match`'s table is read into (record `nx`: base `sBase`, selector cell `sD`, its
arms' number `sCount` bounding it), its condition and frame nodes and its facts the side list's
from `i`. -/
noncomputable def chainOk (G : Check.Glob) (C : Check.Cert) (st : St) (q nx a w jn ce i : ℕ) : Bool :=
  Nat.beq (w + 1) ce && Nat.beq jn w &&
    match D.anchorJump w a with
    | some (oc, t, of) => D.nonzeroBy (D.sideAt i) w oc && D.nodeIs (D.sideAt (i + 1)) w of 2 0 &&
        Option.rec (motive := fun _ ↦ Bool) false
          (fun Bψ ↦ Option.rec (motive := fun _ ↦ Bool) false
            (fun base ↦ Nat.beq base (sBase nx) &&
              Check.boundOk C.facts Bψ.2 (fxAt G C st.ci).mem Bψ.1 (bndAt C st q) (sD nx) (sCount nx))
            (Check.tableBase Bψ.1 t (sD nx)))
          (D.factsAt w (i + 2))
    | none => false

/-- **The arms of a `match`** at position `q` of the current block, its table at `base`, its join
`J`: from block `a`, arm `e`, position `p` and offset `o` (the first right after the anchor), each a
block of the statement's (parent, branch, context from `p`), starting at `o` where the last ended,
its table slot its start; leaving by a return, by falling through into `J`, or by a `JUMP` to `J`
at its last offset (its nodes three of the side list from `i`), its join `J`; or, its arms chained
(`J = done`), each leaving by the next `match`'s table jump (`chainOk`, record `nx`), its atoms'
deadline before it; an arm with
statements a block with statements, one without leaving from its start; one that may return only
when `last` (the `match` ending a block that may return); the last ending at `J`, or, chained,
where the next `match`'s first arm starts. -/
noncomputable def armsOk (G : Check.Glob) (C : Check.Cert) (st : St) (q base J : ℕ) (last : Bool) (nx : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List (List Stmt) → Bool
  | _, _, _, o, _, [] => bif Nat.beq J done then Nat.beq o (D.lay.blk (sArm0 nx)).cs else Nat.beq o J
  | a, e, p, o, i, arm :: rest =>
    let A := D.lay.blk a
    seqN (D.ext a) fun x ↦
    Nat.blt a D.lay.nb && Nat.beq A.par st.b && Nat.beq A.br q && Nat.beq A.sa p && Nat.beq A.se (p + sizeLR arm) &&
      Nat.beq A.cs o && slotIs G (base + e) (D.entry + o) &&
      (bif Nat.beq J done then Nat.ble (xDl x) (xXt x) && D.chainOk G C st q nx a (xXt x) (xJn x) A.ce i
       else Nat.beq (xJn x) J && (Nat.beq (xXt x) done || Nat.beq (xXt x) A.ce && Nat.beq A.ce J ||
        Nat.beq (xXt x + 1) A.ce && D.goesN (xXt x) a J (D.sideAt i) (D.sideAt (i + 1)) (D.sideAt (i + 2)))) &&
      (bif arm.isEmpty then D.exitAt (xXt x) A.cs else Nat.blt A.sa A.se) &&
      (bif Nat.beq (xMr x) 1 then last else true) &&
      armsOk G C st q base J last nx A.hi (e + 1) A.se A.ce
        (bif Nat.beq J done then i + 3 + D.sideAt (i + 2) else i + 3) rest

/-- **A dispatch's callees**: slot `base + e` of the jump table the entry of callee `fs[e]`, its
index the side list's at `i + e`, the call meeting its contract when the selector `fp[cell v]` is
`g^e` (`calleeOk`), with no bounds after. -/
noncomputable def dispatchOk (G : Check.Glob) (C : Check.Cert) (st : St) (p : ℕ) (B : Check.Book)
    (ψ : Exec.Trie Exec.Sym) (base i q : ℕ) (v : V) (args : List V) (nrets : ℕ) : ℕ → List FnId → Bool
  | _, [] => true
  | e, f :: fs =>
    seqN (D.sideAt (i + e)) fun j ↦
    Option.rec (motive := fun _ ↦ Bool) false
      (fun pc ↦ D.calleeOk G C st p B ψ (fun _ _ ↦ false) (some (D.cellAt v, e)) j pc f q args nrets &&
        ((G.restrict C.callees).sig j).post.isEmpty)
      (G.jt.get (base + e)) &&
    dispatchOk G C st p B ψ base i q v args nrets (e + 1) fs

/-- A control statement's record kind (`sKind`) is its statement's. -/
def kindOk (k : ℕ) : Stmt → Bool
  | .ite .. => Nat.beq k 1
  | .match_ .. => Nat.beq k 2 || Nat.beq k 7
  | .call .. => Nat.beq k 3
  | .dispatch .. => Nat.beq k 4
  | .callIf .. => Nat.beq k 5 || Nat.beq k 6
  | .ret _ => Nat.beq k 8
  | .atom _ => false

/-- At the last position `q` of the current block, its exit from `lo` (`exitAt`). -/
noncomputable def lastOk (st : St) (q lo : ℕ) : Bool :=
  bif Nat.beq (q + 1) st.c.e then D.exitAt (xXt (D.ext st.b)) lo else true

/-- `some r` when `p`. -/
def okThen (p : Bool) (r : ℕ) : Option ℕ := bif p then some r else none

/-- **A control statement** of record `y` at position `q` in the block `st.b`, the run going
straight from `st.lo` to its anchor, a `JUMP` on the block's path; the offset the run resumes at
(`done` after a `ret`), the block's exit checked from there when the statement is its last:
* `ite`: reads its condition's cell, jumps to the nonzero arm (`(blk arm0).hi`, after the zero
  arm, nodes `0`, `1`), the zero arm starting after it and either ending in a `ret` or exiting to
  the join (the nonzero arm's end) by the jump at its last offset `a - 1` (nodes `2` to `4`); both
  arms' joins the join, their exits these, an empty arm's exit from its start; an arm that may
  return only when the `ite` ends the block, which may then return; resumes at the join;
* `ret`: the last offset of its block, which may return, taken (node `2`), to the frame's return registers (`main`:
  to the halting pc in its frame, nodes `0`, `1`), its words in the return cells;
  its bounds after (`C.post`) on the facts the side list from `c` names;
* `call` (`callIf` to a returning call): taken (node `2`; a `callIf`: reads its condition), to the
  entry `g^b` (node `0`) of callee `d` in the frame `fp[of]`, its return registers stored
  (`frameOk`), its contract met on the facts the side list names (`calleeOk`: from `c`, after a
  `call`'s return loads), a `call`'s returned words read back after the anchor (`loadsTo`); resumes
  past them;
* `callIf` to a tail call: to the entry `g^b` (node `0`) of callee `d` in the frame `fp·g^a` (node
  `1`), the next statement a `ret []`, the next frame set up (`tailOk`, on the facts from `c`);
  resumes after the anchor (the condition zero);
* `match`: a `JUMP` through the cell its table is read into (`Check.tableBase`) by its selector,
  bounded by its arms' number (`Check.boundOk`), on the facts from `c` (nodes `2`: its condition,
  `1`: its frame), its arms `armsOk` (their exit nodes after the facts), its end `a`; resumes at
  their join `b`, or, its arms chained (`b = done`), the next statement the chained `match` (kind
  `7`) they jump into, whose own record gives the position it chains from, its table, selector and
  arms' number;
* `dispatch`: as a call, into the callee of the slot its selector picks (`dispatchOk`: the
  callees' indices after the return loads, then the facts), its return pc stored from a cell
  (`dispFrameOk`, record `b`). -/
noncomputable def ctlOk (G : Check.Glob) (C : Check.Cert) (st : St) (q y : ℕ) : Stmt → Option ℕ
  | .ite c z n =>
    seqN (sAnchor y) fun x ↦ seqN (sArm0 y) fun bz ↦
    let Z := D.lay.blk bz
    seqN Z.hi fun bn ↦
    let N := D.lay.blk bn
    seqN (D.ext bz) fun ez ↦ seqN (D.ext bn) fun en ↦
    okThen (D.straight st.lo x &&
      Nat.blt bz D.lay.nb && Nat.blt bn D.lay.nb && Nat.beq Z.par st.b && Nat.beq N.par st.b && Nat.beq Z.br q && Nat.beq N.br q &&
      Nat.beq Z.sa (q + 1) && Nat.beq N.sa Z.se && Nat.beq Z.cs (x + 1) && Nat.beq N.cs Z.ce &&
      -- the join on the block's path, or the arms ending the block with the `ite` its last statement
      (Nat.blt N.ce st.ce && Nat.beq (laneBid (D.lane N.ce)) st.b || Nat.beq N.ce st.ce && Nat.beq N.se st.c.e) &&
      (match D.anchorJump x st.b with
        | some (oc, od, of) => Nat.beq oc (D.cellAt c) && D.nodeIs (sNode y 0) x od 1 (D.entry + N.cs) &&
            D.nodeIs (sNode y 1) x of 2 0
        | none => false) &&
      (bif Nat.beq (sA y) 0 then endsRet z && Nat.beq N.ce st.ce && Nat.beq N.se st.c.e && Nat.beq (xXt ez) done
       else Nat.beq (sA y) Z.ce && Nat.beq (xXt ez) (sA y - 1) && D.goesTo y (sA y - 1) bz N.ce 2) &&
      (Nat.beq (xXt en) N.ce || Nat.beq (xXt en) done) && Nat.beq (xJn ez) N.ce && Nat.beq (xJn en) N.ce &&
      -- an arm without statements: its context's end, its exit from its start; one with
      -- statements: its context not empty, so the block the walk enters at its start is it (`ctxOk`)
      (bif z.isEmpty then Nat.beq Z.se Z.sa && D.exitAt (xXt ez) Z.cs else Nat.blt Z.sa Z.se) &&
      (bif n.isEmpty then Nat.beq N.se N.sa && D.exitAt (xXt en) N.cs else Nat.blt N.sa N.se) &&
      (bif Nat.beq N.se st.c.e then D.exitAt (xXt (D.ext st.b)) N.ce else true) &&
      -- an arm that may return: the block may, the `ite` its last statement, the arms ending it
      (bif Nat.beq (xMr ez) 1 || Nat.beq (xMr en) 1 then
        Nat.beq (xMr (D.ext st.b)) 1 && Nat.beq N.ce st.ce && Nat.beq N.se st.c.e else true)) N.ce
  | .ret vs =>
    seqN (sAnchor y) fun x ↦
    okThen (D.straight st.lo x && Nat.beq (x + 1) st.ce && Nat.beq (xMr (D.ext st.b)) 1 && Nat.beq vs.length D.nret &&
      D.runFrom vs (2 + D.nargs) &&
      (match D.anchorJump x st.b with
        | some (oc, od, of) => D.nonzeroBy (sNode y 2) x oc &&
            bif D.main then D.nodeIs (sNode y 0) x od 1 (2 ^ 19 - 1) && D.nodeIs (sNode y 1) x of 2 0
            else Nat.beq od 0 && Nat.beq of 1
        | none => false) &&
      -- its bounds after (`C.post`), on the facts the side list from `c` names
      (bif C.post.isEmpty then true else
        Option.rec (motive := fun _ ↦ Bool) false
          (fun Bψ ↦ C.post.all fun p ↦
            Check.boundOk C.facts Bψ.2 (fxAt G C st.ci).mem Bψ.1 (bndAt C st q) p.1 p.2)
          (D.factsAt x (sC y)))) done
  | .call f args rets =>
    seqN (sAnchor y) fun x ↦
    match D.anchorJump x st.b with
    | some (oc, od, of) =>
      bindO (D.loadsTo (sC y) of args.length x rets) fun lo ↦
      bindO (D.factsAt x (sC y + rets.length)) fun Bψ ↦
      okThen (D.straight st.lo x && D.straight (x + 1) lo && D.lastOk st q lo && D.nonzeroBy (sNode y 2) x oc &&
        D.nodeIs (sNode y 0) x od 1 (sB y) && D.frameOk y x of &&
        D.calleeOk G C st q Bψ.1 Bψ.2 (fun _ _ ↦ false) none (sD y) (sB y) f of args rets.length) lo
    | none => none
  | .callIf c f args =>
    seqN (sAnchor y) fun x ↦
    match D.anchorJump x st.b with
    | some (oc, od, of) =>
      bindO (D.factsAt x (sC y)) fun Bψ ↦
      okThen (D.straight st.lo x && Nat.beq oc (D.cellAt c) && D.nodeIs (sNode y 0) x od 1 (sB y) &&
        bif Nat.beq (sKind y) 6 then
          -- a tail call: the next statement, the block's last, `ret []` (`step`), the block's atoms before `x + 1`
          D.nodeIs (sNode y 1) x of 2 (sA y) && Nat.ble (D.lim st) (x + 1) && Nat.beq (q + 2) st.c.e &&
            Nat.beq (xMr (D.ext st.b)) 1 &&
            -- no cut at the `ret []` (the next cut is the head of `cr`)
            List.rec (motive := fun _ ↦ Bool) true (fun r _ _ ↦ !Nat.beq r.1 (q + 1)) st.cr &&
            (G.restrict C.callees).good (sD y) && Nat.beq ((G.restrict C.callees).sig (sD y)).entry (sB y) &&
            D.tailOk G C st q Bψ.1 Bψ.2 oc (sA y) ((G.restrict C.callees).sig (sD y)) f args
        else D.lastOk st q (x + 1) && D.frameOk y x of &&
          D.calleeOk G C st q Bψ.1 Bψ.2 (Check.neAt Bψ.1 oc) none (sD y) (sB y) f of args 0 &&
          ((G.restrict C.callees).sig (sD y)).post.isEmpty) (x + 1)
    | none => none
  | .match_ v arms =>
    seqN (sB y) fun J ↦ seqN (q + 1 + sizeAR arms) fun qe ↦
    -- arms chained (`J = done`): the block's next statement the chained `match` they jump into
    seqN (bif Nat.beq J done then D.recAtP qe else 0) fun nx ↦
    bif Nat.beq J done && !(Nat.blt qe st.c.e && Nat.beq (rCtl nx) 1 && Nat.beq (sKind nx) 7 &&
      Nat.beq (sPrev nx) q && Nat.beq (sBlk nx) st.b) then none else
    let last := Nat.beq (xMr (D.ext st.b)) 1 && Nat.beq J st.ce && Nat.beq qe st.c.e
    -- the join on the block's path, or the arms ending the block with the `match` its last statement
    let joinOk := Nat.beq J done || (Nat.blt J st.ce && Nat.beq (laneBid (D.lane J)) st.b || Nat.beq J st.ce && Nat.beq qe st.c.e) &&
      (bif Nat.beq qe st.c.e then D.exitAt (xXt (D.ext st.b)) J else true)
    bif Nat.beq (sKind y) 7 then
      -- chained: entered by the previous `match`'s arms' table jumps (`chainOk`), which set `tl`, the
      -- run at none of its offsets (`done`)
      okThen (Nat.beq st.tl q && Nat.beq st.lo done && Nat.beq (sA y) qe && Nat.beq (sD y) (D.cellAt v) && Nat.beq (sCount y) arms.length &&
        joinOk &&
        D.armsOk G C st q (sBase y) J last nx (sArm0 y) 0 (q + 1) (D.lay.blk (sArm0 y)).cs (sC y) arms &&
        -- the block starts before its first arm
        Nat.blt st.cs (D.lay.blk (sArm0 y)).cs) J
    else
    seqN (sAnchor y) fun x ↦
    match D.anchorJump x st.b with
    | some (oc, t, of) =>
      bindO (D.factsAt x (sC y)) fun Bψ ↦
      bindO (Check.tableBase Bψ.1 t (D.cellAt v)) fun base ↦
      okThen (D.straight st.lo x && Nat.beq (sA y) qe && D.nonzeroBy (sNode y 2) x oc && D.nodeIs (sNode y 1) x of 2 0 &&
        Check.boundOk C.facts Bψ.2 (fxAt G C st.ci).mem Bψ.1 (bndAt C st q) (D.cellAt v) arms.length && joinOk &&
        D.armsOk G C st q base J last nx (sArm0 y) 0 (q + 1) (x + 1) (sC y + 1 + D.sideAt (sC y)) arms) J
    | none => none
  | .dispatch v fs args rets =>
    seqN (sAnchor y) fun x ↦
    match D.anchorJump x st.b with
    | some (oc, t, of) =>
      bindO (D.loadsTo (sC y) of args.length x rets) fun lo ↦
      bindO (D.factsAt x (sC y + rets.length + fs.length)) fun Bψ ↦
      bindO (Check.tableBase Bψ.1 t (D.cellAt v)) fun base ↦
      okThen (D.straight st.lo x && D.straight (x + 1) lo && D.lastOk st q lo && D.nonzeroBy (sNode y 2) x oc &&
        D.dispFrameOk y x of &&
        Check.boundOk C.facts Bψ.2 (fxAt G C st.ci).mem Bψ.1 (bndAt C st q) (D.cellAt v) fs.length &&
        D.dispatchOk G C st q Bψ.1 Bψ.2 base (sC y + rets.length) of v args rets.length 0 fs) lo
    | none => none
  | .atom _ => none

/-- A statement `ret []`. -/
def retNil : Stmt → Bool
  | .ret [] => true
  | _ => false

/-- The bounds after a call of record `y` in the current block, its callee's (`Check.postBnd`) on its
arguments' and returned words' cells, tagged with its block's context end, before `st.pb`. -/
noncomputable def pbAfter (G : Check.Glob) (C : Check.Cert) (st : St) (y : ℕ) : Stmt → List (ℕ × ℕ × ℕ)
  | .call _ args rets =>
    (Check.postBnd ((args ++ rets).map D.cellAt) ((G.restrict C.callees).sig (sD y)).post).map
      (fun p ↦ (st.c.e, p)) ++ st.pb
  | _ => st.pb

/-- The position the next statement must be at after a statement of record `y` at `q`: a tail
call's `ret []`, a chained `match`'s next (`0`: none). -/
noncomputable def tlAfter (y q : ℕ) : Stmt → ℕ
  | .callIf .. => bif Nat.beq (sKind y) 6 then q + 1 else 0
  | .match_ _ arms => bif Nat.beq (sB y) done then q + 1 + sizeAR arms else 0
  | _ => 0

/-- An atom of record `y` at position `q`: its block entered, a cut at `q` crossed, `ok` and the block's exit
checked (`stepA`'s case as its proofs read it, `atomStep_eq`). -/
noncomputable def atomSlow (ok : ℕ → St → Atom → Bool) (st : St) (q y : ℕ) (a : Atom) (c : Ctx) : Option St :=
  bindO (D.enter st (AtomRec.ofNat y).blk c y q) fun st ↦ bindO (D.cross st q) fun st ↦
    bif ok y st a && D.lastOk st q st.lo then some st else none

/-- `atomSlow` as the kernel runs it: where the record's block and context are the state's, the run is at its
`rFr`, no cut is at `q` and `q` is not the block's last, entering, crossing and the exit leave the state as it is,
and only `ok` runs, on the state taken apart once. -/
noncomputable def atomStep (ok : ℕ → St → Atom → Bool) (st : St) (q y : ℕ) (a : Atom) (c : Ctx) : Option St :=
  St.rec (motive := fun _ ↦ Option St) (fun b _ _ c0 _ lo _ cr _ _ _ _ _ ↦
    Ctx.rec (motive := fun _ ↦ Option St) (fun e0 t0 a0 ↦
      Ctx.rec (motive := fun _ ↦ Option St) (fun e t a' ↦
        Bool.rec (D.atomSlow ok st q y a c) (Bool.rec none (some st) (ok y st a))
          (Nat.beq e0 e && Nat.beq t0 t && Nat.beq a0 a' && Nat.beq b (fld y 104 16) && Nat.beq (rFr y) lo &&
            !Nat.beq (Nat.succ q) e && List.rec (motive := fun _ ↦ Bool) true (fun r _ _ ↦ !Nat.beq r.1 q) cr)) c) c0) st

theorem atomStep_eq (ok : ℕ → St → Atom → Bool) (st : St) (q y : ℕ) (a : Atom) (c : Ctx) :
    D.atomStep ok st q y a c = D.atomSlow ok st q y a c := by
  obtain ⟨b, cs, ce, ⟨e0, t0, a0⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := st
  obtain ⟨e, t, a'⟩ := c
  unfold atomStep
  cases hk : (Nat.beq e0 e && Nat.beq t0 t && Nat.beq a0 a' && Nat.beq b (fld y 104 16) && Nat.beq (rFr y) lo &&
      !Nat.beq (Nat.succ q) e && List.rec (motive := fun _ ↦ Bool) true (fun r _ _ ↦ !Nat.beq r.1 q) cr)
  · exact congrArg (Bool.rec (motive := fun _ ↦ Option St) _ _) hk
  · refine (congrArg (Bool.rec (motive := fun _ ↦ Option St) _ _) hk).trans ?_
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hk
    obtain ⟨⟨⟨⟨⟨⟨he, ht⟩, ha⟩, hb⟩, hlo⟩, hq⟩, hcr⟩ := hk
    subst he ht ha hb
    have hen : D.enter ⟨fld y 104 16, cs, ce, ⟨e0, t0, a0⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ (AtomRec.ofNat y).blk
        ⟨e0, t0, a0⟩ y q = some ⟨fld y 104 16, cs, ce, ⟨e0, t0, a0⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := by
      show (bif Nat.beq e0 e0 && Nat.beq t0 t0 && Nat.beq a0 a0 && Nat.beq (fld y 104 16) (fld y 104 16) then
        bif Nat.beq (rFr y) lo then some _ else none else _) = _
      simp only [Nat.beq_refl, Bool.and_self, Bool.cond_true, hlo]
    have hcx : D.cross ⟨fld y 104 16, cs, ce, ⟨e0, t0, a0⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ q =
        some ⟨fld y 104 16, cs, ce, ⟨e0, t0, a0⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ := by
      cases cr with
      | nil => rfl
      | cons r rs =>
        replace hcr : Nat.beq r.1 q = false := by simpa using hcr
        show (bif Nat.beq r.1 q then _ else _) = _
        rw [hcr]; rfl
    have hl : D.lastOk ⟨fld y 104 16, cs, ce, ⟨e0, t0, a0⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ q lo = true := by
      show (bif Nat.beq (q + 1) e0 then _ else true) = true
      rw [show Nat.beq (q + 1) e0 = false from hq]; rfl
    unfold atomSlow
    rw [hen, bindO_some, hcx, bindO_some]
    cases ok y ⟨fld y 104 16, cs, ce, ⟨e0, t0, a0⟩, dl, lo, ci, cr, pb, tl, ax, ak, ar⟩ a <;> simp [hl]

/-- The walk's step at position `q`, an atom accepted by `ok` (its record, the state it is checked in,
the atom): the statement's record popped, its block entered, a cut at `q` passed, the statement checked
against it; the block's exit checked after its last atom; after a tail call only its `ret []`,
after a chained `match` (past its arms' statements) only the one it chains into. -/
noncomputable def stepA (ok : ℕ → St → Atom → Bool) (G : Check.Glob) (C : Check.Cert) (st : St) (q : ℕ)
    (s : Stmt) (c : Ctx) : Option St :=
  bindO (pop st) fun (y, st) ↦
  bif !(Nat.beq st.tl 0 || Nat.blt q st.tl || Nat.beq st.tl q && (retNil s || Nat.beq (rCtl y) 1 && Nat.beq (sKind y) 7))
  then none else
  match s with
  | .atom a => bif Nat.beq (rCtl y) 0 then D.atomStep ok st q y a c else none
  | s => bif Nat.beq (rCtl y) 1 && kindOk (sKind y) s then
      bindO (D.enter st (sBlk y) c y q) fun st ↦ bindO (D.cross st q) fun st ↦
      bindO (D.ctlOk G C st q y s) fun lo ↦
        some (st.set lo (D.pbAfter G C st y s) (tlAfter y q s))
    else none

/-- An atom of record `y` holds on its witnesses, before the block's limit (`lim`), imply it (`atomOk`). -/
noncomputable def atomAt (C : Check.Cert) (y : ℕ) (st : St) (a : Atom) : Bool :=
  D.atomOk C.facts (AtomRec.ofNat y) st.cs (D.lim st) a

/-- **The walk's step**, an atom checked against its witnesses (`atomAt`). -/
noncomputable def step (G : Check.Glob) (C : Check.Cert) : St → ℕ → Stmt → Ctx → Option St := D.stepA (D.atomAt C) G C

/-- **The local check of a function's body.** -/
noncomputable def bodyOk (G : Check.Glob) (C : Check.Cert) (cf : Fn) : Bool :=
  let B := D.lay.blk 0
  seqN (sizeLR cf.body) fun n ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦
  let c : Ctx := ⟨n, 0, 0⟩
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Nat.beq r.1 n && r.2.2.isEmpty && r.2.1.cr.isEmpty)
    (foldL (D.step G C) cf.body c 0 ⟨0, cs, ce, c, xDl (D.ext 0), 0, 0, D.cuts, [], 0, 0, 0, D.stmtS⟩ D.ends)

/-! ## Ranges

A large function is checked in ranges, each its own declaration: the code from offset `a` (a leaf
boundary) on, and the body from a top-level position `p` on. A range starts from a state read off
the certificate: for the code, the run holding `a`; for the body, block `0` and the records and arm
ends from `p` (`stAt`). -/

/-- A list's length, by its recursor. -/
def lenK {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ ↦ ℕ) 0 (fun _ _ r ↦ Nat.succ r) l

/-- The code's length, chunk by chunk (`chunksLen_eq`): the kernel never builds the code's list. -/
def chunksLen (cs : List (List OffsetInstruction)) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun c _ r ↦ Nat.add (lenK c) r) cs

/-- Every chunk but the last holds `chunkSize` instructions, so that the code from a multiple of
`chunkSize` is the chunks from there (`drop_chunks`). -/
def chunksFull (cs : List (List OffsetInstruction)) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true
    (fun c rest r ↦ (List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) rest || Nat.beq (lenK c) chunkSize) && r) cs

/-- The code's lanes at the `k` offsets from `a` (a multiple of `codeC` and of `chunkSize`), from
run `r`, which holds `a`: the code from `a` read from its chunks, never walking those before, by the recursors. -/
noncomputable def codeRange (f : CompiledFunction) (a k r : ℕ) : Bool :=
  let R := D.lay.run r
  let B := D.lay.blk R.b
  Nat.ble R.x a && Nat.blt a (D.lay.rEnd r) && Nat.beq (Nat.mod a codeC) 0 && Nat.beq (Nat.mod a chunkSize) 0 &&
    Nat.blt (Nat.div a chunkSize) (lenK f.chunks) &&
    List.rec (motive := fun _ ↦ Bool) false
      (fun x ls _ ↦ seqN R.b fun b ↦ seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ seqN (D.lay.rEnd r) fun e ↦
        D.codeFrom (Core.takeR (Core.flatR (Core.dropR f.chunks (Nat.div a chunkSize))) k) a x codeC ls b cs ce e r)
      (Core.dropR D.code.leaves (Nat.div a codeC))

/-- The position a part's walk at top-level position `p` must be at next (`St.tl`): `p` at a chained
`match` (kind `7`), which the part before ends at with the same, else none. -/
noncomputable def tlAt (p : ℕ) : ℕ :=
  seqN (D.recAtP p) fun y ↦ bif Nat.beq (rCtl y) 1 && Nat.beq (sKind y) 7 then p else 0

/-- The walk's state at top-level position `p` of a body of context `c`: block `0`, the run at the
offset `p`'s record gives (the body's start at `p = 0`), its `tl` (`tlAt`), the cuts from `p`, the
records from `p`. -/
noncomputable def stAt (c : Ctx) (p : ℕ) : St :=
  let B := D.lay.blk 0
  seqN B.cs fun cs ↦ seqN B.ce fun ce ↦ seqN (xDl (D.ext 0)) fun dl ↦
  seqN (bif Nat.beq p 0 then cs else rFr (D.recAtP p)) fun lo ↦ seqN (D.tlAt p) fun tl ↦
  seqN (D.cuts.countP (fun r ↦ Nat.blt r.1 p)) fun ci ↦ seqN (Nat.mod p stmtC) fun j ↦
    let cr := D.cuts.dropWhile (fun r ↦ Nat.blt r.1 p)
    List.rec (motive := fun _ ↦ St) ⟨0, cs, ce, c, dl, lo, ci, cr, [], tl, 0, 0, []⟩
      (fun x xs _ ↦ Bool.rec (seqN (Nat.shiftRight x (stmtW * j)) fun ax ↦ ⟨0, cs, ce, c, dl, lo, ci, cr, [], tl, ax, stmtC - j, xs⟩)
        ⟨0, cs, ce, c, dl, lo, ci, cr, [], tl, 0, 0, x :: xs⟩ (Nat.beq j 0))
      (Core.dropR D.stmtS (Nat.div p stmtC))

/-- The body's top-level statements `ss`, from position `p` (`nb` arms before it) to `pN`, in a body
of `n` positions (block `0`'s end, `rootOk`): the walk ends at `pN` where the next part starts (the
state there `stAt`'s, as `enter` at `pN` checks), or at the body's end with every cut passed. -/
noncomputable def partOkA (ok : ℕ → St → Atom → Bool) (G : Check.Glob) (C : Check.Cert) (ss : List Stmt)
    (p pN nb : ℕ) : Bool :=
  seqN (D.lay.blk 0).se fun n ↦
  let c : Ctx := ⟨n, 0, 0⟩
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Nat.beq r.1 pN && Nat.beq r.2.1.tl (D.tlAt pN) &&
      bif Nat.beq pN n then r.2.1.cr.isEmpty else (D.enter r.2.1 0 c (D.recAtP pN) pN).isSome)
    (foldL (D.stepA ok G C) ss c p (D.stAt c p) (Core.dropR D.ends nb))

/-- `partOkA` with each atom checked against its witnesses. -/
noncomputable def partOk (G : Check.Glob) (C : Check.Cert) : List Stmt → ℕ → ℕ → ℕ → Bool := D.partOkA (D.atomAt C) G C

/-- **The whole-vector checks**: the trees' shapes, the root block, the blocks' contexts and
deadlines, the cuts, the header, the cells, the nodes, the code's length and its full chunks. -/
noncomputable def wholeOk (f : CompiledFunction) (cf : Fn) (C : Check.Cert) : Bool :=
  D.shapeOk && D.rootOk (sizeLR cf.body) && D.ctxOk && D.extOk && D.cutsOk C cf && D.headerOk f cf C &&
    D.cellsOk C && D.nodesOk C.facts && Nat.beq (chunksLen f.chunks) D.lay.n && chunksFull f.chunks

/-- `wholeOk` but the root block's and the cuts' checks, which walk the whole body: a large
function's three are separate declarations (`wholeOk_of`). -/
noncomputable def wholeR (f : CompiledFunction) (cf : Fn) (C : Check.Cert) : Bool :=
  D.shapeOk && D.ctxOk && D.extOk && D.headerOk f cf C && D.cellsOk C && D.nodesOk C.facts &&
    Nat.beq (chunksLen f.chunks) D.lay.n && chunksFull f.chunks

theorem wholeOk_of {f : CompiledFunction} {cf : Fn} {C : Check.Cert} (hr : D.rootOk (sizeLR cf.body) = true)
    (hc : D.cutsOk C cf = true) (h : D.wholeR f cf C = true) : D.wholeOk f cf C = true := by
  simp only [wholeR, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  simp only [wholeOk, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, hr⟩, h2⟩, h3⟩, hc⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

end LCert

/-- Ranges `(a, k, r)` covering the offsets from `a` to `n`, each starting where the last ended. -/
def rangesCover : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | a, [], n => Nat.beq a n
  | a, t :: ts, n => Nat.beq t.1 a && rangesCover (a + t.2.1) ts n

/-- Parts `(i, j, p, pN, nb)` of a body: the top-level statements `[i, j)`, from position `p` to `pN`,
each starting where the last ended, from statement `i` and position `p` to statement `len`. -/
def partsCover : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → Bool
  | i, _, [], len => Nat.beq i len
  | i, p, t :: ts, len => Nat.beq t.1 i && Nat.ble i t.2.1 && Nat.beq t.2.2.1 p && partsCover t.2.1 t.2.2.2.1 ts len

/-- **The local soundness check**: the whole-vector checks, the code's lanes, the paths'
straightness, the body. A large function's is checked by ranges instead: `wholeOk`, the ranges
covering the code and the body (`rangesCover`, `partsCover`), each code range (`codeRange`,
`spineRange`) and each part (`partOk`). -/
noncomputable def LocalOk (D : LCert) (G : Check.Glob) (f : CompiledFunction) (cf : Fn) (C : Check.Cert) : Bool :=
  D.wholeOk f cf C && D.codeOk f && D.spineOk && D.bodyOk G C cf

end

end LeanVM.Guest.Local
