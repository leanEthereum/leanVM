/-
  LeanVM.Guest.B2C.Cplc.Skel

  The skeleton of the local completeness check: the core body's control statements walked over
  the function's segments, with the counts of the instructions a path runs.
-/

module

public import LeanVM.Guest.B2C.Cplc.Check
public import LeanVM.Guest.Local.Fold
public import LeanVM.Guest.CoreLemmas
public import LeanVM.Guest.B2C.Tail
public import LeanVM.Guest.CheckView
public import LeanVM.Guest.B2C.Types
public import LeanVM.Guest.Renumber

/-!
# The skeleton

`pcOk` justifies each instruction from the facts in scope; `skelOk` follows the paths. It walks
the body's positions in pre-order (`Local.foldL`) with the segments (`Local.SegRec`) streamed in
code order, which is the walk's: a block's code range holds its arms' in order (`Local.Layout`).
Its state is the current segment `si`, the counts `c` of the instructions run so far (six fields
of `24` bits, in `Opcode` order), the control statements' cursor `ci`, and a stack of the
branches whose arms are open (`Pend`):

* a control statement's code ends its current segment: the segment's exit is the statement's
  (a branch for an `ite` or a `callIf`, a table jump for a `match`, a call, a return) at the
  statement's anchor (`Local.CtlRec`), and its counts are added;
* an `ite` or a `match` opens its arms, each from the counts at its jump (from zero for a `match`
  whose arms are counted apart, `Data.cplArms`, each within its caps). An arm ends at its end
  position: the first position the walk reaches past it, or the end of the body. Its current
  segment then leaves to the join (a jump or a fall), the same for every arm, or every arm into
  the next `match`'s table (a chained `match`, which then starts at the next segment). The counts
  after the arms are their most, or those at the jump if counted apart;
* the `ite`'s nonzero arm starts at its branch's target; the join's segment is the next;
* the return's counts are within `Plumb.pmax`.

A call's callee frame pointer cell (and a dispatch's target cell) is one no call on the path set up
before (`uq`, joined at joins), so the frames in flight are apart (`SitesApart`); `lastOkS` is
`lastOkC`.

The control statements are checked as the old walk (`B2C.cw`) checks them: a call's callee by
its entry, its arity and returns, its site (`siteOf`) and its frame row; a `dispatch`'s jump
table slots (`tcOk`); a `match`'s table read against `Plumb.arms` and each arm's slot as it opens
(`armsOk`), a chained one's targets and next selector against `Plumb.chains` and each arm's chained
table read (its `chain` row); a selector named on the path (`selOk`, by the selectors named in
scope, `nm`); a return's cells after the arguments (`runCells`); each atom row's block, a control
statement's position without one.

The atom rows (`AtomRec`) are checked against the IR apart (`rowsOk`), a large body's by runs of
its top-level statements, each statement walked once (`rowsTo`), on the value table's cells
(`vlane`, checked against `Cert.locs` by `vcOk`). A row's selector hint says which atoms the
skeleton names selectors for.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Packed LeanVM.Guest.Memory

@[expose] public section

/-! ## Counts, six fields of `24` bits -/

/-- Field `k` of counts `c`. -/
def cF (c k : ℕ) : ℕ := bits c (Nat.mul 24 k) 24

/-- Counts from six numbers. -/
def cOf (a b c d e f : ℕ) : ℕ :=
  Nat.lor a (Nat.lor (Nat.shiftLeft b 24) (Nat.lor (Nat.shiftLeft c 48) (Nat.lor (Nat.shiftLeft d 72)
    (Nat.lor (Nat.shiftLeft e 96) (Nat.shiftLeft f 120)))))

/-- Every field of `a` within `b`'s. -/
def cLe (a b : ℕ) : Bool :=
  Nat.ble (cF a 0) (cF b 0) && Nat.ble (cF a 1) (cF b 1) && Nat.ble (cF a 2) (cF b 2) &&
    Nat.ble (cF a 3) (cF b 3) && Nat.ble (cF a 4) (cF b 4) && Nat.ble (cF a 5) (cF b 5)

/-- The most of `a` and `b`, field by field. -/
def cMax (a b : ℕ) : ℕ :=
  cOf (Nat.max (cF a 0) (cF b 0)) (Nat.max (cF a 1) (cF b 1)) (Nat.max (cF a 2) (cF b 2))
    (Nat.max (cF a 3) (cF b 3)) (Nat.max (cF a 4) (cF b 4)) (Nat.max (cF a 5) (cF b 5))

/-- `a + b` field by field, each field below `2^23` (no carry). -/
def cAdd (a b : ℕ) : Option ℕ :=
  natSeq (Nat.add a b) fun s ↦
  bif Nat.blt (cF a 0) 8388608 && Nat.blt (cF a 1) 8388608 && Nat.blt (cF a 2) 8388608 &&
      Nat.blt (cF a 3) 8388608 && Nat.blt (cF a 4) 8388608 && Nat.blt (cF a 5) 8388608 &&
      Nat.blt (cF b 0) 8388608 && Nat.blt (cF b 1) 8388608 && Nat.blt (cF b 2) 8388608 &&
      Nat.blt (cF b 3) 8388608 && Nat.blt (cF b 4) 8388608 && Nat.blt (cF b 5) 8388608 &&
      Nat.blt (Nat.shiftRight a 144) 1 && Nat.blt (Nat.shiftRight b 144) 1 then some s else none

/-- Counts from a list of six (`Plumb.pmax`, a counted arm's caps). -/
def cOfL (l : List ℕ) : ℕ := cOf (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0) (l.getD 5 0)

/-! ## Segments -/

/-- Segment `i`'s record. -/
noncomputable def segR (D : CD) (i : ℕ) : ℕ := gv Local.segW D.T.segs i

def sStart (x : ℕ) : ℕ := bits x 0 20
def sStop (x : ℕ) : ℕ := bits x 20 20
def sExit (x : ℕ) : ℕ := bits x 40 4
def sTgt (x : ℕ) : ℕ := bits x 44 20
def sBlk (x : ℕ) : ℕ := bits x 64 16

/-- A table jump's segment: `1` if the jump is its control statement's `match` (`exitOk` moves the
control statement cursor on), `0` if it is its block's chained read. -/
def sUsed (x : ℕ) : ℕ := bits x 200 1

/-- A segment's counts. -/
def sCnt (x : ℕ) : ℕ :=
  cOf (bits x 80 20) (bits x 100 20) (bits x 120 20) (bits x 140 20) (bits x 160 20) (bits x 180 20)

/-- Where a segment leaving to a join goes: `t + 1` for a jump to `t` or a fall into `t`, `0` else. -/
def sJoin (x : ℕ) : ℕ :=
  natSeq (sExit x) fun k ↦
  bif Nat.beq k Local.exGoto then Nat.add (sTgt x) 1 else bif Nat.beq k Local.exFall then Nat.add (sStop x) 1 else 0

/-! ## The value table

Value `u`'s lane: its cell (bits `0` to `16`) and its selector index plus one (`16` to `32`, `0`
for a value no `match` or `dispatch` selects on); lanes of `32` bits in blocks of `128`, blocks in
groups of `32`. `vcOk` streams it against the certificate's cells (`Cert.locs`, so a lane's cell
is `cellJ`'s), and the selector indices number some values `1, 2, …` in order, so no two values
share one. -/

/-- Block `i` of a list of blocks (`0` past its end). -/
noncomputable def nthR (bs : List ℕ) (i : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0) (fun b _ r i ↦ bif Nat.beq i 0 then b else r (Nat.sub i 1)) bs i

/-- Group `i` of a list of groups (`[]` past its end). -/
noncomputable def nthG (gs : List (List ℕ)) (i : ℕ) : List ℕ :=
  List.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ []) (fun g _ r i ↦ bif Nat.beq i 0 then g else r (Nat.sub i 1)) gs i

/-- Value `u`'s lane. -/
noncomputable def vlane (vc : List (List ℕ)) (u : ℕ) : ℕ :=
  natSeq u fun u ↦ natSeq (Nat.shiftRight u 7) fun i ↦
  bits (nthR (nthG vc (Nat.shiftRight i 5)) (Nat.land i 31)) (Nat.mul 32 (Nat.land u 127)) 32

/-- The `k` lanes left of a block, from `cur`, against the cells `ls`, `s` selectors numbered: the
cells left and the selectors numbered. -/
noncomputable def vcBlk (k : ℕ) : ℕ → List ℕ → ℕ → Option (List ℕ × ℕ) :=
  Nat.rec (motive := fun _ ↦ ℕ → List ℕ → ℕ → Option (List ℕ × ℕ))
    (fun cur ls s ↦ bif Nat.beq cur 0 then some (ls, s) else none)
    (fun _ r cur ls s ↦
      natSeq (Nat.land cur 4294967295) fun l ↦
      natSeq (bits l 16 16) fun sd ↦
      List.rec (motive := fun _ ↦ Option (List ℕ × ℕ)) (bif Nat.beq l 0 then r (Nat.shiftRight cur 32) [] s else none)
        (fun c ls' _ ↦ bif Nat.beq (bits l 0 16) c && (Nat.beq sd 0 || Nat.beq sd (Nat.add s 1)) then
          r (Nat.shiftRight cur 32) ls' (bif Nat.beq sd 0 then s else Nat.add s 1) else none) ls) k

/-- The blocks of a group against the cells `ls`. -/
noncomputable def vcGrp (bs : List ℕ) : List ℕ → ℕ → Option (List ℕ × ℕ) :=
  List.rec (motive := fun _ ↦ List ℕ → ℕ → Option (List ℕ × ℕ)) (fun ls s ↦ some (ls, s))
    (fun b _ r ls s ↦ Local.bindO (vcBlk 128 b ls s) fun x ↦ r x.1 x.2) bs

/-- **The value table holds the cells `locs`**, value by value, then none; each group has `32`
blocks, the last at most; the selector indices count up from `1`. -/
noncomputable def vcOk (vc : List (List ℕ)) (locs : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ List ℕ → ℕ → Bool) (fun ls _ ↦ ls.isEmpty)
    (fun g gs r ls s ↦ (gs.isEmpty || Nat.beq g.length 32) && Nat.ble g.length 32 &&
      Option.rec (motive := fun _ ↦ Bool) false (fun x ↦ r x.1 x.2) (vcGrp g ls s)) vc locs 0

/-! ## The walk -/

/-- A branch whose arms are open. -/
structure Pend where
  /-- The current arm's end position, and the number of arms after it. -/
  e : ℕ
  left : ℕ
  /-- The counts each arm starts from, and those after the arms if they are counted apart. -/
  c0 : ℕ
  cj : ℕ
  /-- The most counts of the arms closed. -/
  cm : ℕ
  /-- The join, `J + 1` (`0`: none yet). -/
  J : ℕ
  /-- An `ite`'s nonzero arm's start `t + 1` (`0` for a `match`). -/
  t : ℕ
  /-- The arms' caps, if counted apart. -/
  caps : List (List ℕ)
  cnt : Bool
  /-- The arms end in a chained table jump. -/
  ch : Bool
  /-- The arms closed. -/
  k : ℕ
  /-- The branch's block. -/
  par : ℕ
  /-- The set-up site cells at the branch, and the union of the closed arms'. -/
  u0 : ℕ
  um : ℕ
  /-- The selectors named at the branch. -/
  nm0 : ℕ
  /-- A `match`'s jump table base `+ 1` (`0` for an `ite`): arm `k` starts at slot `base + k`. -/
  base : ℕ
  /-- A chained `match`'s targets of the arms not yet entered, and its next selector's cell and
  table base `c + 2^16 b` (`0`: not chained). -/
  ct : List ℕ
  chn : ℕ
  /-- The branch's position. -/
  q : ℕ

/-- The walk's state. -/
structure SkSt where
  si : ℕ
  c : ℕ
  ci : ℕ
  /-- A chained `match` comes next, its first arm at segment `si`. -/
  ch : Bool
  /-- After the return. -/
  dead : Bool
  stk : List Pend
  /-- The current block, and the next block's number (pre-order, as the arms open). -/
  B : ℕ
  nb : ℕ
  /-- The arms' ends not yet entered, in the order `Local.foldL` enters the arms. -/
  es : List ℕ
  /-- The cells of the callee frame pointers and dispatch targets set up on the path, a bit set. -/
  uq : ℕ
  /-- The selectors the path names in the current block and its ancestors, by selector index (a
  bit set). -/
  nm : ℕ
  /-- The chained `match` coming next: its selector's cell and table base `c + 2^16 b`. -/
  cn : ℕ

/-- What the walk reads beside the certificate: `Plumb.pmax`, the arms counted apart
(`Data.cplArms`: selector value, each arm's caps), whether the function is `main`, its view of
its callees (`G`, `Glob.restrict` to them, `cs`), its name, arity, returned words (`Cert.nret`),
frame size (`fsN`) and entry pc, its completeness data (`Plumb`), its value table, and the next
frame's cells where a loop helper's tail call's arguments are computed (`nextCells`). -/
structure SX where
  D : CD
  pmax : ℕ
  acs : List (ℕ × List (List ℕ))
  main : Bool
  G : Check.Glob
  cs : List ℕ
  name : String
  nargs : ℕ
  nret : ℕ
  fs : ℕ
  entry : ℕ
  P : B2C.Plumb
  vc : List (List ℕ)
  nx : List ℕ
  /-- Its self frame pointer cells (`selfCells`), and its number of instructions. -/
  env : List ℕ
  ni : ℕ
  /-- Its tail call's arguments (`tailArgs`). -/
  ta : List V
  /-- Its body's number of positions, and whether it is a loop helper (`Core.Fn.loop`). -/
  np : ℕ
  loop : Bool

/-- `k b`, `b` evaluated first. -/
def boolSeq {β : Sort _} (b : Bool) (k : Bool → β) : β := Bool.rec (k false) (k true) b

/-- `k l`, `l` evaluated to its first constructor. -/
def listSeq' {α : Type} {β : Sort _} (l : List α) (k : List α → β) : β :=
  List.rec (motive := fun _ ↦ β) (k []) (fun h t _ ↦ k (h :: t)) l

/-- A state, its fields evaluated first: a state built from the last one's fields would otherwise
hold a chain of projections back to the walk's start. -/
noncomputable def skMk (si c ci : ℕ) (ch dead : Bool) (stk : List Pend) (B nb : ℕ) (es : List ℕ) (uq nm cn : ℕ) :
    Option SkSt :=
  natSeq si fun si ↦ natSeq c fun c ↦ natSeq ci fun ci ↦ natSeq B fun B ↦ natSeq nb fun nb ↦ natSeq uq fun uq ↦
  natSeq nm fun nm ↦ natSeq cn fun cn ↦
  boolSeq ch fun ch ↦ boolSeq dead fun dead ↦ listSeq' stk fun stk ↦ listSeq' es fun es ↦
  some ⟨si, c, ci, ch, dead, stk, B, nb, es, uq, nm, cn⟩

/-- Bit `n` of `s`. -/
def bitK (s n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s n) 1) 1

/-- `s` with bit `n` set. -/
def setK (s n : ℕ) : ℕ := Nat.lor s (Nat.shiftLeft 1 n)

/-- A loop helper (`Core.Fn.loop`, apart from its module): its body ends with a `callIf` to
itself, then `ret []`. -/
def loopS (fn : Core.Fn) : Bool :=
  match fn.body.reverse with
  | .ret [] :: .callIf _ g _ :: _ => g == fn.name
  | _ => false

/-- The context the pack of function `f` (core IR `cf`, certificate `C`) checks it in: its
certificate `D`, the arms it counts apart `acs`, whether it is `main`, its view `V` of its callees,
its frame size `fs`, completeness data `P`, value table `vc`, next frame's cells `nx`, and its
numbers of instructions `ni` and of body positions `np`. -/
noncomputable def sxOf (D : CD) (acs : List (ℕ × List (List ℕ))) (main : Bool) (V : Check.Glob)
    (f : CompiledFunction) (cf : Core.Fn) (C : Check.Cert) (fs : ℕ) (P : B2C.Plumb) (vc : List (List ℕ))
    (nx : List ℕ) (ni np : ℕ) : SX :=
  ⟨D, cOfL P.pmax, acs, main, V.restrict C.callees, C.callees, cf.name, cf.params.length, C.nret, fs, f.entryPc,
    P, vc, nx, C.facts.env.map (·.1), ni, B2C.tailArgsL cf, np, loopS cf⟩

/-- A body returns only at its end (`B2C.lastOkC`). -/
def lastOkS : List Stmt → Bool
  | [] => false
  | [.ret _] => true
  | s :: ss => Stmt.noRet s && lastOkS ss

/-! ### The body's walks by the recursors

The kernel reduces a structural recursion through its `brecOn`, several times the steps of the
recursor's own: the checks of a whole body walk it by `Stmt.rec` (`sizeLR`, `lastOkR`), each equal to
the structural function its spec reads (`sizeLR_eq`, `lastOkR_eq`). -/

/-- `Local.size`, `Local.sizeL` and `Local.sizeA` by the recursors. -/
noncomputable def sizeR (s : Stmt) : ℕ :=
  Stmt.rec (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ) (motive_3 := fun _ ↦ ℕ)
    (fun _ ↦ 1) (fun _ _ _ rz rn ↦ Nat.succ (Nat.add rz rn)) (fun _ _ ra ↦ Nat.succ ra) (fun _ _ _ ↦ 1)
    (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (fun _ ↦ 1) 0 (fun _ _ r rs ↦ Nat.add r rs) 0 (fun _ _ rb rbs ↦ Nat.add rb rbs) s

@[inherit_doc sizeR]
noncomputable def sizeLR (ss : List Stmt) : ℕ :=
  Stmt.rec_1 (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ) (motive_3 := fun _ ↦ ℕ)
    (fun _ ↦ 1) (fun _ _ _ rz rn ↦ Nat.succ (Nat.add rz rn)) (fun _ _ ra ↦ Nat.succ ra) (fun _ _ _ ↦ 1)
    (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (fun _ ↦ 1) 0 (fun _ _ r rs ↦ Nat.add r rs) 0 (fun _ _ rb rbs ↦ Nat.add rb rbs) ss

@[inherit_doc sizeR]
noncomputable def sizeAR (bs : List (List Stmt)) : ℕ :=
  Stmt.rec_2 (motive_1 := fun _ ↦ ℕ) (motive_2 := fun _ ↦ ℕ) (motive_3 := fun _ ↦ ℕ)
    (fun _ ↦ 1) (fun _ _ _ rz rn ↦ Nat.succ (Nat.add rz rn)) (fun _ _ ra ↦ Nat.succ ra) (fun _ _ _ ↦ 1)
    (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (fun _ ↦ 1) 0 (fun _ _ r rs ↦ Nat.add r rs) 0 (fun _ _ rb rbs ↦ Nat.add rb rbs) bs

/-- `Stmt.noRet`, `Stmt.noRetList` and `Stmt.noRetArms` by the recursors. -/
noncomputable def noRetR (s : Stmt) : Bool :=
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) s

@[inherit_doc noRetR]
noncomputable def noRetLR (ss : List Stmt) : Bool :=
  Stmt.rec_1 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) ss

@[inherit_doc noRetR]
noncomputable def noRetAR (bs : List (List Stmt)) : Bool :=
  Stmt.rec_2 (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun _ ↦ true) (fun _ _ _ rz rn ↦ rz && rn) (fun _ _ ra ↦ ra) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun _ ↦ false) true (fun _ _ r rs ↦ r && rs) true (fun _ _ rb rbs ↦ rb && rbs) bs

/-- A `ret`. -/
def isRet : Stmt → Bool
  | .ret _ => true
  | _ => false

/-- `lastOkS` by the recursors. -/
noncomputable def lastOkR (ss : List Stmt) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun s ss r ↦ Bool.rec (noRetR s && r) (isRet s) ss.isEmpty) ss

mutual
theorem sizeR_eq : ∀ s : Stmt, sizeR s = Local.size s
  | .ite _ z n => by
    show Nat.succ (Nat.add (sizeLR z) (sizeLR n)) = _
    rw [sizeLR_eq z, sizeLR_eq n, Local.size]; rfl
  | .match_ _ arms => by
    show Nat.succ (sizeAR arms) = _
    rw [sizeAR_eq arms, Local.size]
  | .atom _ => rfl
  | .call .. => rfl
  | .callIf .. => rfl
  | .dispatch .. => rfl
  | .ret _ => rfl

theorem sizeLR_eq : ∀ ss : List Stmt, sizeLR ss = Local.sizeL ss
  | [] => rfl
  | s :: ss => by
    show Nat.add (sizeR s) (sizeLR ss) = _
    rw [sizeR_eq s, sizeLR_eq ss, Local.sizeL]; rfl

theorem sizeAR_eq : ∀ bs : List (List Stmt), sizeAR bs = Local.sizeA bs
  | [] => rfl
  | b :: bs => by
    show Nat.add (sizeLR b) (sizeAR bs) = _
    rw [sizeLR_eq b, sizeAR_eq bs, Local.sizeA]; rfl
end

mutual
theorem noRetR_eq : ∀ s : Stmt, noRetR s = Stmt.noRet s
  | .ite _ z n => by
    show (noRetLR z && noRetLR n) = _
    rw [noRetLR_eq z, noRetLR_eq n, Stmt.noRet]
  | .match_ _ arms => by
    show noRetAR arms = _
    rw [noRetAR_eq arms, Stmt.noRet]
  | .atom _ => rfl
  | .call .. => rfl
  | .callIf .. => rfl
  | .dispatch .. => rfl
  | .ret _ => rfl

theorem noRetLR_eq : ∀ ss : List Stmt, noRetLR ss = Stmt.noRetList ss
  | [] => rfl
  | s :: ss => by
    show (noRetR s && noRetLR ss) = _
    rw [noRetR_eq s, noRetLR_eq ss, Stmt.noRetList]

theorem noRetAR_eq : ∀ bs : List (List Stmt), noRetAR bs = Stmt.noRetArms bs
  | [] => rfl
  | b :: bs => by
    show (noRetLR b && noRetAR bs) = _
    rw [noRetLR_eq b, noRetAR_eq bs, Stmt.noRetArms]
end

theorem lastOkR_eq : ∀ ss : List Stmt, lastOkR ss = lastOkS ss
  | [] => rfl
  | [s] => by
    show isRet s = lastOkS [s]
    cases s <;> simp [isRet, lastOkS]
  | s :: t :: ts => by
    show (noRetR s && lastOkR (t :: ts)) = lastOkS (s :: t :: ts)
    rw [noRetR_eq, lastOkR_eq (t :: ts)]
    cases s <;> rfl

/-- No key of `t` (slots of `w` bits) at or past `n`: each leaf, holding the keys `r + s·k`, has
no slot `k` with `r + s·k ≥ n`. -/
noncomputable def ptBelow (w : ℕ) (t : PTree) (n : ℕ) : Bool :=
  PTree.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
    (fun m r s ↦ Nat.beq (Nat.shiftRight m (Nat.add 64 (Nat.mul w (Nat.div (Nat.sub (Nat.add n s) (Nat.add r 1)) s)))) 0)
    (fun _ _ gl gr r s ↦ gl r (Nat.mul 2 s) && gr (Nat.add r s) (Nat.mul 2 s)) t 0 1

/-! ## Values, call sites, callees, jump tables -/

section Ctl

variable (X : SX)

/-- A value's cell. -/
noncomputable def vcell (v : V) : ℕ := bits (vlane X.vc v.idx) 0 16

/-- Values' cells. -/
noncomputable def cellsV (vs : List V) : List ℕ := List.rec (motive := fun _ ↦ List ℕ) [] (fun v _ r ↦ vcell X v :: r) vs

/-- Values' lanes, each evaluated. -/
noncomputable def lanesV (vs : List V) : List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ) [] (fun v _ r ↦ natSeq (vlane X.vc v.idx) fun l ↦ l :: r) vs

/-- The selectors among `vs` named, added to `nm`: a value `V.n u` names `u`'s selector. -/
noncomputable def nameV (vs : List V) (nm : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun nm ↦ nm)
    (fun v _ r nm ↦ natSeq (bits (vlane X.vc v.idx) 16 16) fun s ↦
      r (bif Nat.beq s 0 || !v.path.isEmpty || !Nat.beq v.tag 0 then nm else setK nm s)) vs nm

/-- A selector the path names (`selOk`): a parameter, or a value of an atom or a call's return in
the current block or an ancestor, before. -/
noncomputable def selOkS (nm : ℕ) (v : V) : Bool :=
  v.path.isEmpty && Nat.beq v.tag 0 &&
  (Nat.blt v.idx X.nargs || natSeq (bits (vlane X.vc v.idx) 16 16) fun s ↦ !Nat.beq s 0 && bitK nm s)

/-- Cells in the frame past the header (`B2C.inFrame`). -/
noncomputable def inFr (cs : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun c _ r ↦ Nat.ble 2 c && Nat.blt c X.fs && r) cs

/-- A cell in the frame past the header, or one of the next frame's cells. -/
noncomputable def cellOkS (c : ℕ) : Bool :=
  (Nat.ble 2 c && Nat.blt c X.fs) || List.rec (motive := fun _ ↦ Bool) false (fun d _ r ↦ Nat.beq c d || r) X.nx

/-- Every cell `cellOkS`. -/
noncomputable def cellsOkS (cs : List ℕ) : Bool := List.rec (motive := fun _ ↦ Bool) true (fun c _ r ↦ cellOkS X c && r) cs

/-- The callee entered at `e` (`calleeS`): the first of the function's callees entered there, a
good one. -/
noncomputable def calleeSig (e : ℕ) : Option (ℕ × Check.Sig) :=
  (X.cs.find? fun j ↦ X.G.good j && Nat.beq (X.G.sig j).entry e).map fun j ↦ (j, X.G.sig j)

/-- A call of `f` with `na` arguments and `nr` returns into the callee entered at `e`. -/
noncomputable def calleeOk (f : String) (na nr e : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun js ↦ f == js.2.name && Nat.beq js.2.nargs na && Nat.beq js.2.nret nr)
    (calleeSig X e)

/-- The call site of a call with these argument and return values (`siteOf`). -/
def siteS (args rets : List V) : Option B2C.Site :=
  X.P.sites.find? fun s ↦ s.args == args.map (·.idx) && s.rets == rets.map (·.idx)

/-- The call site is the code's: callee frame pointer cell `q`, return pc `r`, dispatch target
cell `t`. -/
def siteOkS (args rets : List V) (q r t : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun s ↦ Nat.beq s.q q && Nat.beq s.r r && Nat.beq s.tgt t)
    (siteS X args rets)

/-- Slot `base + k` of the jump table holds the entry of the callee named `fs[k]`, of `na`
arguments and `nr` returns (`tcOk`). -/
noncomputable def tcOkS (base na nr : ℕ) (fs : List String) (k : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun f _ r k ↦ Option.rec (motive := fun _ ↦ Bool) false (fun pc ↦ calleeOk X f na nr pc)
      (X.G.jt.get (Nat.add base k)) && r (Nat.add k 1)) fs k

/-- Arm `k` of a `match` of table base `base - 1` (`base = 0`: an `ite`, no table) starts at
offset `s`: the jump table's slot (`armsOk`). -/
noncomputable def slotOk (base k s : ℕ) : Bool :=
  Nat.beq base 0 || X.G.jt.get (Nat.add (Nat.sub base 1) k) == some (Nat.add X.entry s)

/-- Arm block `b`'s chained table read: the next arm's target and the chain's selector cell and
base (`chn ≠ 0`), else none. -/
noncomputable def chainRowOk (b : ℕ) (ct : List ℕ) (chn : ℕ) : Bool :=
  Nat.beq (gv wChain X.D.chain b) (bif Nat.beq chn 0 then 0 else Nat.lor (ct.headD 0) (Nat.shiftLeft chn 16))

/-- The chained `match` on value number `x`, if any (`Plumb.chains`): its arms' targets, the next
selector and table base. -/
def chainOfS (x : ℕ) : Option (List ℕ × ℕ × ℕ) :=
  (X.P.chains.find? fun ch ↦ Nat.beq ch.2.1 x).map fun ch ↦ ch.2.2

/-- Call `i`'s frame row: `1 + 4c` at slot `2 + k` for its argument or return `k` at cell `c`,
nothing else among its `ff` slots. -/
noncomputable def frameOk (i : ℕ) (cl : List ℕ) : Bool :=
  Nat.ble (Nat.add 2 cl.length) X.D.ff &&
  Nat.rec (motive := fun _ ↦ Bool) true
    (fun o r ↦ r && Nat.beq (gv wFrame X.D.frame (Nat.add (Nat.mul i X.D.ff) o))
      (bif Nat.ble 2 o && Nat.blt (Nat.sub o 2) cl.length then Nat.add 1 (Nat.mul 4 (cl.getD (Nat.sub o 2) 0)) else 0))
    X.D.ff

/-! ### Atoms -/

/-- The row's kind and cells, bits `[0, 84)`. -/
def rowKC (row : ℕ) : ℕ := bits row 0 84

/-- Kind `k` on cells `cs`. -/
noncomputable def kc (k : ℕ) (cs : List ℕ) : ℕ := Nat.lor k (Nat.shiftLeft (packL cs) 4)

/-- Cells `cs` consecutive from `c`. -/
noncomputable def consec (c : ℕ) (cs : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun d _ r c ↦ Nat.beq d c && r (Nat.add c 1)) cs c

/-- The cells of lanes. -/
noncomputable def cellsL (ls : List ℕ) : List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ) [] (fun l _ r ↦ natSeq (bits l 0 16) fun c ↦ c :: r) ls

/-- A constant's word, `k0 + 2^64·k1`. -/
def limbsOf (x : LeanVM.Parameters.E) : ℕ := Nat.add (Check.limbNat x 0) (Nat.mul (Nat.pow 2 64) (Check.limbNat x 1))

/-- A row of kind `k` on cells `cs` (bits `[0, 104)`, no `aux`), its cells in the frame (`fr`) or
`cellOkS`. -/
noncomputable def rowIs (row k : ℕ) (cs : List ℕ) (fr : Bool) : Bool :=
  Bool.rec (cellsOkS X cs) (inFr X cs) fr && Nat.beq (bits row 0 104) (kc k cs)

/-- A constant's row: its cell `cellOkS`, its word `w` at its `aux`. -/
noncomputable def constRowOk (row : ℕ) (cs : List ℕ) (w : ℕ) : Bool :=
  cellsOkS X cs && Nat.beq (rowKC row) (kc 1 cs) && Nat.beq (cstOf X.D row) w

/-- A `load`'s row: its offset `off` as `aux`. -/
noncomputable def loadRowOk (row : ℕ) (cs : List ℕ) (off : ℕ) : Bool :=
  inFr X cs && Nat.beq (bits row 0 104) (Nat.lor (kc 5 cs) (Nat.shiftLeft off 84)) && Nat.blt off (Nat.pow 2 20)

/-- A `KECCAK`'s row, its `n` input cells first in `cs` and its layouts `lay`: its outputs'
consecutive cells from the first, their number and the layouts, its inputs at its `aux`. -/
noncomputable def keccakRowOk (row : ℕ) (cs : List ℕ) (n lay : ℕ) : Bool :=
  listSeq' (cs.drop n) fun os ↦ natSeq (os.headD 0) fun o ↦
  inFr X cs && consec o os && Nat.beq (rowKC row) (kc 9 [o, lay, os.length]) &&
    Nat.beq (wideOf X.D row) (packL (cs.take n))

/-- Atom `a`'s row by its kind, `cs` the cells of `atomUses a`. -/
noncomputable def kindRowOk (row : ℕ) (a : Core.Atom) (cs : List ℕ) : Bool :=
  match a with
  | .const _ x => constRowOk X row cs (limbsOf x)
  | .add .. => rowIs X row 2 cs false
  | .mul .. => rowIs X row 3 cs false
  | .copy .. => rowIs X row 4 cs false
  | .assertEq .. => rowIs X row 4 cs false
  | .load _ _ off => loadRowOk X row cs off
  | .touch t _ => rowIs X row 5 (vcell X t :: cs) true
  | .assertNe .. => rowIs X row 6 cs true
  | .rangeCheck _ _ t1 t2 _ =>
      Nat.beq cs.length 3 && rowIs X row 7 [cs.headD 0, cs.getD 1 0, vcell X t1, vcell X t2, cs.getD 2 0] true
  | .assertInK .. => rowIs X row 8 cs true
  | .keccak ins _ inOdd outOdd =>
      keccakRowOk X row cs ins.length (Nat.add (bif inOdd then 1 else 0) (bif outOdd then 2 else 0))
  | .frameAddr _ (_ :: _) => rowIs X row 10 (cs.take 2) true
  | _ => false

/-- **Atom `a`'s row** (`Local.AtomRec`, `locC` of it on the value table's cells): of kind none, or
the atom's kind and cells, its `aux` (a `load`'s offset; a constant's word, a `KECCAK`'s inputs),
its cells in the frame (`fileB`'s). Its block is the skeleton's (`atomStep`). -/
noncomputable def atomRowOk (row : ℕ) (a : Core.Atom) : Bool :=
  Nat.beq (bits row 0 4) 0 || kindRowOk X row a (cellsL (lanesV X (atomUses a)))

/-- The length of `l`, by the recursor. -/
def lenR {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ ↦ ℕ) 0 (fun _ _ r ↦ Nat.succ r) l

theorem lenR_eq {α : Type} (l : List α) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons _ l ih => show Nat.succ (lenR l) = _; rw [ih]; rfl

/-- The length of `ls.flatten`, by the recursors. -/
noncomputable def lenFlat {α : Type} (ls : List (List α)) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun l _ r ↦ Nat.add (lenR l) r) ls

theorem lenFlat_eq {α : Type} (ls : List (List α)) : lenFlat ls = ls.flatten.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih => show Nat.add (lenR l) (lenFlat ls) = _; rw [ih, lenR_eq, List.flatten_cons, List.length_append]; rfl

/-- `keccakRowOk` on the cells `ci ++ co` of a `KECCAK`'s inputs and outputs, from the two lists: the kernel
walks neither a joined list nor its `take` and `drop`. -/
noncomputable def keccakRowOkF (row : ℕ) (ci co : List ℕ) (lay : ℕ) : Bool :=
  natSeq (co.headD 0) fun o ↦
  inFr X ci && inFr X co && consec o co && Nat.beq (rowKC row) (kc 9 [o, lay, lenR co]) &&
    Nat.beq (wideOf X.D row) (packL ci)

/-- `atomRowOk` as the walks run it (`atomRowOkF_eq`): a `KECCAK`'s inputs and outputs apart. -/
noncomputable def atomRowOkF (row : ℕ) (a : Core.Atom) : Bool :=
  Nat.beq (bits row 0 4) 0 ||
    match a with
    | .keccak ins outs inOdd outOdd =>
      keccakRowOkF X row (cellsL (lanesV X ins)) (cellsL (lanesV X outs))
        (Nat.add (bif inOdd then 1 else 0) (bif outOdd then 2 else 0))
    | a => kindRowOk X row a (cellsL (lanesV X (atomUses a)))

/-- The step of `rowsOk`: an atom at a position in `[a, b)` passes `atomRowOk`. -/
noncomputable def rowStep (a b : ℕ) (u : Unit) (q : ℕ) (s : Stmt) (_ : Local.Ctx) : Option Unit :=
  match s with
  | .atom t => bif Nat.ble a q && Nat.blt q b then (bif atomRowOkF X (atomRow X.D q) t then some u else none) else some u
  | _ => some u

/-- **The atom rows of positions `[a, b)`** among the statements `ss` from position `p`, of a body
of `n` positions and arms' ends `es`. A large body's rows are checked by ranges, apart from its
skeleton, which checks only each row's block. -/
noncomputable def rowsOk (n : ℕ) (ss : List Stmt) (p : ℕ) (es : List ℕ) (a b : ℕ) : Bool :=
  (Local.foldL (rowStep X a b) ss ⟨n, 0, 0⟩ p () es).isSome

/-- **The atom rows of the statements `ss`** from position `p`, which end at position `p'`, of a body of `n`
positions and arms' ends `es`. A large body's rows are checked by runs of its top-level statements, each walked
once, the next run starting where one ends (`rowsFrom_step`). -/
noncomputable def rowsTo (n : ℕ) (ss : List Stmt) (p : ℕ) (es : List ℕ) (p' : ℕ) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun r ↦ Nat.beq r.1 p')
    (Local.foldL (rowStep X p p') ss ⟨n, 0, 0⟩ p () es)

/-! ### The layout's blocks and the tables' extents -/

/-- Block `b`'s record has parent `par`, context `⟨se, br, sa⟩` (`Block.ctx`), kind `kd` and arm
index `arm`. -/
noncomputable def blkOk (b par sa se br kd arm : ℕ) : Bool :=
  natSeq (gv Local.blockW X.D.L.blocks b) fun x ↦
  Nat.beq (bits x 0 16) par && Nat.beq (bits x 72 20) sa && Nat.beq (bits x 92 20) se &&
    Nat.beq (bits x 112 20) br && Nat.beq (bits x 132 4) kd && Nat.beq (bits x 136 12) arm

/-- The fixed cells' table is `Plumb.stat` (sorted by cell), each constant's low limb below `2^64`: from cell
`o`, `k` cells left. -/
noncomputable def statRun (k : ℕ) : ℕ → List (ℕ × B2C.PC) → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → List (ℕ × B2C.PC) → Bool) (fun _ _ ↦ true)
    (fun _ r o ps ↦ natSeq (statC X.D o) fun s ↦
      List.rec (motive := fun _ ↦ Bool) (Nat.beq s 0 && r (Nat.add o 1) [])
        (fun p ps' _ ↦ bif Nat.beq p.1 o then
            Nat.beq s (bif Nat.ble 2 o then
              B2C.PC.rec (motive := fun _ ↦ ℕ) (fun k0 k1 ↦ Nat.add (Nat.mul 4 (Nat.add k0 (Nat.mul (Nat.pow 2 64) k1))) 2)
                (fun e ↦ Nat.add (Nat.mul 4 e) 1) p.2 else 0) &&
              B2C.PC.rec (motive := fun _ ↦ Bool) (fun k0 _ ↦ Nat.blt k0 18446744073709551616) (fun _ ↦ true) p.2 &&
              r (Nat.add o 1) ps'
          else Nat.beq s 0 && r (Nat.add o 1) (p :: ps')) ps) k

/-- The next frame's table: for a loop helper's tail call (`tailArgs` `ta` on cells `tc`), `3` at
its self cells, `2 + 4i` at header cell `i`, `1 + 4c` at parameter cell `2 + k` for argument `k`
at cell `c`; none else. -/
def nxWant (tc : List ℕ) (o : ℕ) : ℕ :=
  bif tc.isEmpty then 0 else bif X.env.any (Nat.beq o) then 3 else bif Nat.blt o 2 then Nat.add 2 (Nat.mul 4 o)
  else bif Nat.blt (Nat.sub o 2) tc.length then Nat.add 1 (Nat.mul 4 (tc.getD (Nat.sub o 2) 0)) else 0

/-- Callee `k`'s self table rows (`self`, `256k + o`): its entry `+ 2`, then `1` at each of its self
frame pointer cells below `256` and none else, for the callee entered there; past the last, none. -/
noncomputable def selfRun (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ false)
    (fun _ r k ↦ natSeq (gv wSelf X.D.self (Nat.mul 256 k)) fun e2 ↦
      bif Nat.beq e2 0 then ptBelow wSelf X.D.self (Nat.mul 256 k)
      else Option.rec (motive := fun _ ↦ Bool) false
        (fun js ↦ Nat.ble 2 e2 &&
          Nat.rec (motive := fun _ ↦ Bool) true
            (fun o r' ↦ r' && Nat.beq (gv wSelf X.D.self (Nat.add (Nat.mul 256 k) (Nat.add o 1)))
              (bif js.2.env.any (fun c ↦ Nat.beq c.1 (Nat.add o 1)) then 1 else 0)) 255 && r (Nat.add k 1))
        (calleeSig X (Nat.sub e2 2))) fuel

/-- **The function-wide tables**: the fixed cells (`Plumb.stat`, none past the frame), the next
frame's (`nxWant`, a loop helper's alone, never `main`'s), the callees' self cells (`selfRun`); each
count of `Plumb.pmax` and of the arms' caps a field of `24` bits, so that `cOfL` keeps it; the frame
within `2^16` cells, so that a cell in the frame fits a record's `16`-bit field. -/
noncomputable def tabsOk : Bool :=
  Nat.ble X.fs 65536 && (X.ta.isEmpty || X.loop) && (!X.main || X.ta.isEmpty) && X.P.pmax.all (fun x ↦ Nat.blt x 16777216) && X.acs.all (fun a ↦ a.2.all fun cs ↦ cs.all fun x ↦ Nat.blt x 16777216) &&
  ptBelow wStat X.D.stat X.fs && statRun X X.fs 0 X.P.stat &&
  listSeq' (cellsV X (X.ta)) (fun tc ↦
    natSeq (Nat.max (Nat.add 2 tc.length) (Nat.add 1 (X.env.foldr Nat.max 0))) fun m ↦
    ptBelow wNx X.D.nx m &&
    Nat.rec (motive := fun _ ↦ Bool) true (fun o r ↦ r && Nat.beq (nxC X.D o) (nxWant X tc o)) m) &&
  selfRun X (Nat.add X.cs.length 1) 0

end Ctl

/-! ## Arms -/

/-- **An arm ends**, its current segment's record `x` (`own`: its block the arm's): its current
segment leaves to the join, or to the chained table through its block's chained read (`sUsed`
clear), the arm's counts within its cap, then the next arm starts at the next segment from the
branch's counts, or the walk goes on at the join's segment. A current segment of a block outside
the arm's is the join's already (the arm ended in a call returning there): the arm adds nothing and
the cursor stays. No chained `match` comes next: its table jump would leave the arm. The next arm
starts at its jump table slot, its chained table read its row. -/
noncomputable def closeArmB (X : SX) (st : SkSt) (p : Pend) (ps : List Pend) (x : ℕ) (own : Bool) : Option SkSt :=
  Local.bindO (bif own then cAdd st.c (sCnt x) else some st.c) fun ca ↦
  natSeq (bif own then (bif Nat.beq (sExit x) Local.exTbl then 0 else sJoin x) else Nat.add (sStart x) 1) fun J ↦
  let ch := own && Nat.beq (sExit x) Local.exTbl
  bif !st.ch && (ch || !Nat.beq J 0) && (Nat.beq p.k 0 || p.ch == ch) && (Nat.beq p.J 0 || Nat.beq p.J J) &&
      (!p.cnt || cLe ca (cOfL (p.caps.headD []))) && (!ch || (!Nat.beq p.chn 0 && Nat.beq (sUsed x) 0)) &&
      Nat.beq (hiOf X.D st.B) st.nb then
    natSeq (cMax p.cm ca) fun cm ↦
    natSeq (Nat.lor p.um st.uq) fun um ↦
    natSeq (bif own then Nat.add st.si 1 else st.si) fun si ↦
    bif Nat.beq p.left 0 then
      (bif ch then skMk si (bif p.cnt then p.cj else cm) st.ci true false ps p.par st.nb st.es um p.nm0 p.chn
       else natSeq (segR X.D si) fun y ↦
         bif Nat.beq (Nat.add (sStart y) 1) J then
           skMk si (bif p.cnt then p.cj else cm) st.ci false false ps p.par st.nb st.es um p.nm0 0
         else none)
    else
      List.rec (motive := fun _ ↦ Option SkSt) none
        (fun e' es' _ ↦
          natSeq (segR X.D si) fun y ↦
          listSeq' p.ct.tail fun ct ↦
          bif (Nat.beq p.t 0 || Nat.beq (Nat.add (sStart y) 1) p.t) && slotOk X p.base (Nat.add p.k 1) (sStart y) &&
              chainRowOk X st.nb ct p.chn &&
              blkOk X st.nb p.par p.e e' p.q (bif Nat.beq p.t 0 then Local.kindArm else Local.kindNonzero) (Nat.add p.k 1) then
            skMk si (bif p.cnt then 0 else p.c0) st.ci false false
              (⟨e', Nat.sub p.left 1, p.c0, p.cj, cm, J, p.t, p.caps.tail, p.cnt, ch, Nat.add p.k 1, p.par, p.u0, um,
                p.nm0, p.base, ct, p.chn, p.q⟩ :: ps) st.nb
              (Nat.add st.nb 1) es' p.u0 p.nm0 0
          else none)
        st.es
  else none

/-- `closeArmB` at the current segment, whether its block is the arm's decided first: a segment of
another block runs only past the arm, so the arm's facts never justify it. -/
noncomputable def closeArm (X : SX) (st : SkSt) (p : Pend) (ps : List Pend) : Option SkSt :=
  natSeq (segR X.D st.si) fun x ↦
  Bool.rec (motive := fun _ ↦ Option SkSt) (closeArmB X st p ps x false) (closeArmB X st p ps x true)
    (Nat.beq (sBlk x) st.B)

/-- Every arm ending at or before position `q` ends (`n` arms at most, none left after). -/
noncomputable def closeTo (X : SX) (q : ℕ) : ℕ → SkSt → Option SkSt :=
  Nat.rec (motive := fun _ ↦ SkSt → Option SkSt)
    (fun st ↦ List.rec (motive := fun _ ↦ Option SkSt) (some st) (fun p _ _ ↦ bif Nat.ble p.e q then none else some st)
      st.stk)
    (fun _ r st ↦ List.rec (motive := fun _ ↦ Option SkSt) (some st)
      (fun p ps _ ↦ bif Nat.ble p.e q then Local.bindO (closeArm X st p ps) r else some st) st.stk)

/-- The current segment ends in exit `k` at the anchor of control statement `ci` (of kind `kd`), a
statement of the current block, the segment's block the current one or an ancestor (its facts in
force): its record, and the control statement's. -/
noncomputable def exitAt (X : SX) (st : SkSt) (k kd : ℕ) : Option (ℕ × ℕ) :=
  natSeq (segR X.D st.si) fun x ↦
  natSeq (gv Local.ctlW X.D.T.ctls st.ci) fun r ↦
  bif Nat.beq (sExit x) k && Nat.beq (cKind r) kd && Nat.beq (bits r 20 20) (sStop x) && Nat.beq (cBlk r) st.B &&
      anc X.D (sBlk x) st.B && !st.ch && !st.dead then
    some (x, r) else none

/-- A branch's `n + 1` arms open from counts `c0`, the first at segment `si`, its end the next of
`es`; a `match`'s from its table at `base - 1` (`base = 0`: an `ite`), chained through the
targets `ct` and the next selector's cell and table base `chn` (`0`: not chained). -/
noncomputable def openArms (X : SX) (st : SkSt) (q si c0 t n : ℕ) (key : Option (List (List ℕ))) (base : ℕ)
    (ct : List ℕ) (chn : ℕ) : Option SkSt :=
  natSeq (segR X.D si) fun y ↦
  bif slotOk X base 0 (sStart y) && chainRowOk X st.nb ct chn &&
      blkOk X st.nb st.B (Nat.add q 1) (st.es.headD 0) q (bif Nat.beq t 0 then Local.kindArm else Local.kindZero) 0 then
  List.rec (motive := fun _ ↦ Option SkSt) none
    (fun e es _ ↦ Option.rec (motive := fun _ ↦ Option SkSt)
      (skMk si c0 (Nat.add st.ci 1) false false
        (⟨e, n, c0, c0, 0, 0, t, [], false, false, 0, st.B, st.uq, 0, st.nm, base, ct, chn, q⟩ :: st.stk)
        st.nb (Nat.add st.nb 1) es st.uq st.nm 0)
      (fun caps ↦ skMk si 0 (Nat.add st.ci 1) false false
        (⟨e, n, 0, c0, 0, 0, t, caps, true, false, 0, st.B, st.uq, 0, st.nm, base, ct, chn, q⟩ :: st.stk)
        st.nb (Nat.add st.nb 1) es st.uq st.nm 0)
      key) st.es
  else none

/-- The arms' caps of the `match` on value `v`, if counted apart. -/
def armKey (acs : List (ℕ × List (List ℕ))) (v : V) : Option (List (List ℕ)) :=
  (acs.find? fun a ↦ Nat.beq a.1 v.idx).map Prod.snd

/-- A `match` on `v` of `n` arms, chained or not (`chainPre`): its targets one per arm in the
frame, its next selector named and in the frame; the targets and the next selector's cell and
base `c + 2^16 b`, or none. -/
noncomputable def chainPreS (X : SX) (nm : ℕ) (v : V) (n : ℕ) : Option (List ℕ × ℕ) :=
  Option.rec (motive := fun _ ↦ Option (List ℕ × ℕ)) (some ([], 0))
    (fun ch ↦ natSeq (vcell X (V.n ch.2.1)) fun y ↦
      bif Nat.beq ch.1.length n && selOkS X nm (V.n ch.2.1) && inFr X (y :: ch.1) then
        some (ch.1, Nat.lor y (Nat.shiftLeft ch.2.2 16)) else none)
    (chainOfS X v.idx)

/-- **One statement** at position `q`, after the arms ended before it. -/
noncomputable def skStep (X : SX) (st : SkSt) (q : ℕ) (s : Stmt) : Option SkSt :=
  match s with
  | .atom _ => none
  | .ite c _ _ =>
    Local.bindO (exitAt X st Local.exBr ctlIte) fun (x, r) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c0 ↦
    natSeq (Nat.add st.si 1) fun si ↦
    natSeq (segR X.D si) fun y ↦
    bif Nat.beq (sStart y) (Nat.add (sStop x) 1) && Nat.beq (cSel r) (vcell X c) && inFr X [cSel r] then
      openArms X st q si c0 (Nat.add (sTgt x) 1) 1 none 0 [] 0
    else none
  | .match_ v arms =>
    natSeq (Nat.sub arms.length 1) fun n ↦
    bif v.path.isEmpty && Nat.beq v.tag 0 && selOkS X st.nm v && Nat.blt 0 arms.length then
      Local.bindO (chainPreS X st.nm v (Nat.add n 1)) fun (ct, chn) ↦
      bif st.ch then
        natSeq (gv Local.ctlW X.D.T.ctls st.ci) fun r ↦
        bif Nat.beq (cKind r) ctlChained && Nat.beq (cBlk r) st.B && Nat.beq (vcell X v) (bits st.cn 0 16) then
          openArms X st q st.si st.c 0 n (armKey X.acs v) (Nat.add (Nat.shiftRight st.cn 16) 1) ct chn
        else none
      else
        Local.bindO (exitAt X st Local.exTbl ctlMatch) fun (x, r) ↦
        Local.bindO (cAdd st.c (sCnt x)) fun c0 ↦
        bif Nat.beq (cSel r) (vcell X v) && inFr X [cSel r, cTgt r] &&
            X.P.arms.any (fun a ↦ Nat.beq a.1 v.idx && Nat.beq a.2.1 (cTgt r) && Nat.beq a.2.2 (cBase r)) then
          openArms X st q (Nat.add st.si 1) c0 0 n (armKey X.acs v) (Nat.add (cBase r) 1) ct chn
        else none
    else none
  | .call f args rets =>
    Local.bindO (exitAt X st Local.exCall ctlCall) fun (x, r) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c ↦
    natSeq (Nat.add st.si 1) fun si ↦
    natSeq (segR X.D si) fun y ↦
    listSeq' (cellsV X (args ++ rets)) fun cl ↦
    bif Nat.beq (sStart y) (Nat.add (sStop x) 1) && !bitK st.uq (cQ r) &&
        Nat.beq (cR r) (Nat.add (sStop x) 1) && Nat.beq (sTgt x) (cR r) &&
        calleeOk X f args.length rets.length (cTgt r) && !(f == X.name) &&
        siteOkS X args rets (cQ r) (Nat.add X.entry (cR r)) 0 && inFr X (cQ r :: cl) && frameOk X st.ci cl then
      skMk si c (Nat.add st.ci 1) false false st.stk st.B st.nb st.es (setK st.uq (cQ r)) (nameV X rets st.nm) st.cn
    else none
  | .dispatch v fs args rets =>
    Local.bindO (exitAt X st Local.exTCall ctlDispatch) fun (x, r) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c ↦
    natSeq (Nat.add st.si 1) fun si ↦
    natSeq (segR X.D si) fun y ↦
    listSeq' (cellsV X (args ++ rets)) fun cl ↦
    bif Nat.beq (sStart y) (Nat.add (sStop x) 1) && !bitK st.uq (cQ r) && !bitK st.uq (cTgt r) &&
        !Nat.beq (cQ r) (cTgt r) && Nat.beq (cR r) (Nat.add (sStop x) 1) && Nat.beq (sTgt x) (cR r) &&
        Nat.beq (cSel r) (vcell X v) && v.path.isEmpty && Nat.beq v.tag 0 && selOkS X st.nm v &&
        tcOkS X (cBase r) args.length rets.length fs 0 && fs.all (fun g ↦ !(g == X.name)) &&
        siteOkS X args rets (cQ r) (Nat.add X.entry (cR r)) (cTgt r) &&
        inFr X (cTgt r :: cQ r :: cSel r :: cl) && frameOk X st.ci cl then
      skMk si c (Nat.add st.ci 1) false false st.stk st.B st.nb st.es (setK (setK st.uq (cQ r)) (cTgt r))
        (nameV X rets st.nm) st.cn
    else none
  | .callIf cv f args =>
    natSeq (gv Local.ctlW X.D.T.ctls st.ci) fun r ↦
    bif Nat.beq (cKind r) ctlTail then
      Local.bindO (exitAt X st Local.exTail ctlTail) fun (x, _) ↦
      Local.bindO (cAdd st.c (sCnt x)) fun c ↦
      bif cLe c X.pmax && Nat.beq (cSel r) (vcell X cv) && f == X.name && Nat.beq args.length X.nargs &&
          Nat.beq X.nret 0 && !X.main && (siteS X args []).isNone &&
          X.loop && Nat.beq (Nat.add q 2) X.np && inFr X [cSel r] && (cellsV X args).all (cellOkS X) &&
          Nat.beq (sStart (segR X.D (Nat.add st.si 1))) (Nat.add (sStop x) 1) then
        skMk (Nat.add st.si 1) c (Nat.add st.ci 1) false false st.stk st.B st.nb st.es st.uq st.nm st.cn
      else none
    else
      -- the call taken, or not: the code after the branch leaves to the return point
      Local.bindO (exitAt X st Local.exCall ctlCallIf) fun (x, r) ↦
      Local.bindO (cAdd st.c (sCnt x)) fun c1 ↦
      natSeq (segR X.D (Nat.add st.si 1)) fun y ↦
      Local.bindO (cAdd c1 (sCnt y)) fun c2 ↦
      natSeq (Nat.add st.si 2) fun si ↦
      natSeq (segR X.D si) fun w ↦
      listSeq' (cellsV X args) fun cl ↦
      bif Nat.beq (sStart y) (Nat.add (sStop x) 1) && Nat.beq (sJoin y) (Nat.add (cR r) 1) &&
          anc X.D (sBlk y) st.B && Nat.beq (sStart w) (cR r) && !bitK st.uq (cQ r) && Nat.beq (sTgt x) (cR r) &&
          Nat.beq (cSel r) (vcell X cv) && inFr X [cSel r] && cl.all (cellOkS X) &&
          calleeOk X f args.length 0 (cTgt r) && !(f == X.name) &&
          siteOkS X args [] (cQ r) (Nat.add X.entry (cR r)) 0 && inFr X (cQ r :: cl) && frameOk X st.ci cl then
        skMk si c2 (Nat.add st.ci 1) false false st.stk st.B st.nb st.es (setK st.uq (cQ r)) st.nm st.cn
      else none
  | .ret vs =>
    Local.bindO (exitAt X st (bif X.main then Local.exFinal else Local.exRet) ctlRet) fun (x, _) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c ↦
    listSeq' (cellsV X vs) fun cl ↦
    bif cLe c X.pmax && Nat.beq vs.length X.nret && Check.runCells (Nat.add 2 X.nargs) cl && inFr X cl then
      skMk st.si c (Nat.add st.ci 1) false true st.stk st.B st.nb st.es st.uq st.nm st.cn
    else none

/-- A control statement at position `q`: its atom row is none. -/
noncomputable def ctlStep (X : SX) (st : SkSt) (q : ℕ) (s : Stmt) : Option SkSt :=
  bif Nat.beq (atomRow X.D q) 0 then skStep X st q s else none

/-- **An atom** at position `q`: its row none or in the current block, and, if the row's selector
hint is set (`Local.AtomRec`), the selectors among its values named. A hint not set only names
fewer selectors. -/
noncomputable def atomStep (X : SX) (st : SkSt) (q : ℕ) (a : Core.Atom) : Option SkSt :=
  bif Nat.beq (atomRow X.D q) 0 || Nat.beq (bits (atomRow X.D q) 104 16) st.B then
    bif Nat.beq (bits (atomRow X.D q) 180 1) 0 then some st
    else SkSt.rec (motive := fun _ ↦ Option SkSt) (fun si c ci ch dead stk B nb es uq nm cn ↦
      natSeq (nameV X (atomUses a) nm) fun nm ↦ some ⟨si, c, ci, ch, dead, stk, B, nb, es, uq, nm, cn⟩) st
  else none

/-- The step `Local.foldL` takes: the arms ending before position `q` closed, then its statement. -/
noncomputable def skFold (X : SX) (n : ℕ) (st : SkSt) (q : ℕ) (s : Stmt) (_ : Local.Ctx) : Option SkSt :=
  Local.bindO (closeTo X q n st) fun st ↦
  match s with
  | .atom a => atomStep X st q a
  | _ => ctlStep X st q s

/-- What every piece checks of the function: the certificate's frame size, entry and `main` the
function's, the body's block no chained arm, the first segment starting at the entry. -/
noncomputable def pinOk (X : SX) : Bool :=
  (X.main || Nat.beq X.D.fs X.fs) && Nat.beq X.D.entry X.entry && X.D.main == X.main && chainRowOk X 0 [] 0 &&
    Nat.beq X.D.L.n X.ni && Nat.beq (sStart (segR X.D 0)) 0

/-- The body's block: its record, the context `⟨n, 0, 0⟩` of a body of `n` positions, `X.np`. -/
noncomputable def bodyOk (X : SX) (n : ℕ) : Bool := Nat.beq n X.np && blkOk X 0 0 0 n 0 Local.kindBody 0

/-- What the walk's end gives of the tables: no atom past the body's positions, no control
statement or block past those the walk met (`ci`, `nb`), the layout's blocks the walk's. -/
noncomputable def extentOk (D : CD) (n ci nb : ℕ) : Bool :=
  ptBelow (Nat.add (Nat.mul Local.atomW Local.atomB) 1) D.T.atoms (Nat.add (Nat.div n Local.atomB) 1) &&
    Nat.beq (Nat.shiftRight (blk Local.atomW Local.atomB D.T.atoms (Nat.div n Local.atomB))
      (Nat.mul Local.atomW (Nat.mod n Local.atomB))) 0 &&
    ptBelow Local.ctlW D.T.ctls ci && ptBelow wChain D.chain nb &&
    Nat.beq (hiOf D 0) nb && Nat.beq D.L.nb nb

/-- **The skeleton's check of a body** of `n` positions, its arms' ends `ends` in pre-order
(`Local.foldL`): the walk ends after the return with every arm closed and every segment
read. -/
noncomputable def skelOk (X : SX) (body : List Stmt) (ends : List ℕ) : Bool :=
  pinOk X &&
  natSeq (sizeLR body) fun n ↦ bodyOk X n &&
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Option.rec (motive := fun _ ↦ Bool) false (fun st ↦ st.dead && st.stk.isEmpty && r.2.2.isEmpty && st.es.isEmpty &&
        Nat.beq (Nat.add st.si 1) X.D.T.nseg && extentOk X.D n st.ci st.nb)
      (closeTo X n n r.2.1))
    (Local.foldL (skFold X n) body ⟨n, 0, 0⟩ 0 ⟨0, 0, 0, false, false, [], 0, 1, ends, 0, 0, 0⟩ ends)

/-- **The skeleton over top-level statements `ss`** of a body of `n` positions, from position `p`
and the state `(si, c, ci, ch, nb, uq, nm, cn)` with no arm open and the arms' ends `es` (at the
top level, the current block is the body): every arm closed at the end, `out` the end's position,
the state and the ends left. A large body is checked in such pieces, each ending in the next one's
start. -/
noncomputable def skelPart (X : SX) (n : ℕ) (ss : List Stmt) (p si c ci : ℕ) (ch : Bool) (nb : ℕ) (es : List ℕ)
    (uq nm cn : ℕ) (out : ℕ → SkSt → List ℕ → Bool) : Bool :=
  pinOk X && bodyOk X n &&
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Option.rec (motive := fun _ ↦ Bool) false (fun st ↦ out r.1 st r.2.2) (closeTo X r.1 n r.2.1))
    (Local.foldL (skFold X n) ss ⟨n, 0, 0⟩ p ⟨si, c, ci, ch, false, [], 0, nb, es, uq, nm, cn⟩ es)

/-- A piece's end: the next piece's start, at position `p`. -/
def partEnd (p si c ci : ℕ) (ch : Bool) (nb ne uq nm cn : ℕ) (q : ℕ) (st : SkSt) (rest : List ℕ) : Bool :=
  Nat.beq q p && !st.dead && st.stk.isEmpty && Nat.beq st.si si && Nat.beq st.c c && Nat.beq st.ci ci && st.ch == ch &&
    Nat.beq st.nb nb && Nat.beq st.es.length ne && Nat.beq rest.length ne && Nat.beq st.uq uq &&
    Nat.beq st.nm nm && Nat.beq st.cn cn

/-- The last piece's end: after the return, every arm and segment read. -/
noncomputable def lastEnd (D : CD) (n : ℕ) (_ : ℕ) (st : SkSt) (rest : List ℕ) : Bool :=
  st.dead && st.stk.isEmpty && rest.isEmpty && st.es.isEmpty && Nat.beq (Nat.add st.si 1) D.T.nseg &&
    extentOk D n st.ci st.nb

end
end LeanVM.Guest.B2C.Cplc
