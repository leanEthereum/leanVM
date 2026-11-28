/-
  LeanVM.Guest.B2C.Cplc.Skel

  The skeleton of the local completeness check: the core body's control statements walked over
  the function's segments, with the counts of the instructions a path runs.
-/

module

public import LeanVM.Guest.B2C.Cplc.Check
public import LeanVM.Guest.Local.Fold
public import LeanVM.Guest.CoreLemmas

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

Not yet here (the design's §3.2): the call sites, callees and arities, the jump tables' slots
(`armsOk`, `tcOk`), the return cells, the selectors' names, and the atom rows against the IR.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Packed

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

/-- A segment's counts. -/
def sCnt (x : ℕ) : ℕ :=
  cOf (bits x 80 20) (bits x 100 20) (bits x 120 20) (bits x 140 20) (bits x 160 20) (bits x 180 20)

/-- Where a segment leaving to a join goes: `t + 1` for a jump to `t` or a fall into `t`, `0` else. -/
def sJoin (x : ℕ) : ℕ :=
  natSeq (sExit x) fun k ↦
  bif Nat.beq k Local.exGoto then Nat.add (sTgt x) 1 else bif Nat.beq k Local.exFall then Nat.add (sStop x) 1 else 0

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

/-- What the walk reads beside the certificate: `Plumb.pmax`, the arms counted apart
(`Data.cplArms`: selector value, each arm's caps), and whether the function is `main`. -/
structure SX where
  D : CD
  pmax : ℕ
  acs : List (ℕ × List (List ℕ))
  main : Bool

/-- `k b`, `b` evaluated first. -/
def boolSeq {β : Sort _} (b : Bool) (k : Bool → β) : β := Bool.rec (k false) (k true) b

/-- `k l`, `l` evaluated to its first constructor. -/
def listSeq' {α : Type} {β : Sort _} (l : List α) (k : List α → β) : β :=
  List.rec (motive := fun _ ↦ β) (k []) (fun h t _ ↦ k (h :: t)) l

/-- A state, its fields evaluated first: a state built from the last one's fields would otherwise
hold a chain of projections back to the walk's start. -/
noncomputable def skMk (si c ci : ℕ) (ch dead : Bool) (stk : List Pend) (B nb : ℕ) (es : List ℕ) (uq : ℕ) :
    Option SkSt :=
  natSeq si fun si ↦ natSeq c fun c ↦ natSeq ci fun ci ↦ natSeq B fun B ↦ natSeq nb fun nb ↦ natSeq uq fun uq ↦
  boolSeq ch fun ch ↦ boolSeq dead fun dead ↦ listSeq' stk fun stk ↦ listSeq' es fun es ↦
  some ⟨si, c, ci, ch, dead, stk, B, nb, es, uq⟩

/-- Bit `n` of `s`. -/
def bitK (s n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s n) 1) 1

/-- `s` with bit `n` set. -/
def setK (s n : ℕ) : ℕ := Nat.lor s (Nat.shiftLeft 1 n)

/-- A body returns only at its end (`B2C.lastOkC`). -/
def lastOkS : List Stmt → Bool
  | [] => false
  | [.ret _] => true
  | s :: ss => Stmt.noRet s && lastOkS ss

/-- **An arm ends**, its current segment's record `x` (`own`: its block the arm's or inside it): its current segment leaves to the join (or the chained table), the arm's
counts within its cap, then the next arm starts at the next segment from the branch's counts, or
the walk goes on at the join's segment. A current segment of a block outside the arm's is the
join's already (the arm ended in a call returning there): the arm adds nothing and the cursor
stays. -/
noncomputable def closeArmB (X : SX) (st : SkSt) (p : Pend) (ps : List Pend) (x : ℕ) (own : Bool) : Option SkSt :=
  Local.bindO (bif own then cAdd st.c (sCnt x) else some st.c) fun ca ↦
  natSeq (bif own then (bif Nat.beq (sExit x) Local.exTbl then 0 else sJoin x) else Nat.add (sStart x) 1) fun J ↦
  let ch := own && Nat.beq (sExit x) Local.exTbl
  bif (ch || !Nat.beq J 0) && (Nat.beq p.k 0 || p.ch == ch) && (Nat.beq p.J 0 || Nat.beq p.J J) &&
      (!p.cnt || cLe ca (cOfL (p.caps.headD []))) then
    natSeq (cMax p.cm ca) fun cm ↦
    natSeq (Nat.lor p.um st.uq) fun um ↦
    natSeq (bif own then Nat.add st.si 1 else st.si) fun si ↦
    bif Nat.beq p.left 0 then
      (bif ch then skMk si (bif p.cnt then p.cj else cm) st.ci true false ps p.par st.nb st.es um
       else natSeq (segR X.D si) fun y ↦
         bif Nat.beq (Nat.add (sStart y) 1) J then skMk si (bif p.cnt then p.cj else cm) st.ci false false ps p.par st.nb st.es um
         else none)
    else
      List.rec (motive := fun _ ↦ Option SkSt) none
        (fun e' es' _ ↦
          natSeq (segR X.D si) fun y ↦
          bif Nat.beq p.t 0 || Nat.beq (Nat.add (sStart y) 1) p.t then
            skMk si (bif p.cnt then 0 else p.c0) st.ci false false
              (⟨e', Nat.sub p.left 1, p.c0, p.cj, cm, J, p.t, p.caps.tail, p.cnt, ch, Nat.add p.k 1, p.par, p.u0, um⟩ :: ps) st.nb
              (Nat.add st.nb 1) es' p.u0
          else none)
        st.es
  else none

/-- `closeArmB` at the current segment, whether its block is the arm's (or inside it) decided first. -/
noncomputable def closeArm (X : SX) (st : SkSt) (p : Pend) (ps : List Pend) : Option SkSt :=
  natSeq (segR X.D st.si) fun x ↦
  Bool.rec (motive := fun _ ↦ Option SkSt) (closeArmB X st p ps x false) (closeArmB X st p ps x true)
    (anc X.D st.B (sBlk x))

/-- Every arm ending at or before position `q` ends (`n` arms at most). -/
noncomputable def closeTo (X : SX) (q : ℕ) : ℕ → SkSt → Option SkSt :=
  Nat.rec (motive := fun _ ↦ SkSt → Option SkSt) (fun st ↦ some st)
    (fun _ r st ↦ List.rec (motive := fun _ ↦ Option SkSt) (some st)
      (fun p ps _ ↦ bif Nat.ble p.e q then Local.bindO (closeArm X st p ps) r else some st) st.stk)

/-- The current segment ends in exit `k` at the anchor of control statement `ci` (of kind `kd`):
its record, and the control statement's. -/
noncomputable def exitAt (X : SX) (st : SkSt) (k kd : ℕ) : Option (ℕ × ℕ) :=
  natSeq (segR X.D st.si) fun x ↦
  natSeq (gv Local.ctlW X.D.T.ctls st.ci) fun r ↦
  bif Nat.beq (sExit x) k && Nat.beq (cKind r) kd && Nat.beq (bits r 20 20) (sStop x) && !st.ch && !st.dead then
    some (x, r) else none

/-- A branch's `n + 1` arms open from counts `c0`, the first at segment `si`, its end the next of
`es`. -/
noncomputable def openArms (st : SkSt) (si c0 t n : ℕ) (key : Option (List (List ℕ))) : Option SkSt :=
  List.rec (motive := fun _ ↦ Option SkSt) none
    (fun e es _ ↦ Option.rec (motive := fun _ ↦ Option SkSt)
      (skMk si c0 (Nat.add st.ci 1) false false (⟨e, n, c0, c0, 0, 0, t, [], false, false, 0, st.B, st.uq, 0⟩ :: st.stk)
        st.nb (Nat.add st.nb 1) es st.uq)
      (fun caps ↦ skMk si 0 (Nat.add st.ci 1) false false (⟨e, n, 0, c0, 0, 0, t, caps, true, false, 0, st.B, st.uq, 0⟩ :: st.stk)
        st.nb (Nat.add st.nb 1) es st.uq)
      key) st.es

/-- The arms' caps of the `match` on value `v`, if counted apart. -/
def armKey (acs : List (ℕ × List (List ℕ))) (v : V) : Option (List (List ℕ)) :=
  (acs.find? fun a ↦ Nat.beq a.1 v.idx).map Prod.snd

/-- **One statement**, after the arms ended before it. -/
noncomputable def skStep (X : SX) (st : SkSt) (s : Stmt) : Option SkSt :=
  match s with
  | .atom _ => some st
  | .ite _ _ _ =>
    Local.bindO (exitAt X st Local.exBr ctlIte) fun (x, _) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c0 ↦
    natSeq (Nat.add st.si 1) fun si ↦
    natSeq (segR X.D si) fun y ↦
    bif Nat.beq (sStart y) (Nat.add (sStop x) 1) then
      openArms st si c0 (Nat.add (sTgt x) 1) 1 none
    else none
  | .match_ v arms =>
    bif st.ch then
      Local.bindO (openArms st st.si st.c 0 (Nat.sub arms.length 1) (armKey X.acs v)) fun st' ↦
      natSeq (gv Local.ctlW X.D.T.ctls st.ci) fun r ↦
      bif Nat.beq (cKind r) ctlChained then some st' else none
    else
      Local.bindO (exitAt X st Local.exTbl ctlMatch) fun (x, _) ↦
      Local.bindO (cAdd st.c (sCnt x)) fun c0 ↦
      openArms st (Nat.add st.si 1) c0 0 (Nat.sub arms.length 1) (armKey X.acs v)
  | .call .. =>
    Local.bindO (exitAt X st Local.exCall ctlCall) fun (x, r) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c ↦
    natSeq (Nat.add st.si 1) fun si ↦
    natSeq (segR X.D si) fun y ↦
    bif Nat.beq (sStart y) (Nat.add (sStop x) 1) && !bitK st.uq (cQ r) then
      skMk si c (Nat.add st.ci 1) false false st.stk st.B st.nb st.es (setK st.uq (cQ r)) else none
  | .dispatch .. =>
    Local.bindO (exitAt X st Local.exTCall ctlDispatch) fun (x, r) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c ↦
    natSeq (Nat.add st.si 1) fun si ↦
    natSeq (segR X.D si) fun y ↦
    bif Nat.beq (sStart y) (Nat.add (sStop x) 1) && !bitK st.uq (cQ r) && !bitK st.uq (cTgt r) &&
        !Nat.beq (cQ r) (cTgt r) then
      skMk si c (Nat.add st.ci 1) false false st.stk st.B st.nb st.es (setK (setK st.uq (cQ r)) (cTgt r)) else none
  | .callIf .. =>
    natSeq (gv Local.ctlW X.D.T.ctls st.ci) fun r ↦
    bif Nat.beq (cKind r) ctlTail then
      Local.bindO (exitAt X st Local.exTail ctlTail) fun (x, _) ↦
      Local.bindO (cAdd st.c (sCnt x)) fun c ↦
      bif cLe c X.pmax then skMk (Nat.add st.si 1) c (Nat.add st.ci 1) false false st.stk st.B st.nb st.es st.uq else none
    else
      -- the call taken, or not: the code after the branch leaves to the return point
      Local.bindO (exitAt X st Local.exCall ctlCallIf) fun (x, r) ↦
      Local.bindO (cAdd st.c (sCnt x)) fun c1 ↦
      natSeq (segR X.D (Nat.add st.si 1)) fun y ↦
      Local.bindO (cAdd c1 (sCnt y)) fun c2 ↦
      natSeq (Nat.add st.si 2) fun si ↦
      natSeq (segR X.D si) fun w ↦
      bif Nat.beq (sStart y) (Nat.add (sStop x) 1) && Nat.beq (sJoin y) (Nat.add (cR r) 1) &&
          Nat.beq (sStart w) (cR r) && !bitK st.uq (cQ r) then
        skMk si c2 (Nat.add st.ci 1) false false st.stk st.B st.nb st.es (setK st.uq (cQ r))
      else none
  | .ret _ =>
    Local.bindO (exitAt X st (bif X.main then Local.exFinal else Local.exRet) ctlRet) fun (x, _) ↦
    Local.bindO (cAdd st.c (sCnt x)) fun c ↦
    bif cLe c X.pmax then skMk st.si c (Nat.add st.ci 1) false true st.stk st.B st.nb st.es st.uq else none

/-- The step `Local.foldL` takes. -/
noncomputable def skFold (X : SX) (n : ℕ) (st : SkSt) (q : ℕ) (s : Stmt) (_ : Local.Ctx) : Option SkSt :=
  Local.bindO (closeTo X q n st) fun st ↦ skStep X st s

/-- **The skeleton's check of a body** of `n` positions, its arms' ends `ends` in pre-order
(`Local.foldL`): the walk ends after the return with every arm closed and every segment
read. -/
noncomputable def skelOk (X : SX) (body : List Stmt) (ends : List ℕ) : Bool :=
  natSeq (Local.sizeL body) fun n ↦
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Option.rec (motive := fun _ ↦ Bool) false (fun st ↦ st.dead && st.stk.isEmpty && r.2.2.isEmpty && st.es.isEmpty &&
        Nat.beq (Nat.add st.si 1) X.D.T.nseg)
      (closeTo X n n r.2.1))
    (Local.foldL (skFold X n) body ⟨n, 0, 0⟩ 0 ⟨0, 0, 0, false, false, [], 0, 1, ends, 0⟩ ends)

/-- **The skeleton over top-level statements `ss`** of a body of `n` positions, from position `p`
and the state `(si, c, ci, ch, nb)` with no arm open and the arms' ends `es` (at the top level, the
current block is the body): every arm closed at the end, `out` the state and the ends left, `uq` the set-up site cells. A
large body is checked in such pieces, each ending in the next one's start. -/
noncomputable def skelPart (X : SX) (n : ℕ) (ss : List Stmt) (p si c ci : ℕ) (ch : Bool) (nb : ℕ) (es : List ℕ) (uq : ℕ)
    (out : SkSt → List ℕ → Bool) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false
    (fun r ↦ Option.rec (motive := fun _ ↦ Bool) false (fun st ↦ out st r.2.2) (closeTo X r.1 n r.2.1))
    (Local.foldL (skFold X n) ss ⟨n, 0, 0⟩ p ⟨si, c, ci, ch, false, [], 0, nb, es, uq⟩ es)

/-- A piece's end: the next piece's start. -/
def partEnd (si c ci : ℕ) (ch : Bool) (nb ne uq : ℕ) (st : SkSt) (rest : List ℕ) : Bool :=
  !st.dead && st.stk.isEmpty && Nat.beq st.si si && Nat.beq st.c c && Nat.beq st.ci ci && st.ch == ch &&
    Nat.beq st.nb nb && Nat.beq st.es.length ne && Nat.beq rest.length ne && Nat.beq st.uq uq

/-- The last piece's end: after the return, every arm and segment read. -/
def lastEnd (nseg : ℕ) (st : SkSt) (rest : List ℕ) : Bool :=
  st.dead && st.stk.isEmpty && rest.isEmpty && st.es.isEmpty && Nat.beq (Nat.add st.si 1) nseg

end
end LeanVM.Guest.B2C.Cplc
