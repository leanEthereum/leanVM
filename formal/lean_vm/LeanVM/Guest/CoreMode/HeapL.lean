/-
  LeanVM.Guest.CoreMode.HeapL

  The heap check with calls and loops as local checks: each statement against the rows of the pass's state it cites,
  from a certified log of rows, each live over an interval of positions.
-/

module

public import LeanVM.Guest.CoreMode.HeapC

/-!
# The heap check over a log of rows

`heapOkC` (`HeapC.lean`) threads the pass's state (`CSt`) through the body: every statement rebuilds it, every join
compares its arms', every witness rebuilds its facts from all of it. `heapOkL` checks the same certificate (`HCert`,
its witnesses unchanged) without that state. Every entry the pass would hold (a write event, a run, a pointer fact or
run, a stored word, a value's monomial, a sum, a load's source, a kept equation, a run at a word, a dispatch's
guarantees under its selector) is a **row** (`HL.Row`) of a log the generator writes (`scripts/core-mode/heapl.py`),
with the positions `[lo, hi)` where it is live and the start of the block whose statement certified it.

**Positions** are `Guest/Local/Pos.lean`'s: pre-order, a statement then its blocks' statements, so a block starting at
`q` ends at `q + sizeL ss`, an `ite` at `p` has its zero branch from `p + 1` to `ez`, its other branch from `ez` to
`en`, and the next statement at `en`; a `match`'s arms one after the other. The record of a branching statement states
its arms' ends (`Rec.br`), which the walk checks: a block falling through ends exactly there, one that returns
(`endsRet`) at a `ret` before it.

**Rows** are certified once, in walk order (rows `0, 1, …`): the entry state's (`LCert.init` of them, each an entry of
`initC`'s state, live over the body); each statement's (`Rec.st`'s count), each an entry of the state the statement's
own check computes, live from the next position to its block's end; an `ite`'s, entries of its zero branch's state
(the guard's equation, `zeroEq`), live over that branch; and after a branching statement its joins: a write event, a
run, a pointer fact or run that each arm falling through certified at its own top level, live from the next position
to the end. A row live at a position was certified by a statement or join a path through that position ran: the later
statements of its block and their blocks are reached only through it.

**A statement's check.** The rows it cites, each certified before it and live at its position, put into an empty state
(`HL.view`) with the pass's serials there; `heapOkC`'s own check of the statement on that state (`atomC`, `callC`,
`callIfC`, `dispC`, `retC`: the same functions, the same witnesses); then its rows, each an entry of the state that
check returns (`HL.emit`). An atom reading no cell (`noRead`) may be passed over (`Rec.skip`). The pass's serials run
on as `heapOkC`'s do (an arm's from the previous arm's), so the witnesses are read at the serials they name.

The soundness (`HeapLSound.lean`, `heapOkL_spec`): every row live at a position a path reaches holds there, so each
view is a valid state (`StOk`), and `heapOkC`'s step lemmas (`HeapCStmt.lean`) apply to it as to the whole state.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (Trie PowTree)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

namespace HL

/-! ## Rows and records -/

/-- **An entry of the pass's state**, at its key: a write event or a pointer fact at a point serial, a run or a
pointer run at a run serial, a stored word at a point serial, a value's monomial, sum or source at its number, a kept
equation, a run at a word, a dispatch's guarantees under its selector. -/
inductive Ent where
  | sc (n : ℕ) (c : CCell)
  | rs (r : ℕ) (R : PRun)
  | pf (n : ℕ) (p : CCell × List ℕ)
  | pr (r : ℕ) (p : PRun × List ℕ)
  | sv (n : ℕ) (p : CCell × CCell)
  | env (k : ℕ) (c : CCell)
  | ad (k : ℕ) (p : CCell × CCell)
  | src (k : ℕ) (c : CCell)
  | eq (p : CCell × CCell)
  | dq (p : CCell × PRun)
  | cd (e : CdE)

/-- **A row**: an entry, live at the positions `[lo, hi)`, certified at the top level of the block starting at `b`. -/
structure Row where
  ent : Ent
  lo : ℕ
  hi : ℕ
  b : ℕ

/-- **A statement's record**: `skip n`, the next `n` atoms passed over; `st cites m path`, the rows a statement cites,
the number it certifies, and whether its check reads its branch conditions (`CX.path`, else none); `br cites m ends joins`, a branching statement's: an `ite`'s rows of its zero branch, its
arms' ends, and for each of its join rows its source in each arm that falls through. -/
inductive Rec where
  | skip (n : ℕ)
  | st (cites : List ℕ) (m : ℕ) (path : Bool)
  | br (cites : List ℕ) (m : ℕ) (ends : List ℕ) (joins : List (List ℕ))

/-- **The local certificate**: the log of rows, the entry state's count, the body's end, the records in walk order,
and the rows a loop helper's tail cites. -/
structure LCert where
  log : Trie Row
  init : ℕ
  exit : ℕ
  recs : List Rec
  tail : List ℕ := []

/-- **The walk's counters**: the position, the rows certified, the pass's serials. -/
structure K where
  p : ℕ
  r : ℕ
  n : ℕ
  nr : ℕ
  nc : ℕ
  nt : ℕ

/-- The empty state at the counters' serials. -/
def K.st (k : K) : CSt := ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, k.n, k.nr, k.nc, k.nt, [], [], []⟩

/-- The counters at position `p`, rows `r`, the serials of `k`. -/
def K.at (k : K) (p r : ℕ) : K := ⟨p, r, k.n, k.nr, k.nc, k.nt⟩

/-- The site with its branch conditions (`path`) or none. -/
def site (X : CX) (path : Bool) : CX :=
  bif path then X else ⟨X.pows, X.R, X.pre, X.C, X.T, X.res, X.dv, X.hv, X.ga, X.sigOf, X.sig, X.params, [], X.eqk,
    X.fas, X.ders⟩

/-! ## Views -/

/-- An entry put into a state. -/
noncomputable def Ent.put : Ent → CSt → CSt
  | .sc n c, V => { V with sc := setF c Exec.indexDepth V.sc n }
  | .rs r R, V => { V with rs := setF R Exec.indexDepth V.rs r }
  | .pf n p, V => { V with pf := setF p Exec.indexDepth V.pf n }
  | .pr r p, V => { V with pr := setF p Exec.indexDepth V.pr r }
  | .sv n p, V => { V with sv := setF p Exec.indexDepth V.sv n }
  | .env k c, V => { V with env := setF c Exec.indexDepth V.env k }
  | .ad k p, V => { V with ad := setF p Exec.indexDepth V.ad k }
  | .src k c, V => { V with src := setF c Exec.indexDepth V.src k }
  | .eq p, V => { V with eqs := V.eqs ++ [p] }
  | .dq p, V => { V with dq := V.dq ++ [p] }
  | .cd e, V => { V with cd := V.cd ++ [e] }

/-- Row `s` certified (below `k.r`) and live at `k.p`. -/
def Row.live (w : Row) (s : ℕ) (k : K) : Bool := Nat.blt s k.r && Nat.ble w.lo k.p && Nat.blt k.p w.hi

/-- **The view of the rows `cs`** at the counters `k`: each certified and live there, put into `V`. -/
noncomputable def view (L : LCert) (k : K) : List ℕ → CSt → Option CSt
  | [], V => some V
  | s :: ss, V => match getF L.log s with
    | some w => bif w.live s k then view L k ss (w.ent.put V) else none
    | none => none

/-! ## Rows certified -/

/-- Two pairs of cells equal. -/
def pairBeq (p q : CCell × CCell) : Bool := p.1.beq q.1 && p.2.beq q.2

/-- A cell and a run equal to another. -/
def dqBeq (p q : CCell × PRun) : Bool := p.1.beq q.1 && p.2.beq q.2

/-- An entry of a state. -/
noncomputable def Ent.inSt : Ent → CSt → Bool
  | .sc n c, V => match getF V.sc n with
    | some c' => c'.beq c
    | none => false
  | .rs r R, V => match getF V.rs r with
    | some R' => R'.beq R
    | none => false
  | .pf n p, V => match getF V.pf n with
    | some p' => pfBeq p' p
    | none => false
  | .pr r p, V => match getF V.pr r with
    | some p' => prBeq p' p
    | none => false
  | .sv n p, V => match getF V.sv n with
    | some p' => pairBeq p' p
    | none => false
  | .env k c, V => match getF V.env k with
    | some c' => c'.beq c
    | none => false
  | .ad k p, V => match getF V.ad k with
    | some p' => pairBeq p' p
    | none => false
  | .src k c, V => match getF V.src k with
    | some c' => c'.beq c
    | none => false
  | .eq p, V => V.eqs.any (pairBeq · p)
  | .dq p, V => V.dq.any (dqBeq · p)
  | .cd e, V => V.cd.any (CdE.beq · e)

/-- **Rows `r` to `r + m - 1`**: each an entry of `V`, live from `lo` to `hi`, certified in the block starting at `b`. -/
noncomputable def emit (L : LCert) (lo hi b r : ℕ) (V : CSt) : ℕ → Bool
  | 0 => true
  | m + 1 => emit L lo hi b r V m && match getF L.log (r + m) with
    | some w => Nat.beq w.lo lo && Nat.beq w.hi hi && Nat.beq w.b b && w.ent.inSt V
    | none => false

/-- Two entries a join may merge, the same but for their keys: write events, runs, pointer facts and runs. -/
def Ent.same : Ent → Ent → Bool
  | .sc _ c, .sc _ c' => c.beq c'
  | .rs _ R, .rs _ R' => R.beq R'
  | .pf _ p, .pf _ p' => pfBeq p p'
  | .pr _ p, .pr _ p' => prBeq p p'
  | _, _ => false

/-- An arm of a branch, for its joins: whether it returns, its start and end, the rows certified before and after
it. -/
structure Arm where
  ret : Bool
  a : ℕ
  e : ℕ
  r0 : ℕ
  r1 : ℕ

/-- **A join row's sources**: for each arm falling through, a row certified in it at its top level (between its rows
before and after, its block's start, its end), the same entry. -/
noncomputable def srcs (L : LCert) (x : Ent) : List Arm → List ℕ → Bool
  | [], [] => true
  | A :: as, ss => bif A.ret then srcs L x as ss else match ss with
    | s :: ss => (match getF L.log s with
        | some w => Nat.ble A.r0 s && Nat.blt s A.r1 && Nat.beq w.b A.a && Nat.beq w.hi A.e && w.ent.same x
        | none => false) && srcs L x as ss
    | [] => false
  | [], _ :: _ => false

/-- **The join rows from `r`**: each live from `lo` to `hi`, certified in the block starting at `b`, with its sources
in the arms. The rows certified. -/
noncomputable def join (L : LCert) (lo hi b : ℕ) (as : List Arm) : ℕ → List (List ℕ) → Option ℕ
  | r, [] => some r
  | r, ss :: js => match getF L.log r with
    | some w => bif Nat.beq w.lo lo && Nat.beq w.hi hi && Nat.beq w.b b && srcs L w.ent as ss then
        join L lo hi b as (r + 1) js else none
    | none => none

/-- An atom reading no cell: not a `load` the reads name, not a `log2Ceil` of heap bits. -/
noncomputable def noRead (X : CX) : Atom → Bool
  | .load d p off => !(readWitT X.R d p off).isSome
  | .hint h => !heapRead h
  | _ => true

/-- A block's end at `e`: exactly there if it falls through, before it at a `ret` if it returns. -/
def endOk (ss : List Stmt) (p e : ℕ) : Bool := bif endsRet ss then Nat.blt p e else Nat.beq p e

/-- The records after passing over one atom of `skip (j + 1)`. -/
def skipRest (j : ℕ) (rs : List Rec) : List Rec :=
  match j with
  | 0 => rs
  | j + 1 => .skip (j + 1) :: rs

/-! ## The walk -/

/-- A statement's own check on its view, then its rows `m` (live to the block's end `e`, its start `b`): the counters
after it. -/
noncomputable def step (L : LCert) (e b : ℕ) (k : K) (m : ℕ) : Option CSt → Option K
  | some V' => bif emit L (k.p + 1) e b k.r V' m then some ⟨k.p + 1, k.r + m, V'.n, V'.nr, V'.nc, V'.nt⟩ else none
  | none => none

mutual
/-- **The walk over a block** starting at `b`, to its end `e`: the counters at its end (or at its `ret`) and the
records left. -/
noncomputable def walk (L : LCert) (X : CX) (e b : ℕ) : List Stmt → K → List Rec → Option (K × List Rec)
  | [], k, rs => some (k, rs)
  | .atom a :: ss, k, .skip (j + 1) :: rs =>
    bif noRead X a then walk L X e b ss (k.at (k.p + 1) k.r) (skipRest j rs) else none
  | .atom a :: ss, k, .st cs m q :: rs => match view L k cs k.st with
    | some V => match step L e b k m (atomC (site X q) V a) with
      | some k' => walk L X e b ss k' rs
      | none => none
    | none => none
  | .call g args rets :: ss, k, .st cs m q :: rs => match view L k cs k.st with
    | some V => match step L e b k m (callC (site X q) V g args rets) with
      | some k' => walk L X e b ss k' rs
      | none => none
    | none => none
  | .callIf c g args :: ss, k, .st cs m q :: rs => match view L k cs k.st with
    | some V => match step L e b k m (callIfC (site X q) V c g args) with
      | some k' => walk L X e b ss k' rs
      | none => none
    | none => none
  | .dispatch v fs args rets :: ss, k, .st cs m q :: rs => match view L k cs k.st with
    | some V => match step L e b k m (dispC (site X q) V v fs args rets) with
      | some k' => walk L X e b ss k' rs
      | none => none
    | none => none
  | .ret vs :: _, k, .st cs _ q :: rs => match view L k cs k.st with
    | some V => bif retC (site X q) V vs then some (⟨k.p, k.r, k.n, k.nr, k.nc, k.nt + 1⟩, rs) else none
    | none => none
  | .ite c z n :: ss, k, .br cs m [ez, en] js :: rs => match view L k cs k.st with
    | some V => bif emit L (k.p + 1) ez (k.p + 1) k.r (zeroEq V c) m then
        (match walk L (X.ext (czero c)) ez (k.p + 1) z (k.at (k.p + 1) (k.r + m)) rs with
        | some (kz, rs1) => bif endOk z kz.p ez then
            (match walk L (X.ext (cnz c)) en ez n (kz.at ez kz.r) rs1 with
            | some (kn, rs2) => bif endOk n kn.p en then
                (match join L en e b [⟨endsRet z, k.p + 1, ez, k.r + m, kz.r⟩, ⟨endsRet n, ez, en, kz.r, kn.r⟩]
                    kn.r js with
                | some r' => walk L X e b ss (kn.at en r') rs2
                | none => none)
              else none
            | none => none)
          else none
        | none => none)
      else none
    | none => none
  | .match_ v arms :: ss, k, .br _ _ ends js :: rs =>
    match walkArms L X v 0 arms ends (k.at (k.p + 1) k.r) rs with
    | some (as, kl, rs1) => match join L kl.p e b as kl.r js with
      | some r' => walk L X e b ss (kl.at kl.p r') rs1
      | none => none
    | none => none
  | _, _, _ => none

/-- **The walk over a `match`'s arms** on `v`, arm `j` under `v = g^j`, from position `k.p`, each to its end: the arms
(`Arm`), the counters past the last one, the records left. -/
noncomputable def walkArms (L : LCert) (X : CX) (v : V) :
    ℕ → List (List Stmt) → List ℕ → K → List Rec → Option (List Arm × K × List Rec)
  | _, [], [], k, rs => some ([], k, rs)
  | j, a :: as, e :: es, k, rs => match walk L (X.ext (carm v j)) e k.p a k rs with
    | some (ka, rs1) => bif endOk a ka.p e then
        (match walkArms L X v (j + 1) as es (ka.at e ka.r) rs1 with
        | some (bs, kl, rs2) => some (⟨endsRet a, k.p, e, k.r, ka.r⟩ :: bs, kl, rs2)
        | none => none)
      else none
    | none => none
  | _, _, _, _, _ => none
end

/-- **The pass over a body by its rows**, from the entry state `st0`: the entry state's rows, each an entry of `st0`
live over the body; the walk from position `0` (the body's end `L.exit`); the view of the rows the tail cites where
the walk stops. -/
noncomputable def pass (L : LCert) (X : CX) (ss : List Stmt) (st0 : CSt) : Option CSt :=
  bif emit L 0 L.exit 0 0 st0 L.init then
    (match walk L X L.exit 0 ss ⟨0, L.init, st0.n, st0.nr, st0.nc, st0.nt⟩ L.recs with
    | some (k, _) => bif Nat.ble k.p L.exit then view L k L.tail k.st else none
    | none => none)
  else none

/-! ## The check -/

/-- **A loop helper by its rows** (`loopC`, the pass by `HL.pass`). -/
noncomputable def loop (L : LCert) (X : CX) (f : Fn) (ei : CIdx) (st0 : CSt) : Bool :=
  match endOf ei, f.body.reverse with
  | some endc, .ret [] :: .callIf c g args :: _ => match loopShape f endc with
    | some pre => match pass L X pre st0 with
      | some st1 => match callIfC X st1 c g args with
        | some st2 => tailC X st2 args ei
        | none => false
      | none => false
    | none => false
  | _, _ => false

/-- **The heap check by its rows, one certificate** (`heapOkC1`, the pass by `HL.pass`). -/
noncomputable def ok1 (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) (L : LCert) : Bool :=
  paramsN f.params 0 && preOver f.params.length H.sig.pre &&
    H.sig.term.all (fun p ↦ idxOver f.params.length p.1 && idxOver f.params.length p.2) && noGhost f &&
    faOk (topAtoms f.body) (dstKeys (topAtoms f.body)) H.fas &&
    H.readT.seq fun R ↦ (trieFrom H.sig.pre 0 .nil).seq fun P ↦ (trieFrom H.calls 0 .nil).seq fun C ↦
      (trieFrom H.rets 0 .nil).seq fun T ↦ (trieFrom H.res 0 .nil).seq fun RS ↦ (keysT H.divs .nil).seq fun DV ↦
        (keysT H.hvs .nil).seq fun HV ↦ (keysT H.eqs .nil).seq fun EQ ↦
        match initC ⟨pows, R, P, C, T, RS, DV, HV, H.gargs, sigOf, H.sig, f.params, [], EQ, H.fas, H.ders⟩ with
        | some st0 => match H.sig.term with
          | [] => (pass L ⟨pows, R, P, C, T, RS, DV, HV, H.gargs, sigOf, H.sig, f.params, [], EQ, H.fas, H.ders⟩
              (bodyC H.dups f.body) st0).isSome
          | [(.val 0, ei)] => H.sig.retM.isEmpty && H.sig.postV.isEmpty && H.sig.retEq.isEmpty && H.sig.postQ.isEmpty &&
            loop L ⟨pows, R, P, C, T, RS, DV, HV, H.gargs, sigOf, H.sig, f.params, [], EQ, H.fas, H.ders⟩ f ei st0
          | _ => false
        | none => false

/-- Each arm's check by its rows (`ok1` at the function at its arm), arms from `r`. -/
noncomputable def arms (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) :
    ℕ → List HArm → List LCert → Bool
  | _, [], [] => true
  | r, a :: as, L :: Ls => ok1 pows sigOf (selF H.sel r f) (H.arm a) L && arms pows sigOf f H (r + 1) as Ls
  | _, _, _ => false

end HL

/-- **The heap check with calls and loops by its rows**: `HL.ok1`, or, the certificate split at a selector, its
shared checks (`splitOk`) and each arm's, one local certificate each. -/
noncomputable def heapOkL (pows : PowTree) (sigOf : String → HSig) (f : Fn) (H : HCert) (Ls : List HL.LCert) :
    Bool :=
  match H.arms, Ls with
  | [], [L] => HL.ok1 pows sigOf f H L
  | _ :: _, Ls => splitOk f H && HL.arms pows sigOf f H 0 H.arms Ls
  | _, _ => false

end

end LeanVM.Guest.CoreMode
