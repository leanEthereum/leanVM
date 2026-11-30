/-
  LeanVM.Guest.B2C.ShareW

  The sharing check by a walk: one pass over a core body, each value's cell claimed where a path
  first names it, or its word justified there; no certificate.
-/

module

public import LeanVM.Guest.B2C.ShareDefs
public import LeanVM.Guest.Emit.EmitK

/-!
# The sharing walk

The compiler puts several values in one frame cell; on the honest memory a cell holds one word,
so the values a path names in one cell must be equal (`ShareOk.path`). `walkL` walks a core body
in order, both blocks of every branch, with a state (`St`): the values named on every path to
here (`vn`, by number), the cells claimed on every path (`cm`) and on some path (`cy`), and what
every path to here knows of a claimed cell's word: a constant (`kc`) and the operations it is the
output of (`an`, as `(operation, input cells)`). A value named:

* named before on every path, or in a cell below `2`: nothing to check;
* in a cell no path claimed: it claims the cell;
* in a cell every path claimed: its word is justified at its atom (`just`): a `copy` or
  `assert ==` with a value of the cell named before (`eqAt`), the cell's constant (`constAt`; the
  fixed cells' from the start), or the output of an operation the cell has on the same input
  cells, the inputs named (`keyAt`);
* otherwise the check fails.

An atom files its operands' constants and operations under their cells. A branch's blocks each
start from the branch point; the join keeps the values named and the cells claimed on both, the
cells claimed on either, the branch point's constants and operations. Each occurrence also checks what `ShareOk.vals` reads (`valOk`), and a
range check's temporaries and a frame run are listed (`listedA`). `check` adds the parameters and
the function's lists (`statics`).

Written for the kernel: the walk on `Core.Stmt.rec`, the tries evaluated before each statement
(`force`), the bit sets tagged (`setT`).
-/

namespace LeanVM.Guest.B2C.ShareW

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec
open LeanVM.Guest.Check

@[expose] public section

/-! ## Operations -/

/-- Equality of lists of numbers. -/
def beqN : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && beqN as bs
  | _, _ => false

/-- `(o, cs)` is among the operations `l`. -/
def memOp (o : ℕ) (cs : List ℕ) (l : List (ℕ × List ℕ)) : Bool := l.any fun k ↦ Nat.beq k.1 o && beqN k.2 cs

/-! ## Atoms by operand -/

/-- The constant operand `i` of an atom is given, as limbs. -/
noncomputable def constAt (a : Core.Atom) (i : ℕ) : Option (ℕ × ℕ) :=
  match a with
  | .const _ x => bif Nat.beq i 0 then some (limbNat x 0, limbNat x 1) else none
  | .assertNe _ _ _ => bif Nat.beq i 2 then some (1, 0) else none
  | _ => none

/-- The value operand `i` of a `copy` or `assert ==` equals. -/
def eqAt (a : Core.Atom) (i : ℕ) : Option V :=
  match a with
  | .copy d s => bif Nat.beq i 0 then some s else bif Nat.beq i 1 then some d else none
  | .assertEq x y => bif Nat.beq i 0 then some y else bif Nat.beq i 1 then some x else none
  | _ => none

/-- The key operand `i` of an atom is the output of: a sum (`0`), a product (`1`), a load at
offset `off` (`off + 56`), a `KECCAK` output cell (`keccakOp`), of the inputs given. -/
def keyAt (a : Core.Atom) (i : ℕ) : Option (ℕ × List V) :=
  match a with
  | .add _ x y => bif Nat.beq i 0 then some (0, [x, y]) else none
  | .mul _ x y => bif Nat.beq i 0 then some (1, [x, y]) else none
  | .load _ p off => bif Nat.beq i 0 then some (off + 56, [p]) else none
  | .keccak ins outs inOdd outOdd =>
      bif Nat.ble ins.length i && Nat.blt (i - ins.length) outs.length then
        some (keccakOp (i - ins.length) inOdd outOdd, ins) else none
  | _ => none

/-- The values a statement names at its own position, in order. -/
def own : Stmt → List V
  | .atom a => a.vals
  | .ite c _ _ => [c]
  | .match_ x _ => [x]
  | .call _ args rets => args ++ rets
  | .callIf c _ args => c :: args
  | .dispatch x _ args rets => x :: (args ++ rets)
  | .ret vs => vs

/-- `v` is `V.n v.idx`. -/
def vnOk (v : V) : Bool := List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) v.path && Nat.beq v.tag 0

/-- `c` is among `l`. -/
def memN (c : ℕ) (l : List ℕ) : Bool := List.rec (motive := fun _ ↦ Bool) false (fun d _ r ↦ Nat.beq c d || r) l

/-! ## Tagged bit sets -/

/-- Bit `i` of a tagged set: bit `i + 64`, the low 64 bits a tag. The kernel hashes a literal by its
low 64 bits, so a set that grows keeps them varying (the last number set), or every version of it
would hash alike. -/
def bitT (s i : ℕ) : Bool := bitN s (Nat.add i 64)

/-- `s` with bit `i` set, tagged `i`. -/
def setT (s i : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.shiftLeft (Nat.shiftRight s 64) 64) (Nat.shiftLeft 1 (Nat.add i 64)))
    (Nat.land i 18446744073709551615)

/-! ## The walk -/

/-- What the walk reads of the function: each value's cell by number, the frame size, the next
frame's cells of a tail call's arguments, the fixed frame pointer cells and the temporaries' cells
(bit sets), the temporaries by cell, the frame runs. -/
structure Fx where
  cl : ℕ → ℕ
  fs : ℕ
  nx : List ℕ
  fpg : ℕ
  tc : ℕ
  tt : Trie ℕ
  runs : List (ℕ × ℕ)

/-- **The walk's state**: the values named on every path (by number), the cells claimed on every
path and on some path (tagged bit sets), the keys every path knows, by cell. -/
structure St where
  vn : ℕ
  cm : ℕ
  cy : ℕ
  kc : Trie (ℕ × ℕ)
  an : Trie (List (ℕ × List ℕ))

/-- The state rebuilt, its keys' trie evaluated. The bit sets are left as they are: the kernel
computes a bitwise operation on literals only, and `Nat.rec` would turn a literal into a successor. -/
def force (st : St) : St :=
  St.casesOn (motive := fun _ ↦ St) st fun vn cm cy kc an ↦ kc.seq fun kc ↦ an.seq fun an ↦ ⟨vn, cm, cy, kc, an⟩

/-- A cell a trie can key: at least `2`, within the trie's depth. -/
def keyable (c : ℕ) : Bool := Nat.ble 2 c && Nat.blt (c + 1) 1048576

/-- The operations of cell `c`. -/
noncomputable def opsOf (an : Trie (List (ℕ × List ℕ))) (c : ℕ) : List (ℕ × List ℕ) := (getF an c).getD []

/-- Cell `c`'s constant set to `y`. -/
noncomputable def setKc (kc : Trie (ℕ × ℕ)) (c : ℕ) (y : ℕ × ℕ) : Trie (ℕ × ℕ) :=
  bif keyable c then setF y indexDepth kc c else kc

/-- Operation `(o, cs)` filed under cell `c`, unless it is there. -/
noncomputable def addOp (an : Trie (List (ℕ × List ℕ))) (c o : ℕ) (cs : List ℕ) : Trie (List (ℕ × List ℕ)) :=
  bif keyable c && !memOp o cs (opsOf an c) then setF ((o, cs) :: opsOf an c) indexDepth an c else an

/-- `o`'s value, then `k`. -/
def obind {α β : Type} (o : Option α) (k : α → Option β) : Option β := Option.rec none k o

section Walk

variable (F : Fx)

/-- **An occurrence's static facts** (`ShareOk.vals`): value `u` in cell `c`, `V.n` of its number,
the cell in the frame or the next frame's, no fixed frame pointer's, a temporary's only if `u` is
that temporary. -/
noncomputable def valOk (u : V) (c : ℕ) : Bool :=
  vnOk u && (Nat.blt c F.fs || memN c F.nx) && !bitN F.fpg c && (!bitN F.tc c || listedT F.tt u c)

/-- **The justification** of value operand `i` of statement `s`, in cell `c` every path claimed. -/
noncomputable def just (st : St) (s : Stmt) (i c : ℕ) : Bool :=
  match s with
  | .atom a =>
    (match eqAt a i with
      | some w => vnOk w && bitT st.vn w.idx && Nat.beq (F.cl w.idx) c
      | none => false) ||
    (match constAt a i with
      | some y => (match getF st.kc c with
          | some y' => Nat.beq y.1 y'.1 && Nat.beq y.2 y'.2
          | none => false)
      | none => false) ||
    (match keyAt a i with
      | some (o, ins) => ins.all (fun w ↦ vnOk w && bitT st.vn w.idx && Nat.ble 2 (F.cl w.idx)) &&
          memOp o (keyCells o (ins.map fun w ↦ F.cl w.idx)) (opsOf st.an c)
      | none => false)
  | _ => false

/-- **A value named first on the path**, operand `i` of statement `s`, its cell `c`. -/
noncomputable def nameC (s : Stmt) (i : ℕ) (u : V) (st : St) (c : ℕ) : Option St :=
  bif valOk F u c then
    bif Nat.blt c 2 then some ⟨setT st.vn u.idx, st.cm, st.cy, st.kc, st.an⟩
    else bif !bitT st.cy c then some ⟨setT st.vn u.idx, setT st.cm c, setT st.cy c, st.kc, st.an⟩
    else bif bitT st.cm c && just F st s i c then some ⟨setT st.vn u.idx, st.cm, st.cy, st.kc, st.an⟩
    else none
  else none

/-- **A value named**: nothing if every path named it (its facts checked then), else `nameC`, its
cell read once. -/
noncomputable def name1 (s : Stmt) (i : ℕ) (u : V) (st : St) : Option St :=
  bif bitT st.vn u.idx then (bif vnOk u then some st else none) else natSeq (F.cl u.idx) (nameC F s i u st)

/-- The values `us` named, operands `i` on of statement `s`. -/
noncomputable def names (s : Stmt) : ℕ → List V → St → Option St
  | _, [], st => some st
  | i, u :: us, st => obind (name1 F s i u st) (names s (i + 1) us)

/-- Operand `i`'s constant or operation, `u` its value, filed. -/
noncomputable def file1 (a : Core.Atom) (i : ℕ) (u : V) (st : St) : St :=
  match constAt a i, keyAt a i with
  | some y, _ => ⟨st.vn, st.cm, st.cy, setKc st.kc (F.cl u.idx) y, st.an⟩
  | none, some (o, ins) => ⟨st.vn, st.cm, st.cy, st.kc, addOp st.an (F.cl u.idx) o (keyCells o (ins.map fun w ↦ F.cl w.idx))⟩
  | none, none => st

/-- The constants and operations of an atom's operands `i` on, filed. -/
noncomputable def fileL (a : Core.Atom) : ℕ → List V → St → St
  | _, [], st => st
  | i, u :: us, st => fileL a (i + 1) us (file1 F a i u st)

/-- A frame run's values in consecutive cells from `base`, listed. -/
noncomputable def runOk (base : ℕ) : ℕ → List V → Bool
  | _, [] => true
  | k, v :: vs => Nat.beq (F.cl v.idx) (base + k) && listed F.runs v (base + k) && runOk base (k + 1) vs

/-- A range check's temporaries and a touch's cell are listed temporaries, a frame run listed. -/
noncomputable def listedA : Core.Atom → Bool
  | .rangeCheck _ _ t1 t2 _ => listedT F.tt t1 (F.cl t1.idx) && listedT F.tt t2 (F.cl t2.idx)
  | .touch t _ => listedT F.tt t (F.cl t.idx)
  | .frameAddr _ (r :: rs) => runOk F (F.cl r.idx) 0 (r :: rs)
  | _ => true

/-- **An atom**: its values named, its temporaries and run listed, its keys filed. -/
noncomputable def sAtom (a : Core.Atom) (st : St) : Option St :=
  bif listedA F a then
    obind (names F (.atom a) 0 a.vals st) fun st ↦ some (fileL F a 0 a.vals st)
  else none

/-- **A join** of the states `a` and `b` of two blocks from the branch point `base`. -/
def join (base a b : St) : St := ⟨Nat.land a.vn b.vn, Nat.land a.cm b.cm, Nat.lor a.cy b.cy, base.kc, base.an⟩

/-- The arms' running join `acc` (`none` before the first) with an arm's state `b`. -/
def joinO (base : St) (acc : Option St) (b : St) : St := Option.rec b (fun a ↦ join base a b) acc

/-- The walk's minor premises: a statement's, a block's, and a `match`'s arms' (from the branch
point, with the running join). -/
noncomputable def walkL : List Stmt → St → Option St :=
  Core.Stmt.rec_1 (motive_1 := fun _ ↦ St → Option St) (motive_2 := fun _ ↦ St → Option St)
    (motive_3 := fun _ ↦ St → Option St → Option St)
    (fun a ↦ sAtom F a)
    (fun c z n rz rn st ↦ obind (names F (.ite c z n) 0 [c] st) fun st1 ↦
      obind (rz st1) fun a ↦ obind (rn st1) fun b ↦ some (join st1 a b))
    (fun x arms ra st ↦ obind (names F (.match_ x arms) 0 [x] st) fun st1 ↦ ra st1 none)
    (fun f args rets ↦ names F (.call f args rets) 0 (args ++ rets))
    (fun c f args ↦ names F (.callIf c f args) 0 (c :: args))
    (fun x fs args rets ↦ names F (.dispatch x fs args rets) 0 (x :: (args ++ rets)))
    (fun vs ↦ names F (.ret vs) 0 vs)
    (fun st ↦ some st)
    (fun _ _ rs rss st ↦ obind (rs (force st)) rss)
    (fun base acc ↦ some (Option.rec base (fun a ↦ a) acc))
    (fun _ _ ra ras base acc ↦ obind (ra base) fun b ↦ ras base (some (joinO base acc b)))

/-- A statement's walk. -/
noncomputable def walkS : Stmt → St → Option St :=
  Core.Stmt.rec (motive_1 := fun _ ↦ St → Option St) (motive_2 := fun _ ↦ St → Option St)
    (motive_3 := fun _ ↦ St → Option St → Option St)
    (fun a ↦ sAtom F a)
    (fun c z n rz rn st ↦ obind (names F (.ite c z n) 0 [c] st) fun st1 ↦
      obind (rz st1) fun a ↦ obind (rn st1) fun b ↦ some (join st1 a b))
    (fun x arms ra st ↦ obind (names F (.match_ x arms) 0 [x] st) fun st1 ↦ ra st1 none)
    (fun f args rets ↦ names F (.call f args rets) 0 (args ++ rets))
    (fun c f args ↦ names F (.callIf c f args) 0 (c :: args))
    (fun x fs args rets ↦ names F (.dispatch x fs args rets) 0 (x :: (args ++ rets)))
    (fun vs ↦ names F (.ret vs) 0 vs)
    (fun st ↦ some st)
    (fun _ _ rs rss st ↦ obind (rs (force st)) rss)
    (fun base acc ↦ some (Option.rec base (fun a ↦ a) acc))
    (fun _ _ ra ras base acc ↦ obind (ra base) fun b ↦ ras base (some (joinO base acc b)))

/-- A `match`'s arms' walk, from the branch point `base`, `acc` the join so far. -/
noncomputable def walkA : List (List Stmt) → St → Option St → Option St :=
  Core.Stmt.rec_2 (motive_1 := fun _ ↦ St → Option St) (motive_2 := fun _ ↦ St → Option St)
    (motive_3 := fun _ ↦ St → Option St → Option St)
    (fun a ↦ sAtom F a)
    (fun c z n rz rn st ↦ obind (names F (.ite c z n) 0 [c] st) fun st1 ↦
      obind (rz st1) fun a ↦ obind (rn st1) fun b ↦ some (join st1 a b))
    (fun x arms ra st ↦ obind (names F (.match_ x arms) 0 [x] st) fun st1 ↦ ra st1 none)
    (fun f args rets ↦ names F (.call f args rets) 0 (args ++ rets))
    (fun c f args ↦ names F (.callIf c f args) 0 (c :: args))
    (fun x fs args rets ↦ names F (.dispatch x fs args rets) 0 (x :: (args ++ rets)))
    (fun vs ↦ names F (.ret vs) 0 vs)
    (fun st ↦ some st)
    (fun _ _ rs rss st ↦ obind (rs (force st)) rss)
    (fun base acc ↦ some (Option.rec base (fun a ↦ a) acc))
    (fun _ _ ra ras base acc ↦ obind (ra base) fun b ↦ ras base (some (joinO base acc b)))

end Walk

/-! ## The check -/

/-- A fixed cell claimed at the start with its constant (a frame pointer cell holds no value). -/
noncomputable def initStep (st : St) (q : ℕ × PC) : St :=
  match q.2 with
  | .k a b => ⟨st.vn, setT st.cm q.1, setT st.cy q.1, setKc st.kc q.1 (a, b), st.an⟩
  | .fpg _ => st

/-- The walk's start: the fixed cells claimed, each with its constant. -/
noncomputable def init (P : Plumb) : St := P.stat.foldl initStep ⟨0, 0, 0, .nil, .nil⟩

/-- What the walk reads of function `cf` with certificate cells `locs`, completeness data `P` and
frame size `fs`, its cells read through `cl`. -/
noncomputable def fx (cf : Core.Fn) (P : Plumb) (fs : ℕ) (cl : ℕ → ℕ) : Fx :=
  ⟨cl, fs, (tailArgsL cf).zipIdx.filterMap (fun p ↦
      bif Nat.beq (cl p.1.idx) (fs + (2 + p.2)) then some (fs + (2 + p.2)) else none),
    fpgCells P, tmpCells P, byCell P.tmps, P.runs⟩

/-- **The function's lists**: the cells' trie deep enough, the fixed cells, temporaries, runs, call
sites and table targets as `listsOk` and `apartOkL` check them, no value in a call site's or a table
target's cell, and in `main` every value's cell below `mc`. -/
noncomputable def statics (C : Cert) (P : Plumb) (fs : ℕ) (main : Bool) (mc : ℕ) : Bool :=
  Nat.blt (Core.flatR C.cells).length 1048576 && listsOk P fs && apartOkL C P main mc &&
    natSeq (bitsOf (siteCells P ++ P.arms.map fun a ↦ a.2.1)) (fun sa ↦
      Core.flatR C.cells |>.all fun c ↦ !bitN sa c && (bif main then Nat.blt c mc else true))

/-- **The sharing check** of core IR `cf` with certificate `C`, completeness data `P`, frame size
`fs`, whether it is `main`, and `main`'s bound on its cells `mc`: its lists, its parameters in the
frame, and the walk of its parameters and body. -/
noncomputable def check (cf : Core.Fn) (C : Cert) (P : Plumb) (fs : ℕ) (main : Bool) (mc : ℕ) : Bool :=
  statics C P fs main mc &&
    (fun t : Trie ℕ ↦ (fun cl : ℕ → ℕ ↦ cf.params.all (fun v ↦ Nat.blt (cl v.idx) fs) &&
      (obind (names (fx cf P fs cl) (.ret cf.params) 0 cf.params (init P))
        (walkL (fx cf P fs cl) cf.body)).isSome) (fun i ↦ (getF t i).getD 0)) (Emit.mkT indexDepth (Core.flatR C.cells))

end
end LeanVM.Guest.B2C.ShareW
