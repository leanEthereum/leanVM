module

public import LeanVM.Guest.CoreMode.Frame
public import LeanVM.Guest.Check
public import LeanVM.Guest.Bridge.AlignDefs
import Mathlib.Util.CompileInductive

/-!
# The frame walk, for the kernel

`frameRun` (`Frame.lean`) states the frame walk; `frameRunC` is the same walk written for the kernel's
evaluator, which `frameOkK` and `frameWinK` decide (`FrameKEq.lean`: `frameRunC_eq`, the generated
checks' `frameOk` and `frameWinS` from them). It differs only in how it is evaluated:

* one dispatch on the instruction per offset, to a small function per kind (`iXor`, …), each taking
  what the step reads and building the next state from it, so that a step instantiates a few small
  bodies rather than `offF`, `stepF`, `execF` and `nonJump` in turn;
* the state taken apart at each offset, `Exec`'s stores and last instructions included (`forceK`), and the
  offset counter a literal (`nextK`);
* tries read and written by `Check.getF` and `Check.setF`, sets of offsets as the bits of a number
  (`bhas`, `badd`), tests on `Bool.rec` and raw `Nat` operations;
* the stores and the oracles as bits (`sb`, `ob`, `otb`), from their lists, where the walk would build
  their tries;
* the code walked chunk by chunk (`frameRunC`), never flattened.
-/

namespace LeanVM.Guest.CoreMode.FK

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.CoreMode
open LeanVM.Guest.Check (getF setF)
open LeanVM.Prover.Exec (Hint)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- `bif` as the kernel's `Bool.rec`. -/
local macro "bif! " c:term " then " t:term " else " e:term : term =>
  `(Bool.rec (motive := fun _ ↦ _) $e $t $c)
local macro:35 a:term:36 " &&! " b:term:35 : term => `(Bool.rec (motive := fun _ ↦ Bool) false $b $a)
local macro:30 a:term:31 " ||! " b:term:30 : term => `(Bool.rec (motive := fun _ ↦ Bool) $b true $a)

/-- What the pass returns. -/
abbrev FRes := Option (Option FSt × FPend)
/-- The hints' cursor. -/
abbrev HC := List (ℕ × List Hint)
/-- The rest of the pass. -/
abbrev FRun := ℕ → HC → Option FSt → FPend → FRes

/-! ## Primitives -/

/-- `a && b`. A list's walk steps through it, a constant, so that the kernel's head reduction returns to
its outer loop at each element rather than nesting a call per element. -/
def andK (a b : Bool) : Bool := Bool.rec false b a

/-- `a || b`, as `andK`. -/
def orK (a b : Bool) : Bool := Bool.rec b true a

/-- `k n`, `n` evaluated to a literal first. -/
def natF {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.casesOn (motive := fun _ ↦ β) (Nat.succ n) (k 0) k

/-- Key `o` is in the set of units. -/
noncomputable def hasU (t : Trie Unit) (o : ℕ) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) (getF t o) false fun _ ↦ true

/-- `Bits.has`. -/
def bhas (s o : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s o) 1) 1

/-- `Bits.add`. -/
def badd (s o : ℕ) : ℕ := bif! Nat.blt o 16383 then Nat.lor s (Nat.shiftLeft 1 o) else s

/-- `Bits.ofNats`, the accumulator evaluated at each key. -/
noncomputable def ofNatsR (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun s ↦ s) (fun o _ ih s ↦ natF (Nat.lor s (Nat.shiftLeft 1 o)) ih) l 0

/-- `List.contains`. -/
noncomputable def containsK (l : List ℕ) (a : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun x _ ih ↦ bif! Nat.beq x a then true else ih) l

/-- `PowTree.find`. -/
noncomputable def findK (t : PowTree) (k : ℕ) : Option ℕ :=
  PowTree.rec (motive := fun _ ↦ Option ℕ) none
    (fun k' e _ _ fl fr ↦ bif! Nat.beq k k' then some e else bif! Nat.blt k k' then fl else fr) t

/-- `(x :: l).take 4`. -/
def cons4 {α : Type} (x : α) (l : List α) : List α :=
  x :: List.casesOn (motive := fun _ ↦ List α) l [] fun a l ↦ a :: List.casesOn (motive := fun _ ↦ List α) l []
    fun b l ↦ b :: List.casesOn (motive := fun _ ↦ List α) l [] fun c _ ↦ [c]

/-- `x :: l.take 1`. -/
def cons2 {α : Type} (x : α) (l : List α) : List α :=
  x :: List.casesOn (motive := fun _ ↦ List α) l [] fun a _ ↦ [a]

/-- `memFind`. -/
noncomputable def memFindK (m : List (ℕ × ℕ × Sym)) (q off : ℕ) : Option Sym :=
  List.rec (motive := fun _ ↦ Option Sym) none
    (fun e _ ih ↦ bif! Nat.beq e.1 q &&! Nat.beq e.2.1 off then some e.2.2 else ih) m

/-! ## The state -/

/-- `k A`, `A` taken apart and rebuilt from its fields, so that a step reads a field, not a projection of the
state before. Its fields are not forced: a field's next read evaluates it, and forcing each at every offset
substitutes the rest of the step once per field. -/
noncomputable def forceK {β : Type} (A : FSt) (k : FSt → β) : β :=
  FSt.casesOn (motive := fun _ ↦ β) A fun st w nz hq hs cp one tk hk ↦
    St.casesOn (motive := fun _ ↦ β) st fun env mem prev ↦ k ⟨⟨env, mem, prev⟩, w, nz, hq, hs, cp, one, tk, hk⟩

/-- `k o`, `o`'s state taken apart first (`forceK`). -/
noncomputable def optF {β : Type} (o : Option FSt) (k : Option FSt → β) : β :=
  Option.casesOn (motive := fun _ ↦ β) o (k none) fun A ↦ forceK A fun A ↦ k (some A)

/-- `FSt.symNz`. -/
noncomputable def symNzK (o : Option Sym) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) o false fun s ↦
    Sym.casesOn (motive := fun _ ↦ Bool) s false (fun _ ↦ true) (fun _ ↦ true)

/-- `isOne`. -/
noncomputable def isOneK (o : Option Sym) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) o false fun s ↦
    Sym.casesOn (motive := fun _ ↦ Bool) s false (fun e ↦ Nat.beq e 0) (fun _ ↦ false)

/-- `FSt.nzOf`. -/
noncomputable def nzOfK (A : FSt) (o : ℕ) : Bool := bhas A.nz o ||! symNzK (getF A.st.env o)

/-- `oneOf`. -/
noncomputable def oneOfK (A : FSt) (a b c : ℕ) : Trie ℕ :=
  bif! isOneK (getF A.st.env a) then setF b envDepth A.one c
  else bif! isOneK (getF A.st.env b) then setF a envDepth A.one c else A.one

/-- `FSt.addQ`'s trie. -/
noncomputable def addQK (hq : Trie Unit) (q o : ℕ) : Trie Unit :=
  bif! Nat.blt o 16384 then setF () hqDepth hq (Nat.add (Nat.mul q 16384) o) else hq

/-- `FSt.hasQ`. -/
noncomputable def hasQK (hq : Trie Unit) (q o : ℕ) : Bool :=
  Nat.blt o 16384 &&! hasU hq (Nat.add (Nat.mul q 16384) o)

/-! ## One offset -/

/-- On to offset `i + 1`, with the live path `cur` and the groups `pend`. -/
noncomputable def nextK (run : FRun) (i : ℕ) (c : HC) (cur : Option FSt) (pend : FPend) : FRes :=
  optF cur fun cur ↦ headSeq pend fun pend ↦ Nat.casesOn (motive := fun _ ↦ FRes) (Nat.succ (Nat.succ i))
    (run 0 c cur pend) fun i ↦ run i c cur pend

/-- On, after a non-`JUMP` `ins` at pc `pc`: `Exec`'s environment `env` and stores `mem`, the frame
rule's fields. -/
noncomputable def goK (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (env : Trie Sym)
    (mem : List (ℕ × ℕ × Sym)) (pc : ℕ) (ins : OffsetInstruction) (w nz : ℕ) (hq hs : Trie Unit)
    (cp one : Trie ℕ) (tk : ℕ) (hk : Trie Unit) : FRes :=
  nextK run i c (some ⟨⟨env, mem, cons2 (pc, ins) A.st.prev⟩, w, nz, hq, hs, cp, one, tk, hk⟩) pend

/-- `XOR`. -/
noncomputable def iXor (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a b o : ℕ) :
    FRes :=
  bif! bhas A.w a &&! bhas A.w b then
    goK run i c pend A A.st.env A.st.mem (Nat.add Fn.entry i) (.xor a b o) (badd A.w o) A.nz A.hq A.hs A.cp
      (oneOfK A a b o) A.tk A.hk
  else none

/-- A `MUL`'s copy: `c` holds `a`'s word (`b` known `1`) or `b`'s. -/
noncomputable def mulCp (A : FSt) (a b c : ℕ) : Trie ℕ :=
  bif! isOneK (getF A.st.env b) then setF a envDepth A.cp c
  else bif! isOneK (getF A.st.env a) then setF b envDepth A.cp c else A.cp

/-- `mulEnv`, its scaled cells tested first. -/
noncomputable def mulEnvK (F : Facts) (env : Trie Sym) (a b c : ℕ) : Trie Sym :=
  bif! containsK F.scaled a then mulEnv F env a b c else env

/-- On after a `MUL`, with the frame rule's written and nonzero cells. -/
noncomputable def mulGo (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a b o w nz : ℕ) :
    FRes :=
  goK run i c pend A (mulEnvK Fn.F A.st.env a b o) A.st.mem (Nat.add Fn.entry i) (.mul a b o) w nz A.hq A.hs
    (mulCp A a b o) A.one A.tk A.hk

/-- An instruction by the walk's own step (`stepF`, `execF`): a `KECCAK`, a `RANGE`, a `MUL` past its forward
case. -/
noncomputable def iKeccak (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt)
    (ins : OffsetInstruction) : FRes :=
  Option.casesOn (motive := fun _ ↦ FRes) (stepF Fn.Ob Fn.OTb Fn.S Fn.ST i A ins) none fun A ↦
    nextK run i c (some (execF Fn.F (Fn.entry + i) A ins)) pend

/-- `MUL`: forward; else a token's copy or a back-solve, by the walk's own step. -/
noncomputable def iMul (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a b o : ℕ) :
    FRes :=
  bif! bhas A.w a &&! bhas A.w b then
    (bif! nzOfK A a &&! nzOfK A b then mulGo Fn run i c pend A a b o (badd A.w o) (badd A.nz o)
      else mulGo Fn run i c pend A a b o (badd A.w o) A.nz)
  else iKeccak Fn run i c pend A (.mul a b o)

/-- `Mode.immNz`. -/
def immNzK (k0 k1 : ℕ) : Bool :=
  (!Nat.beq k0 0 &&! Nat.blt k0 18446744073709551616) ||! (!Nat.beq k1 0 &&! Nat.blt k1 18446744073709551616)

/-- `Facts.symOf`. -/
noncomputable def symOfK (F : Facts) (k0 k1 : ℕ) : Option Sym :=
  bif! Nat.beq k1 0 then
    (bif! Nat.beq k0 0 then some .zero else bif! Nat.beq k0 1 then some (.gp 0)
      else Option.casesOn (motive := fun _ ↦ Option Sym) (findK F.pows k0) none fun e ↦ some (.gp e))
  else none

/-- `SET`. -/
noncomputable def iSet (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (o k0 k1 : ℕ) :
    FRes :=
  goK run i c pend A
    (Option.casesOn (motive := fun _ ↦ Trie Sym) (symOfK Fn.F k0 k1) A.st.env fun v ↦ setF v envDepth A.st.env o)
    A.st.mem (Nat.add Fn.entry i) (.set o k0 k1) (badd A.w o)
    (bif! immNzK k0 k1 then badd A.nz o else A.nz) A.hq A.hs A.cp A.one A.tk A.hk

/-- On after a `DEREF`. -/
noncomputable def derefGo (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a o d : ℕ)
    (mode : DerefMode) (env : Trie Sym) (mem : List (ℕ × ℕ × Sym)) (w nz : ℕ) (hq hs : Trie Unit) (cp : Trie ℕ)
    (tk : ℕ) (hk : Trie Unit) : FRes :=
  goK run i c pend A env mem (Nat.add Fn.entry i) (.deref a o d mode) w nz hq hs cp A.one tk hk

/-- `derefMem` of a `DEREF` of mode `cell`. -/
noncomputable def cellMem {β : Type} (A : FSt) (a o d : ℕ) (k : Trie Sym → List (ℕ × ℕ × Sym) → β) : β :=
  Option.casesOn (motive := fun _ ↦ β) (memFindK A.st.mem a o)
    (bif! Nat.beq o 0 then
      Option.casesOn (motive := fun _ ↦ β) (getF A.st.env d) (k A.st.env A.st.mem)
        fun v ↦ k A.st.env (cons4 (a, o, v) A.st.mem)
     else k A.st.env A.st.mem)
    fun v ↦ k (Option.casesOn (motive := fun _ ↦ Trie Sym) (getF A.st.env d) (setF v envDepth A.st.env d)
      fun _ ↦ A.st.env) A.st.mem

/-- `ownW`. -/
noncomputable def ownWK (A : FSt) (a o : ℕ) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) (getF A.st.env a) false fun s ↦
    Sym.casesOn (motive := fun _ ↦ Bool) s false (fun _ ↦ false) fun e ↦
      Nat.blt (Nat.add e o) pcLim &&! bhas A.w (Nat.add e o)

/-- `nextF`'s written cells, the own cell `e` and the frame side `d`, after `cellF`'s `w tk`. -/
noncomputable def nextW (A : FSt) (w tk d e : ℕ) : ℕ :=
  bif! bhas w d then badd w e else bif! bhas tk d then w else bif! bhas A.w e then badd w d else w

/-- `nextF`'s token cells, as `nextW`. -/
noncomputable def nextT (A : FSt) (w tk d e : ℕ) : ℕ :=
  bif! bhas w d then tk else bif! bhas tk d then badd tk e else bif! bhas A.w e then tk
  else bif! bhas A.tk e then badd tk d else tk

/-- A `DEREF` of mode `cell` after `cellF` (its fields `w nz hq tk hk`): `addS` when `d = a`, `nextF`. -/
noncomputable def cellNext (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (a o d : ℕ)
    (w nz : ℕ) (hq : Trie Unit) (tk : ℕ) (hk : Trie Unit) : FRes :=
  cellMem A a o d fun env mem ↦
  (bif! Nat.beq d a then addQK A.hs a o else A.hs).seq fun hs ↦
  Option.casesOn (motive := fun _ ↦ FRes) (getF A.st.env a)
    (derefGo Fn run i c pend A a o d .cell env mem w nz hq hs A.cp tk hk)
    fun s ↦ Sym.casesOn (motive := fun _ ↦ FRes) s
      (derefGo Fn run i c pend A a o d .cell env mem w nz hq hs A.cp tk hk)
      (fun _ ↦ derefGo Fn run i c pend A a o d .cell env mem w nz hq hs A.cp tk hk)
      fun e ↦ bif! Nat.blt (Nat.add e o) pcLim then
          derefGo Fn run i c pend A a o d .cell env mem (nextW A w tk d (Nat.add e o)) nz hq hs
            (setF d envDepth A.cp (Nat.add e o)) (nextT A w tk d (Nat.add e o)) hk
        else derefGo Fn run i c pend A a o d .cell env mem w nz hq hs A.cp tk hk

/-- `DEREF` of mode `cell` (`cellF`), the oracles' bits `ob`, `otb`. -/
noncomputable def iDerefCell (Fn : FFun) (ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt)
    (a o d : ℕ) : FRes :=
  bif! bhas A.w d then cellNext Fn run i c pend A a o d A.w (badd A.nz a) (addQK A.hq a o) A.tk A.hk
  else bif! bhas A.tk d then cellNext Fn run i c pend A a o d A.w (badd A.nz a) A.hq A.tk (addQK A.hk a o)
  else bif! hasQK A.hq a o then cellNext Fn run i c pend A a o d (badd A.w d) (badd A.nz a) A.hq A.tk A.hk
  else bif! hasQK A.hk a o then cellNext Fn run i c pend A a o d A.w (badd A.nz a) A.hq (badd A.tk d) A.hk
  else bif! bhas ob i then
    cellNext Fn run i c pend A a o d (badd A.w d) (badd A.nz a) (addQK A.hq a o) A.tk A.hk
  else bif! bhas otb i then
    cellNext Fn run i c pend A a o d A.w (badd A.nz a) A.hq (badd A.tk d) (addQK A.hk a o)
  else cellNext Fn run i c pend A a o d A.w (badd A.nz a) A.hq A.tk A.hk

/-- `DEREF`: a store's offset reads the pointer's word (`ownWK`) only when its frame side is unwritten. -/
noncomputable def iDeref (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt)
    (a o d : ℕ) (mode : DerefMode) : FRes :=
  bif! bhas A.w a &&! (!bhas sb i ||! bhas A.w d ||! ownWK A a o) &&! (!bhas stb i ||! bhas A.tk d) then
    DerefMode.casesOn (motive := fun _ ↦ FRes) mode
      (iDerefCell Fn ob otb run i c pend A a o d)
      (derefGo Fn run i c pend A a o d .pc A.st.env
        (cons4 (a, o, .gp (Nat.add (Nat.add Fn.entry i) 2)) A.st.mem) A.w (badd A.nz a) (addQK A.hq a o) A.hs A.cp
        A.tk A.hk)
      (derefGo Fn run i c pend A a o d .fp A.st.env (cons4 (a, o, .fpg 0) A.st.mem) A.w (badd A.nz a)
        (addQK A.hq a o) A.hs A.cp A.tk A.hk)
  else none

/-! ## Jumps -/

/-- `List.all`. -/
noncomputable def allK {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun x _ ih ↦ andK (p x) ih) l

/-- `==` on lists of numbers. -/
noncomputable def listEqK (l : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) (fun m ↦ List.casesOn (motive := fun _ ↦ Bool) m true fun _ _ ↦ false)
    (fun x _ ih m ↦ List.casesOn (motive := fun _ ↦ Bool) m false fun y m ↦ Nat.beq x y &&! ih m) l

/-- `addGrpF`. -/
noncomputable def addGrpK (k : ℕ) (ts : List ℕ) (A : FSt) (pend : FPend) : FPend :=
  List.rec (motive := fun _ ↦ FPend) [(k, ts, A)]
    (fun g gs ih ↦ bif! (bif! Nat.beq k 0 then listEqK ts g.2.1 else Nat.beq k g.1) then
        forceK (g.2.2.meet A) fun C ↦ (g.1, g.2.1, C) :: gs
      else headSeq ih fun gs' ↦ g :: gs') pend

/-- The group of a jump's targets `ts` (tag `k`) added, the state `A` evaluated first. -/
noncomputable def grpK (k : ℕ) (ts : List ℕ) (A : FSt) (pend : FPend) : Option FPend :=
  some (forceK A fun A ↦ addGrpK k ts A pend)

/-- `tgtOf`, then `k`. -/
noncomputable def tgtK {β : Type} (s : Option Sym) (o : ℕ) (k : Tgt → β) : β :=
  Option.casesOn (motive := fun _ ↦ β) s (k (.cell o)) fun s ↦
    Sym.casesOn (motive := fun _ ↦ β) s (k (.cell o)) (fun e ↦ k (.gp e)) fun e ↦ k (.fpg e)

/-- `Facts.self`. -/
noncomputable def selfK (F : Facts) (t : Tgt) : Bool :=
  Tgt.casesOn (motive := fun _ ↦ Bool) t (fun e ↦ Nat.beq e 0 &&! F.fpOne) (fun e ↦ Nat.beq e 0) fun _ ↦ false

/-- `calleeOk`. -/
noncomputable def calleeOkK (A : FSt) (q : ℕ) (G : Mode.Sig) (T : TSig) : Bool :=
  allK (hasQK A.hq q) G.entry &&! allK (hasQK A.hk q) T.tin &&!
    Option.casesOn (motive := fun _ ↦ Bool) G.self true fun o ↦ hasQK A.hq q o &&! hasQK A.hs q o

/-- `FFun.tsigAt`. -/
noncomputable def tsigAtK (Fn : FFun) (pc : ℕ) : TSig :=
  Option.casesOn (motive := fun _ ↦ TSig) (getF Fn.tsigs pc) {} fun T ↦ T

/-- `addRets`' cells. -/
noncomputable def retsQK (hq : Trie Unit) (q : ℕ) (os : List ℕ) : Trie Unit :=
  List.rec (motive := fun _ ↦ Trie Unit → Trie Unit) (fun hq ↦ hq) (fun o _ ih hq ↦ (addQK hq q o).seq ih) os hq

/-- `sigsAt`. -/
noncomputable def sigsAtK (sigs : Trie Mode.Sig) (pcs : List ℕ) : Option (List Mode.Sig) :=
  List.rec (motive := fun _ ↦ Option (List Mode.Sig)) (some [])
    (fun pc _ ih ↦ Option.casesOn (motive := fun _ ↦ Option (List Mode.Sig)) (getF sigs pc) none fun G ↦
      Option.casesOn (motive := fun _ ↦ Option (List Mode.Sig)) ih none fun Gs ↦ some (G :: Gs)) pcs

/-- `callPcs`. -/
noncomputable def callPcsK (Fn : FFun) (i : ℕ) (pt : Tgt) : Option (List ℕ) :=
  Tgt.casesOn (motive := fun _ ↦ Option (List ℕ)) pt
    (fun e ↦ bif! Nat.blt e pcLim then some [e] else none) (fun _ ↦ none)
    fun _ ↦ Option.casesOn (motive := fun _ ↦ Option (List ℕ)) (getF Fn.tgt i) none fun k ↦ getF Fn.calls k

/-- A call through callee frame cell `q` to the callees of signatures `Gs` and tokens `Ts`, returning to
offset `t`. -/
noncomputable def callGo (i : ℕ) (A : FSt) (q t : ℕ) (pend : FPend) (Gs : List Mode.Sig) (Ts : List TSig) :
    Option FPend :=
  bif! allK (fun p ↦ calleeOkK A q p.1 p.2) (Gs.zip Ts) &&! Nat.blt i t then
    grpK 0 [t] { A with hq := retsQK A.hq q (retsOf Gs), hk := retsQK A.hk q (toutOf Ts) } pend
  else none

/-- A call through callee frame cell `q` to `pt`'s callees, returning to offset `t`. -/
noncomputable def callK (Fn : FFun) (i : ℕ) (A : FSt) (pt : Tgt) (q t : ℕ) (pend : FPend) : Option FPend :=
  Option.casesOn (motive := fun _ ↦ Option FPend) (callPcsK Fn i pt) none fun pcs ↦
  Option.casesOn (motive := fun _ ↦ Option FPend) (sigsAtK Fn.sigs pcs) none fun Gs ↦
  List.casesOn (motive := fun _ ↦ Option FPend) Gs none fun G Gs' ↦
    callGo i A q t pend (G :: Gs') (pcs.map (tsigAtK Fn))

/-- A jump in the frame (`Facts.self`): forward, `main`'s halt, or a table's arms. -/
noncomputable def selfJ (Fn : FFun) (i : ℕ) (A : FSt) (pt : Tgt) (pend : FPend) : Option FPend :=
  Tgt.casesOn (motive := fun _ ↦ Option FPend) pt
    (fun e ↦ bif! Nat.blt (Nat.add Fn.entry i) e &&! Nat.blt e (Nat.add Fn.entry Fn.len) then
        (bif! Nat.blt i (Nat.sub e Fn.entry) then grpK 0 [Nat.sub e Fn.entry] A pend else none)
      else bif! Fn.F.fpOne &&! Nat.beq e Fn.halt &&! Nat.blt e pcLim then some pend else none)
    (fun _ ↦ none)
    fun _ ↦ Option.casesOn (motive := fun _ ↦ Option FPend) (getF Fn.tgt i) none fun k ↦
      Option.casesOn (motive := fun _ ↦ Option FPend) (getF Fn.arms k) none fun ts ↦
        List.casesOn (motive := fun _ ↦ Option FPend) ts (some pend) fun t ts' ↦
          bif! Nat.blt i t then grpK (Nat.succ k) (t :: ts') A pend else none

/-- A jump out of the frame: a call (its return registers stored through `q`), or a loop's tail call. -/
noncomputable def otherJ (Fn : FFun) (i : ℕ) (A : FSt) (pt ft : Tgt) (pend : FPend) : Option FPend :=
  Tgt.casesOn (motive := fun _ ↦ Option FPend) ft (fun _ ↦ none)
    (fun e ↦ Tgt.casesOn (motive := fun _ ↦ Option FPend) pt
      (fun e' ↦ bif! Nat.beq e' Fn.entry &&! Nat.blt e pcLim &&! tailOk Fn.sig Fn.tsig A e then some pend else none)
      (fun _ ↦ none) fun _ ↦ none)
    fun q ↦ Option.casesOn (motive := fun _ ↦ Option FPend) (Sym.expo (memFindK A.st.mem q 0)) none fun r ↦
      Option.casesOn (motive := fun _ ↦ Option FPend) (memFindK A.st.mem q 1) none fun s ↦
        Sym.casesOn (motive := fun _ ↦ Option FPend) s none (fun _ ↦ none) fun e ↦
          bif! Nat.beq e 0 then
            (bif! Nat.blt (Nat.add Fn.entry i) r &&! Nat.blt r (Nat.add Fn.entry Fn.len) then
              callK Fn i A pt q (Nat.sub r Fn.entry) pend else none)
          else none

/-- **A taken jump** through `d`, `f` (`jumpF` of `jumpExit`). -/
noncomputable def jumpK (Fn : FFun) (i : ℕ) (A : FSt) (d f : ℕ) (pend : FPend) : Option FPend :=
  bif! Nat.beq d 0 &&! Nat.beq f 1 then
    (bif! allK (bhas A.w) Fn.sig.ret &&! allK (bhas A.tk) Fn.tsig.tout then some pend else none)
  else tgtK (getF A.st.env d) d fun pt ↦ tgtK (getF A.st.env f) f fun ft ↦
    bif! selfK Fn.F ft then selfJ Fn i A pt pend else otherJ Fn i A pt ft pend

/-- `JUMP`, its condition's word `cv`. -/
noncomputable def iJump2 (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (d f : ℕ)
    (cv : Option Sym) : FRes :=
  bif! isZero cv then nextK run i c (some A) pend
  else bif! isNonzero cv then
    Option.casesOn (motive := fun _ ↦ FRes) (jumpK Fn i A d f pend) none fun p ↦ nextK run i c none p
  else Option.casesOn (motive := fun _ ↦ FRes) (jumpK Fn i A d f pend) none fun p ↦ nextK run i c (some A) p

/-- `JUMP`. -/
noncomputable def iJump (Fn : FFun) (run : FRun) (i : ℕ) (c : HC) (pend : FPend) (A : FSt) (x d f : ℕ) : FRes :=
  bif! bhas A.w x &&! bhas A.w d &&! bhas A.w f then optSeq (getF A.st.env x) (iJump2 Fn run i c pend A d f)
  else none

/-- One instruction, dispatched once. -/
noncomputable def insK (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction)
    (pend : FPend) (A : FSt) : FRes :=
  OffsetInstruction.casesOn (motive := fun _ ↦ FRes) ins
    (fun a b o ↦ iXor Fn run i c pend A a b o)
    (fun a b o ↦ iMul Fn run i c pend A a b o)
    (fun o k0 k1 ↦ iSet Fn run i c pend A o k0 k1)
    (fun a o d m ↦ iDeref Fn sb stb ob otb run i c pend A a o d m)
    (fun x d f ↦ iJump Fn run i c pend A x d f)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ iKeccak Fn run i c pend A ins)

/-- The residuals at offset `i`, then the instruction. -/
noncomputable def nzrK (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction)
    (pend : FPend) (A : FSt) : FRes :=
  Option.casesOn (motive := fun _ ↦ FRes) (getF Fn.nzr i) (insK Fn sb stb ob otb run i c ins pend A)
    fun os ↦ forceK (addNzs A os) (insK Fn sb stb ob otb run i c ins pend)

/-- The hints `hs` at offset `i`, then the rest. -/
noncomputable def offK (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction)
    (pend : FPend) (hs : List Hint) (A : FSt) : FRes :=
  List.casesOn (motive := fun _ ↦ FRes) hs (nzrK Fn sb stb ob otb run i c ins pend A) fun h t ↦
    Option.casesOn (motive := fun _ ↦ FRes) (stepHintsF A (h :: t)) none fun A ↦
      forceK A (nzrK Fn sb stb ob otb run i c ins pend)

/-- `hintsC`. -/
noncomputable def hintsK (c : HC) (pc : ℕ) : List Hint :=
  List.casesOn (motive := fun _ ↦ List Hint) c [] fun p _ ↦ bif! Nat.beq p.1 pc then p.2 else []

/-- One entry of `advK`. -/
def advStep (pc : ℕ) (p : ℕ × List Hint) (rest ih : HC) : HC := bif! Nat.blt p.1 pc then ih else p :: rest

/-- `advC`. -/
noncomputable def advK (c : HC) (pc : ℕ) : HC :=
  List.rec (motive := fun _ ↦ HC) [] (fun p rest ih ↦ advStep pc p rest ih) c

/-- Some group's first target is `i`, or a group has none: the join pops. -/
noncomputable def popsK (i : ℕ) (pend : FPend) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false
    (fun g _ ih ↦ List.casesOn (motive := fun _ ↦ Bool) g.2.1 true (fun t _ ↦ orK (Nat.beq t i) ih)) pend

/-- A dead offset: on with no live path. -/
noncomputable def deadK (run : FRun) (i : ℕ) (c : HC) (pend : FPend) : FRes :=
  Nat.casesOn (motive := fun _ ↦ FRes) (Nat.succ (Nat.succ i)) (run 0 c none pend) fun i ↦ run i c none pend

/-- The join at offset `i` (`joinF`), then the offset's step. -/
noncomputable def joinK (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (i : ℕ) (c : HC) (ins : OffsetInstruction)
    (cur : Option FSt) (pend : FPend) : FRes :=
  bif! popsK i pend then
    (match joinF i cur pend with
      | (none, pend) => deadK run i c pend
      | (some A, pend) => forceK A fun A ↦ headSeq pend fun pend ↦
          offK Fn sb stb ob otb run i c ins pend (hintsK c (Nat.add Fn.entry i)) A)
  else Option.casesOn (motive := fun _ ↦ FRes) cur (deadK run i c pend)
    fun A ↦ offK Fn sb stb ob otb run i c ins pend (hintsK c (Nat.add Fn.entry i)) A

/-- One offset of the pass (`passF`). -/
noncomputable def passK (Fn : FFun) (sb stb ob otb : ℕ) (ins : OffsetInstruction) (run : FRun) (i : ℕ) (c : HC)
    (cur : Option FSt) (pend : FPend) : FRes :=
  headSeq (advK c (Nat.add Fn.entry i)) fun c ↦
  Option.casesOn (motive := fun _ ↦ FRes) (Fn.cutAt i) (joinK Fn sb stb ob otb run i c ins cur pend) fun cc ↦
    bif! curSub cc.1 cur &&! pendSub cc.2 pend then
      (match cutSt cc with
        | (cur, pend) => joinK Fn sb stb ob otb run i c ins cur pend)
    else none

/-- The pass over `code`, then `run`. -/
noncomputable def runOn (Fn : FFun) (sb stb ob otb : ℕ) (run : FRun) (code : List OffsetInstruction) : FRun :=
  List.rec (motive := fun _ ↦ FRun) run (fun ins _ run ↦ passK Fn sb stb ob otb ins run) code

/-- The end of the pass. -/
def endK : FRun := fun _ _ cur pend ↦ some (cur, pend)

/-- **The pass over the code's chunks** (`frameRun` over their concatenation). -/
noncomputable def frameRunC (Fn : FFun) (sb stb ob otb : ℕ) (C : List (List OffsetInstruction)) : FRun :=
  List.rec (motive := fun _ ↦ FRun) endK (fun ch _ rest ↦ runOn Fn sb stb ob otb rest ch) C

/-- Every key of `l` below `2^20 - 1`: the keys `offsT` stores. -/
noncomputable def keysOk (l : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun x _ ih ↦ andK (Nat.blt x 1048575) ih) l

/-- The walk's oracle's offsets among the pairing's `Lo` (`Fn.O` is their `offsT`), and the token oracle's keys:
`oracleChk` (`oracleChk_of_sub`). -/
noncomputable def oraclesK (Fn : FFun) (Lo : List ℕ) : Bool :=
  keysOk Lo && Bits.sub (ofNatsR Fn.Ol) (ofNatsR Lo) && keysOk Fn.OTl &&
    Nat.beq (ofNatsR Fn.Ol &&& ofNatsR Fn.OTl) 0

/-- **`frameOk` for the kernel**, the stores' keys `Sl` (`Fn.S` is their `offsT`), the pairing's oracle's `Lo`
(`Fn.O` is theirs) and the token oracle's `Fn.OTl` (`Fn.OT` is theirs), which make `oracleChk` hold. -/
noncomputable def frameOkK (Fn : FFun) (Sl STl Lo : List ℕ) (C : List (List OffsetInstruction)) : Bool :=
  keysOk Sl && keysOk STl && oraclesK Fn Lo && envOk Fn && armsOk Fn &&
    match frameRunC Fn (ofNatsR Sl) (ofNatsR STl) (ofNatsR Fn.Ol) (ofNatsR Fn.OTl) C 0 Fn.hints (some (entryF Fn)) [] with
    | some (none, []) => true
    | _ => false

/-- The length of the chunks' concatenation, chunk by chunk. -/
noncomputable def lenC {α : Type} (C : List (List α)) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n) (fun ch _ ih n ↦ ih (Bridge.lenTR ch n)) C 0

/-- `frameWinOn` over the chunks `X`, the stores' and oracles' bits `sb`, `ob`, `otb`. -/
noncomputable def frameWinOnK (Fn : FFun) (sb stb ob otb : ℕ) (X : List (List OffsetInstruction)) (a b : ℕ) : Bool :=
  (match Fn.cutAt a with
    | some c => some (cutSt c)
    | none => if a = 0 then some (some (entryF Fn), []) else none).elim false fun S ↦
  match frameRunC Fn sb stb ob otb X a Fn.hints S.1 S.2 with
  | some (cur, pend) =>
    if b < Fn.len then (cutF Fn b cur pend).isSome
    else match cur, pend with
      | none, [] => true
      | _, _ => false
  | none => false

/-- **`frameWinS` for the kernel**, between the chunk boundaries `p` and `p'` (offsets `a` and `b`), the
stores' keys `Sl` (`Fn.S` is their `offsT`): the window's chunks walked one by one, never sliced. -/
noncomputable def frameWinK (Fn : FFun) (Sl STl : List ℕ) (C : List (List OffsetInstruction)) (p p' a b : ℕ) :
    Bool :=
  keysOk Sl && keysOk STl && Nat.ble p p' && Nat.ble a b && Nat.beq (lenC ((C.drop p).take (p' - p))) (b - a) &&
    frameWinOnK Fn (ofNatsR Sl) (ofNatsR STl) (ofNatsR Fn.Ol) (ofNatsR Fn.OTl) ((C.drop p).take (p' - p)) a b


/-- Every pair of `t` is one of the search tree `g`'s, its exponent below `2^20`: a function's powers of `g`
checked by lookups in the guest's, which `Checked.powTree_ok` checks once (`okW_of_powSub`). -/
noncomputable def powSubB (g t : PowTree) : Bool :=
  PowTree.rec (motive := fun _ ↦ Bool) true (fun k e _ _ bl br ↦
    andK (Nat.blt e 1048576) (andK (Option.casesOn (motive := fun _ ↦ Bool) (findK g k) false (Nat.beq e))
      (andK bl br))) t

end

end LeanVM.Guest.CoreMode.FK
