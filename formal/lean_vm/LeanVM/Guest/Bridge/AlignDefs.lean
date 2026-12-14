/-
  LeanVM.Guest.Bridge.AlignDefs

  What the hint bridge reads of a function beyond its body and code (its alignment context), body positions as zippers into the body, and the parts of the pairing's forward pass over the code that name no heap event.
-/

module

public import LeanVM.Guest.Bridge.Defs
public import LeanVM.Guest.Bridge.ListTrie
public import LeanVM.Guest.Check
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B2C.KernelList
import LeanVM.Guest.TrieFacts
import Mathlib.Util.CompileInductive

/-!
# The alignment's context and the pass's parts

A **cursor** `(up, k)` names a body position: index `k` of the innermost block, `up` the enclosing statements' indices with the sub-block taken (an `ite`'s `0` zero side, `1` other side; a `match`'s arm), innermost first. `blockAt body up` is the innermost block.

The pairing's pass (`CoreMode.pairOk`) carries a cursor with its statements, a **zipper** (`Zip`): each enclosing level's index, sub-block and statements after it, and the innermost block's statements from `k`, so a step reads the head and never walks from the body's root. `Zip.pos` is the position; two arrivals at one offset agree when their cursors (`Zip.keyEq`) are equal.

`AlignCtx` is what the bridge reads of a function's cells (`AlignSpec.lean`, the alignment's interface, by positions): its jumps' cells (`stat`: the frame's fixed cells, `sites`: the call sites by callee frame cell, `arms`: the table jumps by target cell, the chained `match`es' among them, `pows`: the powers of `g` the constants name, `jt`: the jump table, `ents`: the callees by entry) and the cell map its flow hints compile under (`AlignCtx.locAt`, the certificate's cells but for the hint-only ones). `fwdJ`: a forward jump in the frame. The pass's state (`St`), its pending arrivals by offset (`mergeP`, `spanP`), its registered table jumps (`tabReg`, `tabHit`) and its windows' names (`KSt`) are the pairing's. `alignPre`: the advice's pcs increase from the entry, the cells fit.

The kernel evaluates by substitution, sharing nothing between a term's copies, so the context is written for it: its tables are tries (`Check.getF`) built once and handed on evaluated (`AlignCtx.seq`), the certificate's cells packed `2^20`-ary, 64 to a chunk (`packGo`), the chunks a trie built by halves (`buildT`); arrivals pending are kept by offset, merged in one pass (`mergeP`), so an offset takes its own from the front (`spanP`).

The checks of several families read a function's context, and each would build its tables again: a
pack's function also has its context with its tables written out by the generator (`alignLit`,
`Bridge/Align/`), equal to it by one `kernel_rfl` (`alignLit_eq`), which the checks read instead.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Guest.Exec (PowTree Trie natSeq)
open LeanVM.Guest.Check (getF setF trieGo trieGo_cons)

@[expose] public section

/-- A body position: the enclosing statements' indices and sub-blocks, innermost first, and the
index in the innermost block. -/
abbrev Cur := List (ℕ × ℕ) × ℕ

/-- Sub-block `c` of a statement: an `ite`'s zero side (`0`) or other side, a `match`'s arm `c`. -/
def subBlock : Stmt → ℕ → List Stmt
  | .ite _ z n, c => bif Nat.beq c 0 then z else n
  | .match_ _ arms, c => arms.getD c []
  | _, _ => []

/-- The innermost block of a cursor's enclosing statements. -/
def blockAt (body : List Stmt) : List (ℕ × ℕ) → List Stmt
  | [] => body
  | (k, c) :: up => subBlock ((blockAt body up).getD k default) c

/-- An atom the frame's flow carries: a witness or computed hint. -/
def flowAtom : Atom → Bool
  | .hint h => coreFlow h
  | _ => false

/-- The statements are the closing `ret []`. -/
def retNil : List Stmt → Bool
  | [.ret []] => true
  | _ => false

/-! ## Zippers -/

/-- **A cursor with its statements**: each enclosing level's statement index, sub-block and the
statements after it in its block, innermost first; the index in the innermost block and the
statements from there. -/
structure Zip where
  up : List (ℕ × ℕ × List Stmt)
  k : ℕ
  cur : List Stmt

namespace Zip

/-- The cursor. -/
def key (z : Zip) : Cur := (z.up.map fun e ↦ (e.1, e.2.1), z.k)

/-- The statements left. -/
def pos (z : Zip) : List Stmt := z.cur ⧺ (z.up.map (·.2.2)).flatten

/-- Into sub-block `c` of the head statement `s`, the statements `ss` after it. -/
def enter (z : Zip) (s : Stmt) (ss : List Stmt) (c : ℕ) : Zip := ⟨(z.k, c, ss) :: z.up, 0, subBlock s c⟩

/-- Past the head statement, the statements `ss` after it. -/
def next (z : Zip) (ss : List Stmt) : Zip := natSeq (Nat.succ z.k) fun k ↦ ⟨z.up, k, ss⟩

/-- The enclosing levels' cursors agree. -/
def upEq : List (ℕ × ℕ × List Stmt) → List (ℕ × ℕ × List Stmt) → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && upEq as bs
  | _, _ => false

/-- The cursors agree. -/
def keyEq (a b : Zip) : Bool := Nat.beq a.k b.k && upEq a.up b.up

/-- The body's start. -/
def init (body : List Stmt) : Zip := ⟨[], 0, body⟩

end Zip

/-! ## The context -/

/-- A list's entries as a trie, a later entry winning over an earlier one of its key. -/
noncomputable def trieOf {α : Type} (l : List (ℕ × α)) : Trie α := trieGo l .nil

/-- The width of a packed cell. -/
def cellBits : ℕ := 20

/-- **The cells packed** `2^cellBits`-ary, 64 to a chunk, the first the lowest digit; `j` cells in
the current chunk `acc`. -/
def packGo : List ℕ → ℕ → ℕ → List ℕ
  | [], _, acc => [acc]
  | c :: cs, j, acc => natSeq (Nat.add acc (Nat.shiftLeft c (Nat.mul cellBits j))) fun a ↦
      bif Nat.beq j 63 then a :: packGo cs 0 0 else natSeq (Nat.succ j) fun j ↦ packGo cs j a

/-- `packGo` by the recursor (`packGoK_eq`), for the kernel. -/
noncomputable def packGoK (l : List ℕ) : ℕ → ℕ → List ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → List ℕ) (fun _ acc ↦ [acc])
    (fun c _ r j acc ↦ natSeq (Nat.add acc (Nat.shiftLeft c (Nat.mul cellBits j))) fun a ↦
      Bool.rec (natSeq (Nat.succ j) fun j ↦ r j a) (a :: r 0 0) (Nat.beq j 63)) l

/-- `b && r`, a definition the kernel unfolds in its loop rather than by a nested call. -/
def andB (b r : Bool) : Bool := Bool.rec false r b

/-- **Each cell fits** in `cellBits` bits, by the recursor (`locOkK_eq`). -/
noncomputable def locOkK (l : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun c _ r ↦ andB (Nat.blt c 1048576) r) l

/-- Digit `j` of a packed chunk. -/
def digit (ch j : ℕ) : ℕ := Nat.mod (Nat.shiftRight ch (Nat.mul cellBits j)) (2 ^ cellBits)

/-- What the alignment reads of a function beyond its body and code: its cells (`loc`, the
certificate's packed, `locOk` that each fits, and `extra`), entry, whether it is `main`, its fixed
cells, call sites by callee frame cell, table jumps by target cell (selector and table base), the
powers of `g` its constants name, the jump table, its callees by entry, the halting pc, its length,
the normalization's fuel, and the cells past the frame holding the next frame's address. -/
structure AlignCtx where
  loc : Trie ℕ
  locOk : Bool
  extra : List (ℕ × ℕ)
  entry : ℕ
  main : Bool
  stat : Trie B2C.PC
  sites : Trie B2C.Site
  arms : Trie (ℕ × ℕ)
  pows : PowTree
  jt : Trie ℕ
  ents : Trie FnId
  halt : ℕ
  len : ℕ
  fuel : ℕ
  nxt : List ℕ

/-- The table jumps by target cell: a `match`'s, and the chained `match`es' arms' ends'. -/
def armsOf (p : B2C.Plumb) : List (ℕ × ℕ × ℕ) :=
  p.arms.map (fun a ↦ (a.2.1, a.1, a.2.2)) ++
    p.chains.flatMap fun ch ↦ ch.2.2.1.map fun t ↦ (t, ch.2.2.2.1, ch.2.2.2.2)

/-- **The context from a function's data**: its certificate's cells, hint-only cells, entry, whether
it is `main`, plumbing, callees with their entries and length, with the program's powers of `g` and
jump table. -/
noncomputable def AlignCtx.ofData (locs : List ℕ) (extra : List (ℕ × ℕ)) (entry : ℕ) (main : Bool)
    (p : B2C.Plumb) (pows : PowTree) (jt : Trie ℕ) (ents : List (FnId × ℕ)) (halt len : ℕ) : AlignCtx :=
  ⟨buildT 32 (packGoK locs 0 0), locOkK locs, extra, entry, main, trieOf p.stat,
    trieOf (p.sites.map fun s ↦ (s.q, s)), trieOf (armsOf p), pows, jt, trieOf (ents.map fun e ↦ (e.2, e.1)),
    halt, len, 1048576, p.nxt⟩

namespace AlignCtx

variable (X : AlignCtx)

/-- `k X`, the context's tables and numbers evaluated first. -/
def seq {β : Type} (k : AlignCtx → β) : β :=
  X.loc.seq fun loc ↦ X.stat.seq fun stat ↦ X.sites.seq fun sites ↦ X.arms.seq fun arms ↦
    X.ents.seq fun ents ↦ natSeq X.entry fun entry ↦ natSeq X.halt fun halt ↦ natSeq X.len fun len ↦
      natSeq X.fuel fun fuel ↦
        k ⟨loc, X.locOk, X.extra, entry, X.main, stat, sites, arms, X.pows, X.jt, ents, halt, len, fuel, X.nxt⟩

/-- The cell map. -/
noncomputable def locAt (i : ℕ) : ℕ :=
  (X.extra.lookup i).getD (match getF X.loc (Nat.div i 64) with
    | some ch => digit ch (Nat.mod i 64)
    | none => 0)

/-- The fixed word of cell `o`. -/
noncomputable def statOf (o : ℕ) : Option B2C.PC := getF X.stat o

/-- Cell `o` holds the constant `0`. -/
noncomputable def zeroAt (o : ℕ) : Bool := match X.statOf o with
  | some (.k k0 k1 k2) => Nat.beq k0 0 && Nat.beq k1 0 && Nat.beq k2 0
  | _ => false

/-- Cell `o` holds a nonzero constant. -/
noncomputable def nzAt (o : ℕ) : Bool := match X.statOf o with
  | some (.k k0 k1 k2) => !(Nat.beq k0 0 && Nat.beq k1 0 && Nat.beq k2 0)
  | _ => false

/-- Cell `o` holds the own frame's address (`main`'s: `g^0`). -/
noncomputable def selfAt (o : ℕ) : Bool := match X.statOf o with
  | some (.fpg 0) => true
  | some (.k 1 0 0) => X.main
  | _ => false

/-- The pc whose power cell `o` holds as a constant. -/
noncomputable def pcAt (o : ℕ) : Option ℕ := match X.statOf o with
  | some (.k k0 0 0) => X.pows.find k0
  | _ => none

/-- The next frame `fp·g^S`, `S ≠ 0`, cell `o` holds: a fixed cell, or one past the frame (`Plumb.nxt`). -/
noncomputable def nextAt (o : ℕ) : Bool := match X.statOf o with
  | some (.fpg S) => !(Nat.beq S 0)
  | some _ => false
  | none => X.nxt.any (Nat.beq o)

/-- The call site of callee frame cell `q`, by its values. -/
noncomputable def siteAt (q : ℕ) (args rets : List V) : Option B2C.Site := match getF X.sites q with
  | some s => bif s.args == args.map (·.idx) && s.rets == rets.map (·.idx) then some s else none
  | none => none

/-- `f` is the callee of entry `t`. -/
noncomputable def entOk (t : ℕ) (f : FnId) : Bool := match getF X.ents t with
  | some f' => Nat.beq f' f
  | none => false

/-- A pc of the function past offset `i`, as an offset. -/
def fwdOff (i t : ℕ) : Option ℕ :=
  bif Nat.blt (Nat.add X.entry i) t then natSeq (Nat.sub t X.entry) some else none

end AlignCtx

/-! ## The pass's parts -/

/-- A forward jump in the frame: `oc` a nonzero constant, `of` the own frame, `od` a constant pc of
the function past offset `i`. -/
noncomputable def fwdJ (X : AlignCtx) (i oc od of : ℕ) : Bool :=
  X.nzAt oc && X.selfAt of && (match X.pcAt od with
    | some t => (X.fwdOff i t).isSome && Nat.blt t (Nat.add X.entry X.len)
    | none => false)

/-- A table jump from `z` through the table at `base` was registered, its arrivals all still pending
past offset `i`. -/
def tabHit (tabs : List (ℕ × Zip × ℕ)) (base : ℕ) (z : Zip) (i : ℕ) : Bool :=
  tabs.any fun t ↦ Nat.beq t.1 base && Zip.keyEq t.2.1 z && Nat.blt i t.2.2

/-- The hints at pc `pc` and the rest, the advice's list being by increasing pc. -/
def hintsAt (pc : ℕ) : List (ℕ × List Prover.Exec.Hint) → List Prover.Exec.Hint × List (ℕ × List Prover.Exec.Hint)
  | (p, l) :: hs => bif Nat.beq p pc then (l, hs) else ([], (p, l) :: hs)
  | [] => ([], [])

/-- **Arrivals `as` merged into the pending ones `l`** by offset in one pass: an arrival before the pending ones at
its offset or later, the arrivals left once `l` is passed after it. -/
def mergeP (as : List (ℕ × Zip)) : List (ℕ × Zip) → List (ℕ × Zip) :=
  List.rec (motive := fun _ ↦ List (ℕ × Zip) → List (ℕ × Zip)) (fun l ↦ l)
    (fun a as ih l ↦ List.rec (motive := fun _ ↦ List (ℕ × Zip)) (a :: as)
      (fun b l' r ↦ bif Nat.blt b.1 a.1 then b :: r else a :: ih (b :: l')) l) as

/-- The arrivals at offset `i` in front, and the rest. -/
def spanP (i : ℕ) (l : List (ℕ × Zip)) : List (ℕ × Zip) × List (ℕ × Zip) :=
  List.rec (motive := fun _ ↦ List (ℕ × Zip) × List (ℕ × Zip)) ([], [])
    (fun a l r ↦ bif Nat.beq a.1 i then (match r with | (h, t) => (a :: h, t)) else ([], a :: l)) l

/-- **The pass's state** at offset `i`: the hints from it, the zipper falling in, the arrivals
pending, and the table jumps registered. -/
structure St where
  i : ℕ
  hs : List (ℕ × List Prover.Exec.Hint)
  cur : Option Zip
  pend : List (ℕ × Zip)
  tabs : List (ℕ × Zip × ℕ)

/-- The least offset of arrivals. -/
def minOff (tg : List (ℕ × Zip)) : ℕ := tg.foldr (fun p m ↦ Nat.min p.1 m) (2 ^ 64)

/-- A `match`'s table jump at offset `i`, the zipper `z`, through the table at `base`, to the
arrivals `tg`, registered (not a forward jump in the frame). -/
noncomputable def tabReg (X : AlignCtx) (i : ℕ) (ins : OffsetInstruction) (z : Zip) (tg : List (ℕ × Zip))
    (tabs : List (ℕ × Zip × ℕ)) : List (ℕ × Zip × ℕ) :=
  match ins, z.cur, tg with
  | .jump oc od of, .match_ _ _ :: _, _ :: _ => bif fwdJ X i oc od of then tabs else
    match getF X.arms od with
    | some a => (a.2, z, minOff tg) :: tabs
    | none => tabs
  | _, _, _ => tabs

/-- The arrivals at an offset have the cursor of `c`. -/
def allKey (here : List (ℕ × Zip)) (c : Zip) : Bool := here.all fun p ↦ Zip.keyEq p.2 c

/-- The pass's end: no fall-through past the code and nothing pending. -/
def alignEnd (st : St) (acc : List (ℕ × Zip)) : Option (List (ℕ × Zip)) :=
  bif st.cur.isNone && st.pend.isEmpty then some acc else none

/-! ## Windows

A long function's pass (the pairing's, `CoreMode/PairSlice.lean`) is checked in windows of offsets, each over the
hints its offsets consume. A state is named by its cursors (`KSt`: the offset, the cursor falling in, the arrivals
pending), each zipper rebuilt from the body (`zipOf`), its hints given apart. -/

/-- The enclosing levels of a cursor with their statements after them. -/
def zUp (body : List Stmt) : List (ℕ × ℕ) → List (ℕ × ℕ × List Stmt)
  | [] => []
  | (k', c) :: up => (k', c, (blockAt body up).drop (k' + 1)) :: zUp body up

/-- **The zipper of a cursor.** -/
def zipOf (body : List Stmt) (up : List (ℕ × ℕ)) (k : ℕ) : Zip := ⟨zUp body up, k, (blockAt body up).drop k⟩

/-- `l.drop n`, by the recursor on the count (`dropC_eq`): `dropC l (n + 1)` is the tail of `dropC l n`, a term the
kernel's cache shares between the counts a check reads (a window's pending arms of one `match`). -/
def dropC {α : Type} (l : List α) (n : ℕ) : List α :=
  Nat.rec (motive := fun _ ↦ List α) l (fun _ r ↦ List.rec (motive := fun _ ↦ List α) [] (fun _ t _ ↦ t) r) n

/-- `l.getD n d`, by the recursors (`getR_eq`), through `dropC`. -/
def getR {α : Type} (l : List α) (n : ℕ) (d : α) : α :=
  List.rec (motive := fun _ ↦ α) d (fun a _ _ ↦ a) (dropC l n)

/-- `blockAt`, a `match`'s arm read by the recursors (`blockAtR_eq`). -/
def blockAtR (body : List Stmt) (up : List (ℕ × ℕ)) : List Stmt :=
  List.rec (motive := fun _ ↦ List Stmt) body (fun e _ r ↦ match r.getD e.1 default with
    | .ite _ z n => bif Nat.beq e.2 0 then z else n
    | .match_ _ arms => getR arms e.2 []
    | _ => []) up

/-- **`zipOf` for the kernel** (`zipOfR_eq`): a window's start names its pending arrivals' zippers by their
cursors, each `match`'s arm read by the recursors, not by `List.getD`'s compiled recursion. -/
def zipOfR (body : List Stmt) (up : List (ℕ × ℕ)) (k : ℕ) : Zip :=
  ⟨List.rec (motive := fun _ ↦ List (ℕ × ℕ × List Stmt)) [] (fun e up r ↦ (e.1, e.2, (blockAtR body up).drop
    (Nat.succ e.1)) :: r) up, k, (blockAtR body up).drop k⟩

/-- **A pass state by its cursors**: the offset, the cursor falling in, the arrivals pending. -/
structure KSt where
  i : ℕ
  cur : Option Cur
  pend : List (ℕ × Cur)
  tabs : List (ℕ × Cur × ℕ)
  deriving DecidableEq

/-- The state a `KSt` names, its hints `hs`. -/
def stOfK (body : List Stmt) (hs : List (ℕ × List Prover.Exec.Hint)) (K : KSt) : St :=
  ⟨K.i, hs, K.cur.map (fun c ↦ zipOfR body c.1 c.2), K.pend.map (fun p ↦ (p.1, zipOfR body p.2.1 p.2.2)),
    K.tabs.map fun t ↦ (t.1, zipOfR body t.2.1.1 t.2.1.2, t.2.2)⟩

/-- The length of `l` plus `n`, by a tail call the kernel runs in a loop. -/
def lenTR {α : Type} : List α → ℕ → ℕ
  | [], n => n
  | _ :: l, n => natSeq (Nat.succ n) fun n ↦ lenTR l n

/-- The name of a state. -/
def keyOfSt (st : St) : KSt :=
  ⟨st.i, st.cur.map Zip.key, st.pend.map (fun p ↦ (p.1, p.2.key)),
    st.tabs.map fun t ↦ (t.1, t.2.1.key, t.2.2)⟩

/-- **The checks on a function's context and advice**: its cells fit, its advice starts at its entry, by increasing pcs. -/
noncomputable def alignPre (X : AlignCtx) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  X.locOk && Nat.beq d.1 X.entry && pcsUp d.2.2 && d.2.2.all (fun p ↦ Nat.ble X.entry p.1)

/-- The pcs of `l` increase from `p`, by the recursor. -/
noncomputable def pcsFrom (l : List (ℕ × List Prover.Exec.Hint)) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) (fun a _ r p ↦ andB (Nat.blt p a.1) (r a.1)) l

/-- `alignPre` by the recursors (`alignPreK_eq`), for the kernel. -/
noncomputable def alignPreK (X : AlignCtx) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  X.locOk && Nat.beq d.1 X.entry &&
    List.rec (motive := fun _ ↦ Bool) true (fun a l _ ↦ pcsFrom l a.1) d.2.2 &&
    List.rec (motive := fun _ ↦ Bool) true (fun p _ r ↦ andB (Nat.ble X.entry p.1) r) d.2.2

end

public section

open LeanVM.Guest.Exec (natSeq_eq)

/-- **An entry of a table built from a list is one of the list's.** -/
theorem getF_trieOf {α : Type} {l : List (ℕ × α)} {k : ℕ} {v : α} (h : getF (trieOf l) k = some v) :
    (k, v) ∈ l :=
  (Check.trieGo_get l .nil h).resolve_right fun h ↦ by simp [Check.getF_eq, Exec.Trie.get] at h

theorem packGoK_cons (c : ℕ) (cs : List ℕ) (j acc : ℕ) : packGoK (c :: cs) j acc =
    natSeq (Nat.add acc (Nat.shiftLeft c (Nat.mul cellBits j))) fun a ↦
      Bool.rec (natSeq (Nat.succ j) fun j ↦ packGoK cs j a) (a :: packGoK cs 0 0) (Nat.beq j 63) := rfl

theorem packGoK_eq : ∀ (l : List ℕ) (j acc : ℕ), packGoK l j acc = packGo l j acc
  | [], _, _ => rfl
  | c :: cs, j, acc => by
    rw [packGoK_cons, natSeq_eq]
    simp only [packGo, natSeq_eq]
    cases Nat.beq j 63
    · exact packGoK_eq cs _ _
    · exact congrArg (_ :: ·) (packGoK_eq cs 0 0)

theorem locOkK_eq : ∀ l : List ℕ, locOkK l = l.all (fun c ↦ Nat.blt c (2 ^ cellBits))
  | [] => rfl
  | c :: l => by
    show andB (Nat.blt c 1048576) (locOkK l) = _
    rw [locOkK_eq l, List.all_cons, show (2 : ℕ) ^ cellBits = 1048576 from rfl]
    cases Nat.blt c 1048576 <;> rfl

private theorem andB_eq (b r : Bool) : andB b r = (b && r) := by cases b <;> rfl

private theorem pcsFrom_eq : ∀ (l : List (ℕ × List Prover.Exec.Hint)) (a : ℕ × List Prover.Exec.Hint),
    pcsFrom l a.1 = pcsUp (a :: l)
  | [], _ => rfl
  | b :: l, a => by
    show andB (Nat.blt a.1 b.1) (pcsFrom l b.1) = _
    rw [andB_eq, pcsFrom_eq l b, pcsUp]
    congr 1

private theorem pcsUpK_eq : ∀ l : List (ℕ × List Prover.Exec.Hint),
    List.rec (motive := fun _ ↦ Bool) true (fun a l _ ↦ pcsFrom l a.1) l = pcsUp l
  | [] => rfl
  | a :: l => pcsFrom_eq l a

private theorem entryAllK_eq (e : ℕ) : ∀ l : List (ℕ × List Prover.Exec.Hint),
    List.rec (motive := fun _ ↦ Bool) true (fun p _ r ↦ andB (Nat.ble e p.1) r) l = l.all (fun p ↦ Nat.ble e p.1)
  | [] => rfl
  | p :: l => by
    show andB _ (List.rec (motive := fun _ ↦ Bool) true (fun p _ r ↦ andB (Nat.ble e p.1) r) l) = _
    rw [andB_eq, entryAllK_eq e l, List.all_cons]

theorem alignPreK_eq (X : AlignCtx) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : alignPreK X d = alignPre X d := by
  rw [alignPreK, pcsUpK_eq, entryAllK_eq]; rfl

theorem AlignCtx.seq_eq {β : Type} (X : AlignCtx) (k : AlignCtx → β) : X.seq k = k X := by
  obtain ⟨loc, locOk, extra, entry, main, stat, sites, arms, pows, jt, ents, halt, len, fuel⟩ := X
  simp only [AlignCtx.seq, Exec.Trie.seq_eq, Exec.natSeq_eq]

end

end LeanVM.Guest.Bridge
