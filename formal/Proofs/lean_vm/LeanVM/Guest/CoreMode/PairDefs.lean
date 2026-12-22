/-
  LeanVM.Guest.CoreMode.PairDefs

  The core route's order-aware pairing: the alignment pass with the heap events consumed in order,
  each `DEREF` of a `load` at its pc, checked against the oracle of the pcs whose `DEREF` reads a
  cell the heap certificate proves written.
-/

module

public import LeanVM.Guest.Bridge.AlignDefs
public import LeanVM.Guest.CoreMode.Defs

/-!
# The order-aware pairing

The heap check (`heapOk`) proves each read of a path written by the events before it; the frame walk (`frameOk`) needs to know, at a `DEREF` of mode `cell`, whether the heap cell it reads is one of them. The pairing ties the two: a forward pass over the code (its zippers, states, tables and names `Bridge/AlignDefs.lean`'s) pairing the code's flow hints, branches, table jumps, call sites and returns with body positions, each offset's position also past exactly the heap events whose instructions have run. The hint bridge reads its positions too (`PairSpec.align`).

* The normalization takes a stop predicate (`normG`). After every step it stops at the flow hints and at every `load` (`stopL`), so the position's head at an instruction is the next heap event. Before a flow hint, before a jump by the head statement and before a `KECCAK` it skips the reads too (`stopS`, a `load` the certificate names as a read, `isRead`): a read whose cells the compiler shares with an earlier `load` has no `DEREF` of its own, and a read's cell is written before it (`heapOk_sound`), so passing it early writes nothing new. A read at frame run cells (`HCert.far`, `isFarRead`) is never passed: its cell is written by the frame walk's state at its own `DEREF`.
* A `DEREF o1 o2 o3 .cell` consumes the head `load d p off` at its cells (`locAt p = o1`, `off = o2`, `locAt d = o3`), reads before it skipped (`scan`); with none, the position stays (range checks, `touch`, plumbing). A `KECCAK` consumes its atom, reads before it skipped (`keccakStep`).
* At each offset reached the oracle is checked (`kindOk`): a consumed read's offset is in `O` and not in `S`, a consumed store's in `S` and not in `O`, any other offset in neither, but a `DEREF` reading the jump table (`jtd`), which consumes nothing, may be in `O`. `O` and `S` are data.

The pass (`headStepH`, `jumpStepH`, `stepIH`, `pairGo`) is checked in windows from named states for a long function over slices of the code.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Bridge
open LeanVM.Guest.Exec (Trie natSeq)
open LeanVM.Guest.Check (getF)

@[expose] public section

/-! ## Heap events -/

/-- A `load` atom. -/
def isLoad : Atom → Bool
  | .load .. => true
  | _ => false

/-- **A read**: a `load` the reads `R` (`HCert.readT`) name. -/
noncomputable def isRead (R : Trie (List (ℕ × ℕ × Wit))) : Atom → Bool
  | .load d p off => (readWitT R d p off).isSome
  | _ => false

/-- A `KECCAK` atom. -/
def isKeccak : Atom → Bool
  | .keccak .. => true
  | _ => false

/-- The events the pairing stops at: flow hints, `load`s and `KECCAK`s (each consumed by its instruction). -/
def stopL (a : Atom) : Bool := flowAtom a || isLoad a || isKeccak a

/-- **A read at frame run cells**: a `load` into a value the certificate lists (`HCert.far`, by number `F`). -/
def isFarRead (F : List ℕ) : Atom → Bool
  | .load d _ _ => F.any (Nat.beq d.idx)
  | _ => false

/-- The events a read cannot pass: flow hints, stores, `KECCAK`s and reads at frame run cells. -/
noncomputable def stopS (R : Trie (List (ℕ × ℕ × Wit))) (F : List ℕ) (a : Atom) : Bool :=
  flowAtom a || (isLoad a && !isRead R a) || isKeccak a || isFarRead F a

/-! ## The normalization -/

/-- One step of the normalization stopping at `stop`, `r` the rest of it. -/
def normStepG (stop : Atom → Bool) (r : Zip → Option Zip) : Zip → Option Zip
  | ⟨up, k, s :: ss⟩ => match s with
    | .atom a => bif stop a then some ⟨up, k, s :: ss⟩ else natSeq (Nat.succ k) fun k ↦ r ⟨up, k, ss⟩
    | _ => some ⟨up, k, s :: ss⟩
  | ⟨[], k, []⟩ => some ⟨[], k, []⟩
  | ⟨(k', _, ss) :: up, _, []⟩ => natSeq (Nat.succ k') fun k ↦ r ⟨up, k, ss⟩

/-- **The zipper normalized**, within `f` steps: finished blocks popped, atoms `stop` rejects
skipped. -/
def normG (stop : Atom → Bool) (f : ℕ) : Zip → Option Zip :=
  Nat.rec (motive := fun _ ↦ Zip → Option Zip) (fun _ ↦ none) (fun _ r ↦ normStepG stop r) f

/-! ## The context -/

/-- **What the pairing reads**: the alignment's context, the reads by word, the oracle `O` (offsets
of the reads' `DEREF`s) and the stores' offsets `S`, each a set of bits (`bitsT`). -/
structure PairCtx where
  X : AlignCtx
  R : Trie (List (ℕ × ℕ × Wit))
  /-- The values read at frame run cells (`HCert.farK`). -/
  F : List ℕ
  O : ℕ
  S : ℕ

/-- A trie of offsets holds `i`. -/
noncomputable def hasP (t : Trie Unit) (i : ℕ) : Bool := (getF t i).isSome

/-- Bit `i` of `s` is set: a test the kernel computes in a few native steps, where a trie's walks a path. -/
def hasB (s i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight s i) 1) 1

/-- **A trie of offsets as a set of bits**: the bit `b + m·k` set for each key `k` (`Trie.get`'s layout: `0` at the
root, `2k + 1` and `2k + 2` at key `k` of the left and right children). -/
noncomputable def bitsT (t : Trie Unit) : ℕ → ℕ → ℕ :=
  Trie.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun _ _ ↦ 0)
    (fun v _ _ bl br b m ↦ Nat.lor (Nat.lor (Option.casesOn (motive := fun _ ↦ ℕ) v 0 fun _ ↦ Nat.pow 2 b)
      (bl (Nat.add b m) (Nat.mul 2 m))) (br (Nat.add b (Nat.mul 2 m)) (Nat.mul 2 m))) t

/-- A list of offsets as a trie. -/
noncomputable def offsT (l : List ℕ) : Trie Unit := trieOf (l.map fun o ↦ (o, ()))

namespace PairCtx

variable (P : PairCtx)

/-- The context from the alignment's, a heap certificate and the oracle. -/
noncomputable def ofH (X : AlignCtx) (H : HCert) (O S : Trie Unit) : PairCtx :=
  ⟨X, H.readT, H.farK, bitsT O 0 1, bitsT S 0 1⟩

/-- `k P`, the context evaluated first. -/
def seq {β : Type} (k : PairCtx → β) : β :=
  P.X.seq fun X ↦ P.R.seq fun R ↦ natSeq P.O fun O ↦ natSeq P.S fun S ↦ k ⟨X, R, P.F, O, S⟩

/-- The normalization after a step: to the next heap event. -/
noncomputable def nL : Zip → Option Zip := normG stopL P.X.fuel

/-- The normalization before a hint or a jump: past the reads. -/
noncomputable def nS : Zip → Option Zip := normG (stopS P.R P.F) P.X.fuel

/-- **The oracle at offset `i`**: a consumed read (`some true`) in `O` only, a consumed store
(`some false`) in `S` only, nothing in neither. -/
noncomputable def kindOk (i : ℕ) : Option Bool → Bool
  | some true => hasB P.O i && !hasB P.S i
  | some false => !hasB P.O i && hasB P.S i
  | none => !hasB P.O i && !hasB P.S i

end PairCtx

/-! ## The pass -/

/-- The zippers of a `match`'s arms from `j` on, at their targets from slot `base + j`, each arm entered as
it is walked. -/
noncomputable def armZsH (P : PairCtx) (i : ℕ) (z : Zip) (ss : List Stmt) (base : ℕ) :
    ℕ → List (List Stmt) → Option (List (ℕ × Zip))
  | _, [] => some []
  | j, a :: as => match getF P.X.jt (Nat.add base j), P.nL ⟨(z.k, j, ss) :: z.up, 0, a⟩ with
    | some t, some c => match P.X.fwdOff i t, natSeq (Nat.succ j) fun j ↦ armZsH P i z ss base j as with
      | some o, some l => some ((o, c) :: l)
      | _, _ => none
    | _, _ => none

/-- **A jump by the head statement**: its cells, and its successors at the sides they enter, normalized. -/
noncomputable def headStepH (P : PairCtx) (i oc od of : ℕ) (tabs : List (ℕ × Zip × ℕ)) (z : Zip) :
    Option (Option Zip × List (ℕ × Zip)) :=
  match z.cur with
  | s@(.ite c _ _) :: ss =>
    bif Nat.beq (P.X.locAt c.idx) oc && P.X.selfAt of then
      match P.X.pcAt od, P.nL (z.enter s ss 0), P.nL (z.enter s ss 1) with
      | some t, some cz, some cn => (P.X.fwdOff i t).map fun o ↦ (some cz, [(o, cn)])
      | _, _, _ => none
    else none
  | .match_ x arms :: ss =>
    bif P.X.nzAt oc && P.X.selfAt of then
      match getF P.X.arms od with
      | some a => bif Nat.beq a.1 x.idx then
          bif tabHit tabs a.2 z i then some (none, []) else (armZsH P i z ss a.2 0 arms).map fun l ↦ (none, l)
        else none
      | none => none
    else none
  | .call f args rets :: ss =>
    match P.X.siteAt of args rets, P.X.pcAt od, P.nL (z.next ss) with
    | some s, some t, some c =>
      bif P.X.nzAt oc && P.X.entOk t f then (P.X.fwdOff i s.r).map fun o ↦ (none, [(o, c)]) else none
    | _, _, _ => none
  | .callIf c f args :: ss =>
    bif Nat.beq (P.X.locAt c.idx) oc then
      match P.X.pcAt od, P.nL (z.next ss) with
      | some t, some ca =>
        bif P.X.entOk t f then
          bif P.X.nextAt of then
            bif retNil ca.pos then some (some ca, []) else none
          else match P.X.siteAt of args [] with
            | some s => bif Nat.beq s.r (P.X.entry + i + 1) then some (some ca, []) else none
            | none => none
        else none
      | _, _ => none
    else none
  | .dispatch _ _ args rets :: ss =>
    match P.X.siteAt of args rets, P.nL (z.next ss) with
    | some s, some c =>
      bif P.X.nzAt oc && Nat.beq s.tgt od && !Nat.beq od 0 then (P.X.fwdOff i s.r).map fun o ↦ (none, [(o, c)])
      else none
    | _, _ => none
  | .ret _ :: _ =>
    bif P.X.main then
      bif P.X.nzAt oc && P.X.selfAt of && P.X.pcAt od == some P.X.halt then some (none, []) else none
    else bif P.X.nzAt oc && Nat.beq od 0 && Nat.beq of 1 then some (none, []) else none
  | _ => none

/-- **A `JUMP oc od of` at offset `i`**, the zipper `z`, `zs` the same past its reads: never taken
or a forward jump in the frame from `z`, else by the head statement of `zs`. -/
noncomputable def jumpStepH (P : PairCtx) (i oc od of : ℕ) (tabs : List (ℕ × Zip × ℕ)) (z zs : Zip) :
    Option (Option Zip × List (ℕ × Zip)) :=
  bif P.X.zeroAt oc then some (some z, []) else
  bif fwdJ P.X i oc od of then (P.X.pcAt od).bind fun t ↦ (P.X.fwdOff i t).map fun o ↦ (none, [(o, z)])
  else headStepH P i oc od of tabs zs

/-- One hint at an offset, `r` the rest: a flow hint consumes the head flow hint atom past the
reads, compiling it. -/
noncomputable def hintStepH (P : PairCtx) (r : Zip → Option Zip) (h : Prover.Exec.Hint) (z : Zip) : Option Zip :=
  bif isaFlowHint h then
    (P.nS z).bind fun z ↦ match z.cur with
      | .atom (.hint hc) :: ss => bif compiles P.X.locAt hc h then (P.nL (z.next ss)).bind r else none
      | _ => none
  else r z

/-- The flow hints at an offset consume their atoms in turn. -/
noncomputable def hintsStepH (P : PairCtx) (hs : List Prover.Exec.Hint) : Zip → Option Zip :=
  List.rec (motive := fun _ ↦ Zip → Option Zip) some (fun h _ r ↦ hintStepH P r h) hs

/-- A `load`'s cells are a `DEREF`'s. -/
noncomputable def cellsAt (X : AlignCtx) (o1 o2 o3 : ℕ) (d p : V) (off : ℕ) : Bool :=
  Nat.beq (X.locAt p.idx) o1 && Nat.beq off o2 && Nat.beq (X.locAt d.idx) o3

/-- A site's target cell is `o`; `d` of no site. -/
def siteTgt (d : Bool) (o : ℕ) : Option B2C.Site → Bool
  | some s => Nat.beq s.tgt o
  | none => d

/-- Some call site's dispatch target cell is `o3` (`Site.tgt`). -/
noncomputable def tgtIn (o3 : ℕ) (t : Trie B2C.Site) : Bool :=
  Trie.rec (motive := fun _ ↦ Bool) false (fun v _ _ al ar ↦ siteTgt false o3 v || al || ar) t

/-- **A `DEREF o1 o2 o3` reading the jump table**: its word cell a table jump's target cell (`arms`), its
offset the table's base, its pointer cell the selector's; or its word cell a dispatch's target cell, not
`0` (its offset and pointer cell checked at its dispatch, `jtdGo`). -/
noncomputable def jtd (X : AlignCtx) (o1 o2 o3 : ℕ) : Bool :=
  match getF X.arms o3 with
  | some a => Nat.beq a.2 o2 && Nat.beq (X.locAt a.1) o1
  | none => !Nat.beq o3 0 && tgtIn o3 X.sites

/-- One step of a `DEREF`'s scan, `r` the rest: the head `load` at its cells consumed, a read before
it skipped. -/
noncomputable def scanStep (P : PairCtx) (o1 o2 o3 : ℕ) (r : Zip → Option (Zip × Bool)) (z : Zip) :
    Option (Zip × Bool) :=
  match z.cur with
  | .atom (.load d p off) :: ss =>
    bif cellsAt P.X o1 o2 o3 d p off then (P.nL (z.next ss)).map fun z' ↦ (z', isRead P.R (.load d p off))
    else bif !stopS P.R P.F (.load d p off) then (P.nL (z.next ss)).bind r else none
  | _ => none

/-- **A `DEREF`'s scan** within `f` steps: the position past the `load` it consumes, and whether
that is a read. -/
noncomputable def scan (P : PairCtx) (o1 o2 o3 : ℕ) (f : ℕ) : Zip → Option (Zip × Bool) :=
  Nat.rec (motive := fun _ ↦ Zip → Option (Zip × Bool)) (fun _ ↦ none) (fun _ r ↦ scanStep P o1 o2 o3 r) f

/-- Values at the cells from `out + j` on, `loc` the cell of a value number. -/
def outsAt (loc : ℕ → ℕ) (out : ℕ) : ℕ → List V → Bool
  | _, [] => true
  | j, v :: vs => Nat.beq (loc v.idx) (out + j) && outsAt loc out (j + 1) vs

/-- **A `KECCAK`'s atom**: the flags `f`, its `f.written` outputs at the cells from `out` (`loc` the cell of a value
number). -/
def keccakHead (loc : ℕ → ℕ) (out : ℕ) (f : KeccakFlags) : Atom → Bool
  | .keccak _ outs f' => decide (f' = f) && Nat.beq outs.length f.written && outsAt loc out 0 outs
  | _ => false

/-- **A `KECCAK`'s step** from `z`: its atom at the head consumed, the position past it normalized by `n`. -/
def keccakStep (loc : ℕ → ℕ) (n : Zip → Option Zip) (out : ℕ) (f : KeccakFlags) (z : Zip) : Option Zip :=
  match z.cur with
  | .atom a :: ss => bif keccakHead loc out f a then n (z.next ss) else none
  | _ => none

/-- **An instruction other than a `JUMP`** at offset `i`, from `z`: a `DEREF` of mode `cell`
consumes the `load` its scan finds, if any; the oracle agrees; a `KECCAK` consumes its atom at the head past the reads
(`nS`: a read whose cells the compiler shares with an earlier `load` has no `DEREF` of its own). -/
noncomputable def plainStep (P : PairCtx) (i : ℕ) (ins : OffsetInstruction) (z : Zip) : Option Zip :=
  match ins with
  | .deref o1 o2 o3 .cell => match scan P o1 o2 o3 P.X.fuel z with
    | some (z', b) => bif P.kindOk i (some b) then some z' else none
    | none => bif P.kindOk i none || (jtd P.X o1 o2 o3 && !hasB P.S i) then some z else none
  | .keccak _ _ _ _ _ _ _ out _ _ f => bif P.kindOk i none then (P.nS z).bind (keccakStep P.X.locAt P.nL out f) else none
  | _ => bif P.kindOk i none then some z else none

/-- Offset `i` reached with zipper `c`, normalized before its hints `h1`, to offset `i'` with the
hints `hs'`, the arrivals `rest` pending; with what it records. -/
noncomputable def visitH (P : PairCtx) (ins : OffsetInstruction) (i i' : ℕ) (h1 : List Prover.Exec.Hint)
    (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) (c : Zip) :
    Option (St × Option (ℕ × Zip)) :=
  ((P.nL c).bind (hintsStepH P h1)).bind fun z ↦ match ins with
    | .jump oc od of => bif P.kindOk i none then
        (P.nS z).bind fun zs ↦ (jumpStepH P i oc od of tabs z zs).map fun r ↦
          (⟨i', hs', r.1, mergeP r.2 rest, tabReg P.X i (.jump oc od of) zs r.2 tabs⟩, some (i, c))
      else none
    | _ => (plainStep P i ins z).map fun z' ↦ (⟨i', hs', some z', rest, tabs⟩, some (i, c))

/-- **One offset of the pass** from the state's fields: the zipper falling in, or else the first arrival
pending. -/
noncomputable def stepIK (P : PairCtx) (ins : OffsetInstruction) (i : ℕ) (hs : List (ℕ × List Prover.Exec.Hint))
    (cur : Option Zip) (pend : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) : Option (St × Option (ℕ × Zip)) :=
  natSeq (Nat.succ i) fun i' ↦
  match spanP i pend, hintsAt (Nat.add P.X.entry i) hs with
  | (here, rest), (h1, hs') =>
    match cur, here with
    | some c, _ => bif allKey here c then visitH P ins i i' h1 hs' rest tabs c else none
    | none, [] => some (⟨i', hs', none, rest, tabs⟩, none)
    | none, p :: _ => bif allKey here p.2 then visitH P ins i i' h1 hs' rest tabs p.2 else none

/-- **One offset of the pass**, the state taken apart first: a field it does not change is handed on as it is,
not as a projection of the state before. -/
noncomputable def stepIH (P : PairCtx) (ins : OffsetInstruction) : St → Option (St × Option (ℕ × Zip))
  | ⟨i, hs, cur, pend, tabs⟩ => stepIK P ins i hs cur pend tabs

theorem stepIH_eqK (P : PairCtx) (ins : OffsetInstruction) (st : St) :
    stepIH P ins st = stepIK P ins st.i st.hs st.cur st.pend st.tabs := by
  cases st; rfl

/-- **The forward pass** over the instructions from the state's offset, recording each offset
reached with its zipper. -/
noncomputable def pairGo (P : PairCtx) (code : List OffsetInstruction) :
    St → List (ℕ × Zip) → Option (St × List (ℕ × Zip)) :=
  List.rec (motive := fun _ ↦ St → List (ℕ × Zip) → Option (St × List (ℕ × Zip))) (fun st acc ↦ some (st, acc))
    (fun ins _ r st acc ↦ (stepIH P ins st).bind fun p ↦ r p.1 (p.2.toList ++ acc)) code

/-! ## The pass for the kernel

The pass as the kernel runs it (`pairGoK`, equal to `pairGo` by `pairGoK_eq`, `PairKEq.lean`): one small definition a
case, dispatched by the recursors (`Zip.rec`, `Stmt.casesOn`, `Atom.casesOn`, `OffsetInstruction.casesOn`) and
branching by `Bool.rec` on raw `Nat` tests, so that a step instantiates only the case it takes, and no `match`,
`Option.bind` or `cond` is unfolded on the way. -/


/-- `!hasB O i && !hasB S i` by the recursor. -/
noncomputable def kindNoneK (P : PairCtx) (i : ℕ) : Bool := Bool.rec (Bool.rec true false (hasB P.S i)) false (hasB P.O i)

noncomputable def stopLK (a : Atom) : Bool :=
  Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ ↦ false)
    (fun _ _ _ ↦ true) (fun _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false) (fun _ _ ↦ false)
    (fun _ _ _ ↦ true) (fun _ _ ↦ false) (fun h ↦ coreFlow h) (fun _ _ ↦ false)

noncomputable def normNextK (r : Zip → Option Zip) (up : List (ℕ × ℕ × List Stmt)) (ss : List Stmt) (k : ℕ) : Option Zip :=
  r ⟨up, k, ss⟩

noncomputable def normAtomK (stop : Atom → Bool) (r : Zip → Option Zip) (up : List (ℕ × ℕ × List Stmt)) (k : ℕ) (s : Stmt)
    (ss : List Stmt) (a : Atom) : Option Zip :=
  Bool.rec (natSeq (Nat.succ k) (normNextK r up ss)) (some ⟨up, k, s :: ss⟩) (stop a)

noncomputable def normPopK (r : Zip → Option Zip) (k : ℕ) (up : List (ℕ × ℕ × List Stmt)) : Option Zip :=
  List.rec (motive := fun _ ↦ Option Zip) (some ⟨[], k, []⟩)
    (fun e up' _ ↦ Prod.rec (motive := fun _ ↦ Option Zip) (fun k' p ↦ natSeq (Nat.succ k') (normNextK r up' p.2)) e) up

noncomputable def normStepK (stop : Atom → Bool) (r : Zip → Option Zip) (z : Zip) : Option Zip :=
  Zip.rec (motive := fun _ ↦ Option Zip) (fun up k cur ↦ List.rec (motive := fun _ ↦ Option Zip) (normPopK r k up)
    (fun s ss _ ↦ Stmt.casesOn (motive_1 := fun _ ↦ Option Zip) s (fun a ↦ normAtomK stop r up k s ss a)
      (fun _ _ _ ↦ some ⟨up, k, s :: ss⟩) (fun _ _ ↦ some ⟨up, k, s :: ss⟩) (fun _ _ _ ↦ some ⟨up, k, s :: ss⟩)
      (fun _ _ _ ↦ some ⟨up, k, s :: ss⟩) (fun _ _ _ _ ↦ some ⟨up, k, s :: ss⟩) (fun _ ↦ some ⟨up, k, s :: ss⟩)) cur) z

noncomputable def normK (stop : Atom → Bool) (f : ℕ) : Zip → Option Zip :=
  Nat.rec (motive := fun _ ↦ Zip → Option Zip) (fun _ ↦ none) (fun _ r ↦ normStepK stop r) f

noncomputable def allKeyK (here : List (ℕ × Zip)) (c : Zip) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ ih ↦ Bool.rec false ih (Zip.keyEq p.2 c)) here


noncomputable def plainV (v : V) : Bool := List.rec (motive := fun _ ↦ Bool) (Nat.beq v.tag 0) (fun _ _ _ ↦ false) v.path

noncomputable def findReadB (p off : ℕ) (l : List (ℕ × ℕ × Wit)) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun e _ r ↦ Bool.rec r true (Bool.rec false (Nat.beq off e.2.1) (Nat.beq p e.1))) l

noncomputable def isReadK (R : Trie (List (ℕ × ℕ × Wit))) (d p : V) (off : ℕ) : Bool :=
  Bool.rec false (Bool.rec false (Option.rec (motive := fun _ ↦ Bool) false (findReadB p.idx off) (getF R d.idx)) (plainV p))
    (plainV d)

noncomputable def isFarK (F : List ℕ) (d : V) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun k _ r ↦ Bool.rec r true (Nat.beq d.idx k)) F

noncomputable def stopSK (R : Trie (List (ℕ × ℕ × Wit))) (F : List ℕ) (a : Atom) : Bool :=
  Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ ↦ false)
    (fun d p off ↦ Bool.rec true (isFarK F d) (isReadK R d p off)) (fun _ _ ↦ false) (fun _ _ _ ↦ false) (fun _ _ _ _ _ ↦ false)
    (fun _ _ ↦ false) (fun _ _ _ ↦ true) (fun _ _ ↦ false) (fun h ↦ coreFlow h) (fun _ _ ↦ false)

/-- `AlignCtx.locAt` by the recursors. -/
noncomputable def locAtK (X : AlignCtx) (i : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ)
    (Option.rec (motive := fun _ ↦ ℕ) 0 (fun ch ↦ digit ch (Nat.mod i 64)) (getF X.loc (Nat.div i 64)))
    (fun p _ r ↦ Bool.rec r p.2 (Nat.beq i p.1)) X.extra

noncomputable def cellsAtK (X : AlignCtx) (o1 o2 o3 : ℕ) (d p : V) (off : ℕ) : Bool :=
  Bool.rec false (Bool.rec false (Nat.beq (locAtK X d.idx) o3) (Nat.beq off o2)) (Nat.beq (locAtK X p.idx) o1)

noncomputable def zNext (up : List (ℕ × ℕ × List Stmt)) (k : ℕ) (ss : List Stmt) : Zip := natSeq (Nat.succ k) fun k ↦ ⟨up, k, ss⟩

noncomputable def scanLoadK (P : PairCtx) (o1 o2 o3 : ℕ) (r : Zip → Option (Zip × Bool)) (up : List (ℕ × ℕ × List Stmt))
    (k : ℕ) (ss : List Stmt) (d p : V) (off : ℕ) : Option (Zip × Bool) :=
  Bool.rec (Bool.rec none (Option.rec (motive := fun _ ↦ Option (Zip × Bool)) none r (normK stopLK P.X.fuel (zNext up k ss)))
      (Bool.rec false (Bool.rec true false (isFarK P.F d)) (isReadK P.R d p off)))
    (Option.rec (motive := fun _ ↦ Option (Zip × Bool)) none (fun z' ↦ some (z', isReadK P.R d p off))
      (normK stopLK P.X.fuel (zNext up k ss))) (cellsAtK P.X o1 o2 o3 d p off)

noncomputable def scanStepK (P : PairCtx) (o1 o2 o3 : ℕ) (r : Zip → Option (Zip × Bool)) (z : Zip) : Option (Zip × Bool) :=
  Zip.rec (motive := fun _ ↦ Option (Zip × Bool)) (fun up k cur ↦ List.rec (motive := fun _ ↦ Option (Zip × Bool)) none
    (fun s ss _ ↦ Stmt.casesOn (motive_1 := fun _ ↦ Option (Zip × Bool)) s
      (fun a ↦ Atom.casesOn (motive := fun _ ↦ Option (Zip × Bool)) a (fun _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ _ ↦ none)
        (fun _ _ ↦ none) (fun d p off ↦ scanLoadK P o1 o2 o3 r up k ss d p off) (fun _ _ ↦ none) (fun _ _ _ ↦ none)
        (fun _ _ _ _ _ ↦ none) (fun _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ ↦ none) (fun _ ↦ none) (fun _ _ ↦ none))
      (fun _ _ _ ↦ none) (fun _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ _ _ ↦ none) (fun _ ↦ none)) cur) z

noncomputable def scanK (P : PairCtx) (o1 o2 o3 : ℕ) (f : ℕ) : Zip → Option (Zip × Bool) :=
  Nat.rec (motive := fun _ ↦ Zip → Option (Zip × Bool)) (fun _ ↦ none) (fun _ r ↦ scanStepK P o1 o2 o3 r) f

noncomputable def kindK (P : PairCtx) (i : ℕ) (b : Bool) : Bool :=
  Bool.rec (Bool.rec (hasB P.S i) false (hasB P.O i)) (Bool.rec false (Bool.rec true false (hasB P.S i)) (hasB P.O i)) b

noncomputable def visitDeref (P : PairCtx) (i i' o1 o2 o3 : ℕ) (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip))
    (tabs : List (ℕ × Zip × ℕ)) (c z : Zip) : Option (St × Option (ℕ × Zip)) :=
  Option.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip)))
    (Bool.rec (Bool.rec none (some (⟨i', hs', some z, rest, tabs⟩, some (i, c))) (jtd P.X o1 o2 o3 && !hasB P.S i))
      (some (⟨i', hs', some z, rest, tabs⟩, some (i, c))) (kindNoneK P i))
    (fun q ↦ Prod.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip)))
      (fun z' b ↦ Bool.rec none (some (⟨i', hs', some z', rest, tabs⟩, some (i, c))) (kindK P i b)) q)
    (scanK P o1 o2 o3 P.X.fuel z)

noncomputable def hintHeadK (P : PairCtx) (r : Zip → Option Zip) (h : Prover.Exec.Hint) (z : Zip) : Option Zip :=
  Zip.rec (motive := fun _ ↦ Option Zip) (fun up k cur ↦ List.rec (motive := fun _ ↦ Option Zip) none
    (fun s ss _ ↦ Stmt.casesOn (motive_1 := fun _ ↦ Option Zip) s
      (fun a ↦ Atom.casesOn (motive := fun _ ↦ Option Zip) a (fun _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ _ ↦ none)
        (fun _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ ↦ none) (fun _ _ _ ↦ none)
        (fun _ _ _ _ _ ↦ none) (fun _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ ↦ none)
        (fun hc ↦ Bool.rec none (Option.rec (motive := fun _ ↦ Option Zip) none r (normK stopLK P.X.fuel (zNext up k ss)))
          (compiles P.X.locAt hc h)) (fun _ _ ↦ none))
      (fun _ _ _ ↦ none) (fun _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ _ ↦ none) (fun _ _ _ _ ↦ none) (fun _ ↦ none)) cur) z

noncomputable def hintStepK (P : PairCtx) (r : Zip → Option Zip) (h : Prover.Exec.Hint) (z : Zip) : Option Zip :=
  Bool.rec (r z) (Option.rec (motive := fun _ ↦ Option Zip) none (hintHeadK P r h) (normK (stopSK P.R P.F) P.X.fuel z))
    (isaFlowHint h)

noncomputable def hintsPK (P : PairCtx) (hs : List Prover.Exec.Hint) : Zip → Option Zip :=
  List.rec (motive := fun _ ↦ Zip → Option Zip) some (fun h _ r ↦ hintStepK P r h) hs

noncomputable def visitOther (P : PairCtx) (i i' : ℕ) (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip))
    (tabs : List (ℕ × Zip × ℕ)) (c z : Zip) : Option (St × Option (ℕ × Zip)) :=
  Bool.rec none (some (⟨i', hs', some z, rest, tabs⟩, some (i, c))) (kindNoneK P i)

noncomputable def visitKeccak (P : PairCtx) (i i' out : ℕ) (f : KeccakFlags) (hs' : List (ℕ × List Prover.Exec.Hint))
    (rest : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) (c z : Zip) : Option (St × Option (ℕ × Zip)) :=
  Bool.rec none (Option.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) none
    (fun z' ↦ some (⟨i', hs', some z', rest, tabs⟩, some (i, c)))
    (Option.rec (motive := fun _ ↦ Option Zip) none (keccakStep (locAtK P.X) (normK stopLK P.X.fuel) out f)
      (normK (stopSK P.R P.F) P.X.fuel z)))
    (kindNoneK P i)

/-! ### A jump's step by the recursors -/

/-- Fixed cell `o`'s word: `k` of a constant's limbs, `f` of a frame power, `n` of none. -/
noncomputable def statK {β : Type} (X : AlignCtx) (o : ℕ) (n : β) (k : ℕ → ℕ → ℕ → β) (f : ℕ → β) : β :=
  Option.rec (motive := fun _ ↦ β) n (fun p ↦ B2C.PC.rec (motive := fun _ ↦ β) k f p) (getF X.stat o)

/-- `AlignCtx.zeroAt`. -/
noncomputable def zeroAtK (X : AlignCtx) (o : ℕ) : Bool :=
  statK X o false (fun k0 k1 k2 ↦ Nat.beq k0 0 && Nat.beq k1 0 && Nat.beq k2 0) fun _ ↦ false

/-- `AlignCtx.nzAt`. -/
noncomputable def nzAtK (X : AlignCtx) (o : ℕ) : Bool :=
  statK X o false (fun k0 k1 k2 ↦ !(Nat.beq k0 0 && Nat.beq k1 0 && Nat.beq k2 0)) fun _ ↦ false

/-- `AlignCtx.selfAt`. -/
noncomputable def selfAtK (X : AlignCtx) (o : ℕ) : Bool :=
  statK X o false (fun k0 k1 k2 ↦ Nat.beq k0 1 && Nat.beq k1 0 && Nat.beq k2 0 && X.main) fun e ↦ Nat.beq e 0

/-- `AlignCtx.pcAt`. -/
noncomputable def pcAtK (X : AlignCtx) (o : ℕ) : Option ℕ :=
  statK X o none (fun k0 k1 k2 ↦ Bool.rec none (X.pows.find k0) (Nat.beq k1 0 && Nat.beq k2 0)) fun _ ↦ none

/-- `AlignCtx.nextAt`. -/
noncomputable def nextAtK (X : AlignCtx) (o : ℕ) : Bool :=
  statK X o (X.nxt.any (Nat.beq o)) (fun _ _ _ ↦ false) fun S ↦ !(Nat.beq S 0)

/-- `AlignCtx.entOk`. -/
noncomputable def entOkK (X : AlignCtx) (t : ℕ) (f : FnId) : Bool :=
  Option.rec (motive := fun _ ↦ Bool) false (fun f' ↦ Nat.beq f' f) (getF X.ents t)

/-- `AlignCtx.siteAt`. -/
noncomputable def siteAtK (X : AlignCtx) (q : ℕ) (args rets : List V) : Option B2C.Site :=
  Option.rec (motive := fun _ ↦ Option B2C.Site) none
    (fun s ↦ Bool.rec none (some s)
      (B2C.natsBeqOn V.idx s.args args && B2C.natsBeqOn V.idx s.rets rets)) (getF X.sites q)

/-- `fwdJ`. -/
noncomputable def fwdJK (X : AlignCtx) (i oc od of : ℕ) : Bool :=
  nzAtK X oc && selfAtK X of && Option.rec (motive := fun _ ↦ Bool) false
    (fun t ↦ (X.fwdOff i t).isSome && Nat.blt t (Nat.add X.entry X.len)) (pcAtK X od)

/-- A jump by an `ite`'s guard (`headStepH`). -/
noncomputable def hsIte (P : PairCtx) (i oc od of : ℕ) (z : Zip) (s : Stmt) (ss : List Stmt) (c : V) :
    Option (Option Zip × List (ℕ × Zip)) :=
  Bool.rec none
    (Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
      (fun t ↦ Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
        (fun cz ↦ Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
          (fun cn ↦ (P.X.fwdOff i t).map fun o ↦ (some cz, [(o, cn)])) (normK stopLK P.X.fuel (z.enter s ss 1)))
        (normK stopLK P.X.fuel (z.enter s ss 0))) (pcAtK P.X od))
    (Nat.beq (locAtK P.X c.idx) oc && selfAtK P.X of)

/-- A table jump by a `match` (`headStepH`). -/
noncomputable def hsMatch (P : PairCtx) (i oc od of : ℕ) (tabs : List (ℕ × Zip × ℕ)) (z : Zip) (ss : List Stmt) (x : V)
    (arms : List (List Stmt)) : Option (Option Zip × List (ℕ × Zip)) :=
  Bool.rec none
    (Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
      (fun a ↦ Bool.rec none
        (Bool.rec ((armZsH P i z ss a.2 0 arms).map fun l ↦ (none, l)) (some (none, [])) (tabHit tabs a.2 z i))
        (Nat.beq a.1 x.idx)) (getF P.X.arms od))
    (nzAtK P.X oc && selfAtK P.X of)

/-- A call (`headStepH`). -/
noncomputable def hsCall (P : PairCtx) (i oc od of : ℕ) (z : Zip) (ss : List Stmt) (f : FnId) (args rets : List V) :
    Option (Option Zip × List (ℕ × Zip)) :=
  Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
    (fun s ↦ Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
      (fun t ↦ Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
        (fun c ↦ Bool.rec none ((P.X.fwdOff i s.r).map fun o ↦ (none, [(o, c)])) (nzAtK P.X oc && entOkK P.X t f))
        (normK stopLK P.X.fuel (z.next ss))) (pcAtK P.X od)) (siteAtK P.X of args rets)

/-- A conditional call (`headStepH`). -/
noncomputable def hsCallIf (P : PairCtx) (i oc od of : ℕ) (z : Zip) (ss : List Stmt) (c : V) (f : FnId)
    (args : List V) : Option (Option Zip × List (ℕ × Zip)) :=
  Bool.rec none
    (Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
      (fun t ↦ Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
        (fun ca ↦ Bool.rec none
          (Bool.rec
            (Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
              (fun s ↦ Bool.rec none (some (some ca, [])) (Nat.beq s.r (P.X.entry + i + 1))) (siteAtK P.X of args []))
            (Bool.rec none (some (some ca, [])) (retNil ca.pos)) (nextAtK P.X of))
          (entOkK P.X t f))
        (normK stopLK P.X.fuel (z.next ss))) (pcAtK P.X od))
    (Nat.beq (locAtK P.X c.idx) oc)

/-- A dispatch (`headStepH`). -/
noncomputable def hsDispatch (P : PairCtx) (i oc od of : ℕ) (z : Zip) (ss : List Stmt) (args rets : List V) :
    Option (Option Zip × List (ℕ × Zip)) :=
  Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
    (fun s ↦ Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
      (fun c ↦ Bool.rec none ((P.X.fwdOff i s.r).map fun o ↦ (none, [(o, c)]))
        (nzAtK P.X oc && Nat.beq s.tgt od && !Nat.beq od 0))
      (normK stopLK P.X.fuel (z.next ss))) (siteAtK P.X of args rets)

/-- A return (`headStepH`). -/
noncomputable def hsRet (P : PairCtx) (oc od of : ℕ) : Option (Option Zip × List (ℕ × Zip)) :=
  Bool.rec (Bool.rec none (some (none, [])) (nzAtK P.X oc && Nat.beq od 0 && Nat.beq of 1))
    (Bool.rec none (some (none, [])) (nzAtK P.X oc && selfAtK P.X of && pcAtK P.X od == some P.X.halt)) P.X.main

/-- **`headStepH`**, dispatched once on the head statement. -/
noncomputable def headStepK (P : PairCtx) (i oc od of : ℕ) (tabs : List (ℕ × Zip × ℕ)) (z : Zip) :
    Option (Option Zip × List (ℕ × Zip)) :=
  List.casesOn (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) z.cur none fun s ss ↦
    Stmt.rec (motive_1 := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) (motive_2 := fun _ ↦ Unit)
      (motive_3 := fun _ ↦ Unit)
      (fun _ ↦ none) (fun c _ _ _ _ ↦ hsIte P i oc od of z s ss c) (fun x arms _ ↦ hsMatch P i oc od of tabs z ss x arms)
      (fun f args rets ↦ hsCall P i oc od of z ss f args rets) (fun c f args ↦ hsCallIf P i oc od of z ss c f args)
      (fun _ _ args rets ↦ hsDispatch P i oc od of z ss args rets) (fun _ ↦ hsRet P oc od of)
      () (fun _ _ _ _ ↦ ()) () (fun _ _ _ _ ↦ ()) s

/-- **`jumpStepH`** by the recursors. -/
noncomputable def jumpStepK (P : PairCtx) (i oc od of : ℕ) (tabs : List (ℕ × Zip × ℕ)) (z zs : Zip) :
    Option (Option Zip × List (ℕ × Zip)) :=
  Bool.rec
    (Bool.rec (headStepK P i oc od of tabs zs)
      (Option.rec (motive := fun _ ↦ Option (Option Zip × List (ℕ × Zip))) none
        (fun t ↦ (P.X.fwdOff i t).map fun o ↦ (none, [(o, z)])) (pcAtK P.X od))
      (fwdJK P.X i oc od of))
    (some (some z, [])) (zeroAtK P.X oc)

noncomputable def visitJump3 (P : PairCtx) (i i' oc od of : ℕ) (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip))
    (tabs : List (ℕ × Zip × ℕ)) (c z zs : Zip) : Option (St × Option (ℕ × Zip)) :=
  (jumpStepK P i oc od of tabs z zs).map fun r ↦
    (⟨i', hs', r.1, mergeP r.2 rest, tabReg P.X i (.jump oc od of) zs r.2 tabs⟩, some (i, c))

noncomputable def visitJump (P : PairCtx) (i i' oc od of : ℕ) (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip))
    (tabs : List (ℕ × Zip × ℕ)) (c z : Zip) : Option (St × Option (ℕ × Zip)) :=
  Bool.rec none (Option.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) none (visitJump3 P i i' oc od of hs' rest tabs c z)
    (normK (stopSK P.R P.F) P.X.fuel z)) (kindNoneK P i)

noncomputable def visitK2 (P : PairCtx) (ins : OffsetInstruction) (i i' : ℕ) (hs' : List (ℕ × List Prover.Exec.Hint))
    (rest : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) (c z : Zip) : Option (St × Option (ℕ × Zip)) :=
  OffsetInstruction.casesOn (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) ins
    (fun _ _ _ ↦ visitOther P i i' hs' rest tabs c z) (fun _ _ _ ↦ visitOther P i i' hs' rest tabs c z)
    (fun _ _ _ _ ↦ visitOther P i i' hs' rest tabs c z)
    (fun o1 o2 o3 m ↦ DerefMode.casesOn (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) m
      (visitDeref P i i' o1 o2 o3 hs' rest tabs c z) (visitOther P i i' hs' rest tabs c z) (visitOther P i i' hs' rest tabs c z))
    (fun oc od of ↦ visitJump P i i' oc od of hs' rest tabs c z)
    (fun _ _ _ _ _ _ _ out _ _ f ↦ visitKeccak P i i' out f hs' rest tabs c z)

noncomputable def visitK (P : PairCtx) (ins : OffsetInstruction) (i i' : ℕ) (h1 : List Prover.Exec.Hint)
    (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) (c : Zip) :
    Option (St × Option (ℕ × Zip)) :=
  Option.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) none (visitK2 P ins i i' hs' rest tabs c)
    (Option.rec (motive := fun _ ↦ Option Zip) none (hintsPK P h1) (normK stopLK P.X.fuel c))

noncomputable def stepKSome (P : PairCtx) (ins : OffsetInstruction) (i i' : ℕ) (h1 : List Prover.Exec.Hint)
    (hs' : List (ℕ × List Prover.Exec.Hint)) (rest : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) (here : List (ℕ × Zip))
    (c : Zip) : Option (St × Option (ℕ × Zip)) :=
  Bool.rec none (visitK P ins i i' h1 hs' rest tabs c) (allKeyK here c)

noncomputable def stepKD (P : PairCtx) (ins : OffsetInstruction) (i : ℕ) (cur : Option Zip) (tabs : List (ℕ × Zip × ℕ)) (i' : ℕ)
    (here rest : List (ℕ × Zip)) (h1 : List Prover.Exec.Hint) (hs' : List (ℕ × List Prover.Exec.Hint)) :
    Option (St × Option (ℕ × Zip)) :=
  Option.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip)))
    (List.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) (some (⟨i', hs', none, rest, tabs⟩, none))
      (fun p _ _ ↦ stepKSome P ins i i' h1 hs' rest tabs here p.2) here)
    (stepKSome P ins i i' h1 hs' rest tabs here) cur

/-- `hintsAt` by the recursors. -/
noncomputable def hintsAtK (pc : ℕ) (hs : List (ℕ × List Prover.Exec.Hint)) :
    List Prover.Exec.Hint × List (ℕ × List Prover.Exec.Hint) :=
  List.casesOn (motive := fun _ ↦ List Prover.Exec.Hint × List (ℕ × List Prover.Exec.Hint)) hs ([], [])
    (fun p hs' ↦ Bool.rec ([], p :: hs') (p.2, hs') (Nat.beq p.1 pc))

/-- `spanP` by the recursors. -/
noncomputable def spanPK (i : ℕ) (l : List (ℕ × Zip)) : List (ℕ × Zip) × List (ℕ × Zip) :=
  List.rec (motive := fun _ ↦ List (ℕ × Zip) × List (ℕ × Zip)) ([], [])
    (fun a l r ↦ Bool.rec ([], a :: l)
      (Prod.casesOn (motive := fun _ ↦ List (ℕ × Zip) × List (ℕ × Zip)) r fun h t ↦ (a :: h, t)) (Nat.beq a.1 i)) l

noncomputable def stepKC (P : PairCtx) (ins : OffsetInstruction) (i : ℕ) (hs : List (ℕ × List Prover.Exec.Hint)) (cur : Option Zip)
    (tabs : List (ℕ × Zip × ℕ)) (i' : ℕ) (here rest : List (ℕ × Zip)) : Option (St × Option (ℕ × Zip)) :=
  Prod.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) (stepKD P ins i cur tabs i' here rest)
    (hintsAtK (Nat.add P.X.entry i) hs)

noncomputable def stepKB (P : PairCtx) (ins : OffsetInstruction) (i : ℕ) (hs : List (ℕ × List Prover.Exec.Hint)) (cur : Option Zip)
    (pend : List (ℕ × Zip)) (tabs : List (ℕ × Zip × ℕ)) (i' : ℕ) : Option (St × Option (ℕ × Zip)) :=
  Prod.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip))) (stepKC P ins i hs cur tabs i') (spanPK i pend)

noncomputable def stepK (P : PairCtx) (ins : OffsetInstruction) (st : St) : Option (St × Option (ℕ × Zip)) :=
  St.rec (motive := fun _ ↦ Option (St × Option (ℕ × Zip)))
    (fun i hs cur pend tabs ↦ natSeq (Nat.succ i) (stepKB P ins i hs cur pend tabs)) st

noncomputable def goK (P : PairCtx) (ins : OffsetInstruction) (r : St → List (ℕ × Zip) → Option (St × List (ℕ × Zip))) (st : St)
    (acc : List (ℕ × Zip)) : Option (St × List (ℕ × Zip)) :=
  Option.rec (motive := fun _ ↦ Option (St × List (ℕ × Zip))) none
    (fun p ↦ Prod.rec (motive := fun _ ↦ Option (St × List (ℕ × Zip)))
      (fun st' o ↦ r st' (Option.rec (motive := fun _ ↦ List (ℕ × Zip)) acc (fun x ↦ x :: acc) o)) p) (stepK P ins st)

noncomputable def pairGoK (P : PairCtx) (code : List OffsetInstruction) : St → List (ℕ × Zip) → Option (St × List (ℕ × Zip)) :=
  List.rec (motive := fun _ ↦ St → List (ℕ × Zip) → Option (St × List (ℕ × Zip))) (fun st acc ↦ some (st, acc))
    (fun ins _ r ↦ goK P ins r) code

/-- `pairRun` by the kernel's pass (`pairRunK_eq`). -/
noncomputable def pairRunK (P : PairCtx) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Option (List (ℕ × Zip)) :=
  (pairGoK P code ⟨0, d.2.2, some (Zip.init body), [], []⟩ []).bind fun p ↦ alignEnd p.1 p.2

/-- The zipper at each offset reached, from the body's start at offset `0`. -/
noncomputable def pairRun (P : PairCtx) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Option (List (ℕ × Zip)) :=
  (pairGo P code ⟨0, d.2.2, some (Zip.init body), [], []⟩ []).bind fun p ↦ alignEnd p.1 p.2

/-- **The pairing check** of a function: its alignment's context `X`, heap certificate `H`, its
reads' `DEREF` offsets `O` and its stores' `S`, the context evaluated first. -/
noncomputable def pairOk (X : AlignCtx) (H : HCert) (O S : Trie Unit) (body : List Stmt)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool :=
  (PairCtx.ofH X H O S).seq fun P ↦ alignPre P.X d && (pairRunK P body code d).isSome

/-- **The body position at offset `off`**, where the pass reaches it. -/
noncomputable def pairAt (P : PairCtx) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (off : ℕ) : Option (List Stmt) :=
  ((pairRun P body code d).bind fun l ↦ l.lookup off).map Zip.pos

end

end LeanVM.Guest.CoreMode
