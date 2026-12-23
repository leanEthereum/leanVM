/-
  LeanVM.Guest.CoreMode.Route

  What ties a function's core data to the deployed guest's tables, so that the tree track's honest
  frames give its honest valuations.
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.CoreResG
public import LeanVM.Guest.CoreMode.LoopBC
public import LeanVM.Guest.Bridge.ProgAlDefs
public import LeanVM.Guest.B2C.Cells
public import LeanVM.Guest.CoreMode.Gen.FrameTab
import LeanVM.Guest.Bridge.JumpCellsPack
import LeanVM.Guest.CoreMode.CoreLink
import LeanVM.Guest.Bridge.ProgAlKeys
public meta import LeanVM.Guest.KernelLit

/-!
# Core data of the deployed guest

`CfOk Cf`: `Cf` is compiled function `j`'s: its entry, its core function (`coreOf j`), its
alignment's context (`Bridge.ctxOf j`), and its frame holds its values where the tree track's
honest frames have them (`honB`): its body the core route's shape, its parameters `V.n k` at cells `2 + k`, its returned values at
their cells, each dereferenced pointer at its certificate cell within the frame, no hint-only cell; not the prologue;
and its heap certificate's residuals of the families the honest frames make true (`resOk`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **What the route's checks read of a compiled function** (`FnV.of`): its values' cells, its hint-only values and
its frame size, which a generated check states from the function's own data (`FnV.of_tie`) rather than look up. -/
structure FnV where
  locs : List ℕ
  ex : List (ℕ × ℕ)
  fs : ℕ

/-- Compiled function `j`'s (`certOf`, `Bridge.extraOf`, `B2C.fsN`). -/
noncomputable def FnV.of (j : ℕ) : FnV := ⟨(certOf j).locs, Bridge.extraOf j, B2C.fsN j⟩

theorem FnV.of_fs (j : ℕ) : (FnV.of j).fs = B2C.fsN j := rfl

/-- A value at its cell `c v` within the frame of `D`, not a hint-only value. -/
def valCell (c : V → ℕ) (D : FnV) (v : V) : Bool :=
  (D.ex.lookup v.idx).isNone && decide (v.idx < 2 ^ 30) && decide (2 ≤ c v) && decide (c v < D.fs)

/-- A dereferenced pointer (`ptrOf`) at its cell `c`, within the frame, not a hint-only value. -/
def ptrCellAt (c : V → ℕ) (D : FnV) : Stmt → Bool
  | .atom a => match ptrOf a with
    | some p => valCell c D p
    | none => true
  | _ => true

/-- A `ret`'s values at their cells `c`, within the frame, not hint-only values. -/
def retCellAt (c : V → ℕ) (D : FnV) : Stmt → Bool
  | .ret vs => vs.all (valCell c D)
  | _ => true

/-- `(l.lookup i).isNone`, by the recursor. -/
noncomputable def lookupNoneK (l : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ r ↦ Bool.rec r false (Nat.beq i p.1)) l

theorem lookupNoneK_eq (i : ℕ) : ∀ l : List (ℕ × ℕ), lookupNoneK l i = (l.lookup i).isNone
  | [] => rfl
  | (a, b) :: l => by
    show Bool.rec (motive := fun _ ↦ Bool) (lookupNoneK l i) false (Nat.beq i a) = _
    cases h : Nat.beq i a
    · have hne : (i == a) = false := by rw [beq_eq_false_iff_ne]; exact fun e ↦ by rw [e, Nat.beq_refl] at h; cases h
      simp only [List.lookup, hne, lookupNoneK_eq i l]
    · obtain rfl := Nat.eq_of_beq_eq_true h
      simp [List.lookup]

/-- `valCell` by the raw tests, the cell evaluated once (`valCellK_eq`). -/
noncomputable def valCellK (c : V → ℕ) (D : FnV) (v : V) : Bool :=
  lookupNoneK D.ex v.idx && Nat.blt v.idx (Nat.pow 2 30) && Exec.natSeq (c v) fun x ↦ Nat.ble 2 x && Nat.blt x D.fs

theorem valCellK_eq (c : V → ℕ) (D : FnV) : valCellK c D = valCell c D := by
  have h1 : ∀ a b, Nat.blt a b = decide (a < b) := fun a b ↦ by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  have h2 : ∀ a b, Nat.ble a b = decide (a ≤ b) := fun a b ↦ by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  funext v
  simp only [valCellK, valCell, lookupNoneK_eq, Exec.natSeq_eq, Nat.pow_eq, h1, h2, Bool.and_assoc]

/-- **`ptrCellAt` and `retCellAt` in one dispatch by the recursors** (`cellPRK_eq`). -/
noncomputable def cellPRK (c : V → ℕ) (D : FnV) (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
    (fun a ↦ Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ p _ ↦ valCellK c D p) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true)
      (fun h ↦ Option.rec (motive := fun _ ↦ Bool) true (fun q ↦ valCellK c D q.1) (hintHeap h)) (fun _ _ ↦ true))
    (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true)
    (fun vs ↦ vs.all (valCellK c D))

theorem cellPRK_eq (c : V → ℕ) (D : FnV) : cellPRK c D = fun s ↦ ptrCellAt c D s && retCellAt c D s := by
  funext s
  cases s with
  | atom a =>
    cases a with
    | hint h => simp only [cellPRK, ptrCellAt, retCellAt, ptrOf, valCellK_eq]; cases hintHeap h <;> simp
    | _ => simp [cellPRK, ptrCellAt, retCellAt, ptrOf, valCellK_eq]
  | ret vs => simp [cellPRK, ptrCellAt, retCellAt, valCellK_eq]
  | _ => rfl

/-- A walk of two predicates is the two walks. -/
theorem stmtsAll_and (p q : Stmt → Bool) (l : List Stmt) :
    stmtsAll (fun s ↦ p s && q s) l = (stmtsAll p l && stmtsAll q l) := by
  simp only [stmtsAll_eq]
  generalize Bridge.stmtsOf l = L
  induction L with
  | nil => rfl
  | cons s ss ih => simp only [List.all_cons, ih]; cases p s <;> cases q s <;> simp

/-- A value at its certificate cell within the frame, not a hint-only value. -/
noncomputable abbrev cellB (j : ℕ) : V → Bool := valCell (B2C.cellJ j) (FnV.of j)

/-- A dereferenced pointer at its certificate cell. -/
noncomputable abbrev ptrCellB (j : ℕ) : Stmt → Bool := ptrCellAt (B2C.cellJ j) (FnV.of j)

/-- A `ret`'s values at their certificate cells. -/
noncomputable abbrev retCellB (j : ℕ) : Stmt → Bool := retCellAt (B2C.cellJ j) (FnV.of j)

/-- A frame run's first value at its certificate cell, not a hint-only value. -/
noncomputable def faCellB (j : ℕ) : Stmt → Bool
  | .atom (.frameAddr _ (r :: _)) => ((Bridge.extraOf j).lookup r.idx).isNone && decide (r.idx < 2 ^ 30)
  | _ => true

/-- Where frame run pointers are read (`faPtr`), the frame runs' first values at their cells (`HonB.fa`). -/
noncomputable def faOkB (j : ℕ) (Cf : CFun) : Bool :=
  !faPtrK Cf || stmtsAll (faCellB j) Cf.fn.body

/-- Not a `match`. -/
def notMatch : Stmt → Bool
  | .match_ .. => false
  | _ => true

/-- Not a `dispatch`. -/
def notDsp : Stmt → Bool
  | .dispatch .. => false
  | _ => true

/-- No `match` among the statements. -/
def noMatch (l : List Stmt) : Bool := l.all notMatch

/-- No `dispatch` among the statements. -/
def noDsp (l : List Stmt) : Bool := l.all notDsp

/-- Statement `s` is the atom `b`. -/
def isAtom (b : Atom) : Stmt → Bool
  | .atom a => decide (a = b)
  | _ => false

/-- Atom `b` is once among the statements of `B`, nested ones included. -/
def onceB (B : List Stmt) (b : Atom) : Bool := Nat.beq ((Bridge.stmtsOf B).countP (isAtom b)) 1

/-- A top-level atom of `ss` that is once among the statements of `B`. -/
def onceAfter (B ss : List Stmt) : Bool :=
  ss.any fun s ↦ match s with
    | .atom b => onceB B b
    | _ => false

/-- A dispatch on a parameter of `ps` at its cell (`ok`). -/
def dspP (ok : V → Bool) (ps : List V) : Stmt → Bool
  | .dispatch x .. => ok x && ps.contains x
  | _ => true

/-- **The dispatches nested in a top-level `ite`'s branches**: each on a parameter of `ps` at its cell (`ok`). -/
def nestSel (ok : V → Bool) (ps : List V) (z n : List Stmt) : Bool :=
  (Bridge.stmtsOf z ++ Bridge.stmtsOf n).all (dspP ok ps)

/-- **The `match`es of a branch of a top-level `ite`**, `B` the body: at the branch's top level, each on a
selector at its cell used by a top-level atom before it (`seen`, the body's then the branch's, each atom remembered
by `up`), no `match` in its arms, and a top-level atom after it in the branch once in `B` (a path through the other
branch walks none of its events). -/
def selBrK (ok : V → Bool) (B : List Stmt) (up : Atom → List Atom → List Atom) :
    List Atom → List Stmt → Bool
  | _, [] => true
  | seen, .atom a :: ss => selBrK ok B up (up a seen) ss
  | seen, .match_ x arms :: ss => ok x && seen.any (fun a ↦ decide (x ∈ Memory.atomUses a)) &&
      noMatch (Bridge.stmtsArms arms) && onceAfter B ss && selBrK ok B up seen ss
  | seen, .ite _ z n :: ss => noMatch (Bridge.stmtsOf z) && noMatch (Bridge.stmtsOf n) && selBrK ok B up seen ss
  | seen, .ret _ :: ss => selBrK ok B up seen ss
  | seen, .call .. :: ss => selBrK ok B up seen ss
  | seen, .callIf .. :: ss => selBrK ok B up seen ss
  | seen, .dispatch .. :: ss => selBrK ok B up seen ss

/-- **Each `match` and `dispatch` of a body at its top level, or a `match` at the top level of a top-level
`ite`'s branch** (`selBrK`), `B` the body: its selector a parameter of `ps` or used by a top-level atom before it
(`seen`, each atom remembered by `up`; a branch's `match`, the latter) and at its cell (`ok`); no other `match`
nested, none past a `ret`; a dispatch nested in a branch on a parameter at its cell (`nestSel`). -/
def selGoK (ok : V → Bool) (ps : List V) (B : List Stmt) (up : Atom → List Atom → List Atom) :
    List Atom → List Stmt → Bool
  | _, [] => true
  | seen, .atom a :: ss => selGoK ok ps B up (up a seen) ss
  | seen, .match_ x arms :: ss => ok x && (ps.contains x || seen.any fun a ↦ decide (x ∈ Memory.atomUses a)) &&
      noMatch (Bridge.stmtsArms arms) && selGoK ok ps B up seen ss
  | seen, .ite _ z n :: ss => selBrK ok B up seen z && (selBrK ok B up seen n && nestSel ok ps z n) &&
      selGoK ok ps B up seen ss
  | _, .ret _ :: ss => noMatch (Bridge.stmtsOf ss) && noDsp (Bridge.stmtsOf ss)
  | seen, .call .. :: ss => selGoK ok ps B up seen ss
  | seen, .callIf .. :: ss => selGoK ok ps B up seen ss
  | seen, .dispatch x .. :: ss => ok x && (ps.contains x || seen.any fun a ↦ decide (x ∈ Memory.atomUses a)) &&
      selGoK ok ps B up seen ss

/-- Not a `match`, by the recursor. -/
noncomputable def notMatchK (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ false) (fun _ _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ ↦ true)

/-- Not a `dispatch`, by the recursor. -/
noncomputable def notDspK (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun _ _ _ _ ↦ false) (fun _ ↦ true)

theorem notMatchK_eq : notMatchK = notMatch := funext fun s ↦ by cases s <;> rfl

theorem notDspK_eq : notDspK = notDsp := funext fun s ↦ by cases s <;> rfl

/-- **`selBrK` for the kernel** (`selBrK_eq_F`): the statements walked by the recursors, one dispatch each, the nested
ones by `stmtsAll` and `armsAll`, not listed by `Bridge.stmtsOf`. -/
noncomputable def selBrF (ok : V → Bool) (B : List Stmt) (up : Atom → List Atom → List Atom) (seen : List Atom)
    (l : List Stmt) : Bool :=
  List.rec (motive := fun _ ↦ List Atom → Bool) (fun _ ↦ true) (fun s ss r seen ↦
    Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun a ↦ r (up a seen))
      (fun _ z n ↦ stmtsAll notMatchK z && stmtsAll notMatchK n && r seen)
      (fun x arms ↦ ok x && seen.any (fun a ↦ decide (x ∈ Memory.atomUses a)) && armsAll notMatchK arms &&
        onceAfter B ss && r seen)
      (fun _ _ _ ↦ r seen) (fun _ _ _ ↦ r seen) (fun _ _ _ _ ↦ r seen) (fun _ ↦ r seen)) l seen

/-- A dispatch on a parameter of `ps` at its cell (`ok`), by the recursor. -/
noncomputable def dspPK (ok : V → Bool) (ps : List V) (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ ↦ true) (fun x _ _ _ ↦ ok x && ps.contains x) (fun _ ↦ true)

/-- **`nestSel` for the kernel** (`nestSelF_eq`). -/
noncomputable def nestSelF (ok : V → Bool) (ps : List V) (z n : List Stmt) : Bool :=
  stmtsAll (dspPK ok ps) z && stmtsAll (dspPK ok ps) n

theorem nestSelF_eq (ok : V → Bool) (ps : List V) (z n : List Stmt) : nestSelF ok ps z n = nestSel ok ps z n := by
  have h : dspPK ok ps = dspP ok ps := funext fun s ↦ by cases s <;> rfl
  rw [nestSelF, nestSel, h, stmtsAll_eq, stmtsAll_eq, List.all_append]

/-- **`selGoK` for the kernel** (`selGoK_eq_F`), as `selBrF`. -/
noncomputable def selGoF (ok : V → Bool) (ps : List V) (B : List Stmt) (up : Atom → List Atom → List Atom)
    (seen : List Atom) (l : List Stmt) : Bool :=
  List.rec (motive := fun _ ↦ List Atom → Bool) (fun _ ↦ true) (fun s ss r seen ↦
    Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun a ↦ r (up a seen))
      (fun _ z n ↦ selBrF ok B up seen z && (selBrF ok B up seen n && nestSelF ok ps z n) && r seen)
      (fun x arms ↦ ok x && (ps.contains x || seen.any fun a ↦ decide (x ∈ Memory.atomUses a)) &&
        armsAll notMatchK arms && r seen)
      (fun _ _ _ ↦ r seen) (fun _ _ _ ↦ r seen)
      (fun x _ _ _ ↦ ok x && (ps.contains x || seen.any fun a ↦ decide (x ∈ Memory.atomUses a)) && r seen)
      (fun _ ↦ stmtsAll notMatchK ss && stmtsAll notDspK ss)) l seen

theorem selBrF_cons (ok : V → Bool) (B : List Stmt) (up : Atom → List Atom → List Atom) (seen : List Atom) (s : Stmt)
    (ss : List Stmt) : selBrF ok B up seen (s :: ss) = Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
      (fun a ↦ selBrF ok B up (up a seen) ss)
      (fun _ z n ↦ stmtsAll notMatchK z && stmtsAll notMatchK n && selBrF ok B up seen ss)
      (fun x arms ↦ ok x && seen.any (fun a ↦ decide (x ∈ Memory.atomUses a)) && armsAll notMatchK arms &&
        onceAfter B ss && selBrF ok B up seen ss)
      (fun _ _ _ ↦ selBrF ok B up seen ss) (fun _ _ _ ↦ selBrF ok B up seen ss)
      (fun _ _ _ _ ↦ selBrF ok B up seen ss) (fun _ ↦ selBrF ok B up seen ss) := rfl

theorem selGoF_cons (ok : V → Bool) (ps : List V) (B : List Stmt) (up : Atom → List Atom → List Atom)
    (seen : List Atom) (s : Stmt) (ss : List Stmt) : selGoF ok ps B up seen (s :: ss) =
      Stmt.casesOn (motive_1 := fun _ ↦ Bool) s (fun a ↦ selGoF ok ps B up (up a seen) ss)
      (fun _ z n ↦ selBrF ok B up seen z && (selBrF ok B up seen n && nestSelF ok ps z n) &&
        selGoF ok ps B up seen ss)
      (fun x arms ↦ ok x && (ps.contains x || seen.any fun a ↦ decide (x ∈ Memory.atomUses a)) &&
        armsAll notMatchK arms && selGoF ok ps B up seen ss)
      (fun _ _ _ ↦ selGoF ok ps B up seen ss) (fun _ _ _ ↦ selGoF ok ps B up seen ss)
      (fun x _ _ _ ↦ ok x && (ps.contains x || seen.any fun a ↦ decide (x ∈ Memory.atomUses a)) &&
        selGoF ok ps B up seen ss)
      (fun _ ↦ stmtsAll notMatchK ss && stmtsAll notDspK ss) := rfl

theorem selBrK_eq_F (ok : V → Bool) (B : List Stmt) (up : Atom → List Atom → List Atom) :
    ∀ (seen : List Atom) (l : List Stmt), selBrK ok B up seen l = selBrF ok B up seen l
  | _, [] => rfl
  | seen, s :: ss => by
    have ih := fun seen' ↦ selBrK_eq_F ok B up seen' ss
    rw [selBrF_cons]
    cases s <;> simp only [selBrK, armsAll_eq, stmtsAll_eq, noMatch, notMatchK_eq, ih]

theorem selGoK_eq_F (ok : V → Bool) (ps : List V) (B : List Stmt) (up : Atom → List Atom → List Atom) :
    ∀ (seen : List Atom) (l : List Stmt), selGoK ok ps B up seen l = selGoF ok ps B up seen l
  | _, [] => rfl
  | seen, s :: ss => by
    have ih := fun seen' ↦ selGoK_eq_F ok ps B up seen' ss
    rw [selGoF_cons]
    cases s <;> simp only [selGoK, armsAll_eq, stmtsAll_eq, noMatch, noDsp, notMatchK_eq, notDspK_eq, selBrK_eq_F,
      nestSelF_eq, ih]

/-- `selBrK` remembering every top-level atom. -/
noncomputable abbrev selBr (j : ℕ) (B : List Stmt) : List Atom → List Stmt → Bool := selBrK (cellB j) B List.cons

/-- `selGoK` remembering every top-level atom. -/
noncomputable abbrev selGo (j : ℕ) (ps : List V) (B : List Stmt) : List Atom → List Stmt → Bool :=
  selGoK (cellB j) ps B List.cons

/-- An atom using a value of the bitset `S`. -/
def keepB (S : ℕ) (a : Atom) : Bool := (Memory.atomUses a).any fun v ↦ Nat.testBit S v.idx

/-- `seen` with `a` when it uses a value of the bitset `S`, the selectors the generator names: a long body's
selectors' check remembers only those top-level atoms (`selGo_of_keepL`), not every one. -/
def keepIn (S : ℕ) (a : Atom) (seen : List Atom) : List Atom := bif keepB S a then a :: seen else seen

/-- Function `j`'s frame (`D`) holds `fn`'s parameters at cells `2 + k` and its pointers and returned values at their
cells, `c` its values' cells; `j` not the prologue. -/
noncomputable def honAt (c : V → ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  D.locs.all (fun c ↦ Nat.blt c (2 ^ Bridge.cellBits)) && (bodyCore fn.body || loopBC fn) &&
    stmtsAll (ptrCellAt c D) fn.body && paramsN fn.params 0 &&
    ((List.range fn.params.length).all fun k ↦ Nat.beq (c (V.n k)) (2 + k) && decide (2 + k < D.fs)) &&
    stmtsAll (retCellAt c D) fn.body && Nat.blt 0 j &&
    (selGoK (valCell c D) fn.params fn.body List.cons [] fn.body || loopBC fn)

/-- `honAt` at the certificate's cells. -/
noncomputable abbrev honB (j : ℕ) (fn : Fn) : Bool := honAt (B2C.cellJ j) (FnV.of j) j fn

/-- `honAt` but for its passes over the body (`bodyCore`, `ptrCellAt`, `retCellAt`, the selectors), which a long body
checks apart. -/
def honRestAt (c : V → ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  D.locs.all (fun c ↦ Nat.blt c (2 ^ Bridge.cellBits)) && paramsN fn.params 0 &&
    ((List.range fn.params.length).all fun k ↦ Nat.beq (c (V.n k)) (2 + k) && decide (2 + k < D.fs)) && Nat.blt 0 j

/-- `honRestAt` at the certificate's cells. -/
noncomputable abbrev honRest (j : ℕ) (fn : Fn) : Bool := honRestAt (B2C.cellJ j) (FnV.of j) j fn

/-- `honRestAt` but for its cells' bound, given apart (`honRest_of_C`, `honRest_of_LR`). -/
def honRestR (c : V → ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  paramsN fn.params 0 && ((List.range fn.params.length).all fun k ↦ Nat.beq (c (V.n k)) (2 + k) && decide (2 + k < D.fs)) &&
    Nat.blt 0 j

/-- **The rest of a long body's frame check, its cells' bound given** (`locs_all_of_eq`, a long function's packed
alignment context): no walk of the cells in the check. -/
theorem honRest_of_C {j : ℕ} {C : Check.Cert} {fn : Fn} (hC : certOf j = C.withPows Data.powTree)
    (hl : C.locs.all (fun c ↦ Nat.blt c (2 ^ Bridge.cellBits)) = true)
    (hr : honRestR (B2C.cellJ j) (FnV.of j) j fn = true) : honRest j fn = true := by
  have hl' : (FnV.of j).locs = C.locs := by rw [FnV.of, hC]; cases C; rfl
  rw [honRest, honRestAt, hl', hl, Bool.true_and]
  exact hr

theorem honB_of {j : ℕ} {fn : Fn} (h1 : (bodyCore fn.body || loopBC fn) = true)
    (h2 : (Bridge.stmtsOf fn.body).all (ptrCellB j) = true) (h3 : (Bridge.stmtsOf fn.body).all (retCellB j) = true)
    (h4 : (selGo j fn.params fn.body [] fn.body || loopBC fn) = true) (h5 : honRest j fn = true) : honB j fn = true := by
  simp only [honRest, honRestAt, Bool.and_eq_true] at h5
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := h5
  simp only [honB, honAt, stmtsAll_eq, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨r1, h1⟩, h2⟩, r2⟩, r3⟩, h3⟩, r4⟩, h4⟩

/-! ## The selectors' check, remembering fewer atoms -/

/-- `up` remembers no atom but the one it is given. -/
def UpSub (up : Atom → List Atom → List Atom) : Prop := ∀ a s, ∀ b ∈ up a s, b ∈ a :: s

theorem keepIn_sub (S : ℕ) : UpSub (keepIn S) := fun a s b hb ↦ by
  unfold keepIn at hb
  generalize keepB S a = c at hb
  cases c
  · exact List.mem_cons_of_mem _ hb
  · exact hb

private theorem up_mono {up : Atom → List Atom → List Atom} (hu : UpSub up) {a : Atom} {s s' : List Atom}
    (h : ∀ b ∈ s', b ∈ s) : ∀ b ∈ up a s', b ∈ a :: s := fun b hb ↦
  (List.mem_cons.mp (hu a s' b hb)).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (h b hb)

private theorem any_mono {p : Atom → Bool} {s s' : List Atom} (h : ∀ b ∈ s', b ∈ s) (ha : s'.any p = true) :
    s.any p = true :=
  let ⟨b, hb, hp⟩ := List.any_eq_true.mp ha; List.any_eq_true.mpr ⟨b, h b hb, hp⟩

theorem selBr_of_up {ok : V → Bool} {B : List Stmt} {up : Atom → List Atom → List Atom} (hu : UpSub up) :
    ∀ (ss : List Stmt) (s s' : List Atom), (∀ b ∈ s', b ∈ s) → selBrK ok B up s' ss = true → selBrK ok B List.cons s ss = true
  | [], _, _, _, _ => by simp [selBrK]
  | st :: ss, s, s', hs, h => by
    cases st with
    | atom a => simp only [selBrK] at h ⊢; exact selBr_of_up hu ss _ _ (up_mono hu hs) h
    | match_ x arms =>
      simp only [selBrK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1, any_mono hs h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, selBr_of_up hu ss _ _ hs h.2⟩
    | ite c z n =>
      simp only [selBrK, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, selBr_of_up hu ss _ _ hs h.2⟩
    | ret _ => simp only [selBrK] at h ⊢; exact selBr_of_up hu ss _ _ hs h
    | call f a r => simp only [selBrK] at h ⊢; exact selBr_of_up hu ss _ _ hs h
    | callIf c f a => simp only [selBrK] at h ⊢; exact selBr_of_up hu ss _ _ hs h
    | dispatch x fs a r => simp only [selBrK] at h ⊢; exact selBr_of_up hu ss _ _ hs h

theorem selGo_of_up {ok : V → Bool} {ps : List V} {B : List Stmt} {up : Atom → List Atom → List Atom} (hu : UpSub up) :
    ∀ (ss : List Stmt) (s s' : List Atom), (∀ b ∈ s', b ∈ s) → selGoK ok ps B up s' ss = true →
      selGoK ok ps B List.cons s ss = true
  | [], _, _, _, _ => by simp [selGoK]
  | st :: ss, s, s', hs, h => by
    cases st with
    | atom a => simp only [selGoK] at h ⊢; exact selGo_of_up hu ss _ _ (up_mono hu hs) h
    | match_ x arms =>
      simp only [selGoK, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2.imp id (any_mono hs)⟩, h.1.2⟩, selGo_of_up hu ss _ _ hs h.2⟩
    | ite c z n =>
      simp only [selGoK, Bool.and_eq_true] at h ⊢
      exact ⟨⟨selBr_of_up hu z _ _ hs h.1.1, selBr_of_up hu n _ _ hs h.1.2.1, h.1.2.2⟩, selGo_of_up hu ss _ _ hs h.2⟩
    | ret _ => simp only [selGoK] at h ⊢; exact h
    | call f a r => simp only [selGoK] at h ⊢; exact selGo_of_up hu ss _ _ hs h
    | callIf c f a => simp only [selGoK] at h ⊢; exact selGo_of_up hu ss _ _ hs h
    | dispatch x fs args rets =>
      simp only [selGoK, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      exact ⟨⟨h.1.1, h.1.2.imp id (any_mono hs)⟩, selGo_of_up hu ss _ _ hs h.2⟩

/-! ## The cells from the alignment context's trie -/

theorem valCell_congr {c c' : V → ℕ} {D : FnV}
    (h : ∀ v : V, v.idx < 2 ^ 30 → D.ex.lookup v.idx = none → c v = c' v) : valCell c D = valCell c' D := by
  funext v
  unfold valCell
  cases hx : (D.ex.lookup v.idx).isNone
  · simp
  · by_cases hi : v.idx < 2 ^ 30
    · rw [h v hi (Option.isNone_iff_eq_none.mp hx)]
    · have : decide (v.idx < 2 ^ 30) = false := decide_eq_false hi
      simp only [Bool.true_and, this, Bool.false_and]

/-- **The certificate's cells are the alignment context's** (`X`, built from them: `AlignCtx.locAt`, a lookup in its
packed chunks' trie) where `valCell` reads them: a long body's windows read the cells there, not by a walk of the
certificate's list. -/
theorem valCell_cellJ {j : ℕ} {C : Check.Cert} {ex : List (ℕ × ℕ)} {fs entry halt len : ℕ} {main : Bool}
    {p : B2C.Plumb} {pows : Exec.PowTree} {jt : Exec.Trie ℕ} {ents : List (FnId × ℕ)} {X : Bridge.AlignCtx}
    (hC : certOf j = C.withPows Data.powTree) (hex : Bridge.extraOf j = ex) (hfs : B2C.fsN j = fs)
    (hX : Bridge.AlignCtx.ofData C.locs ex entry main p pows jt ents halt len = X)
    (hl : C.locs.all (fun c ↦ Nat.blt c (2 ^ Bridge.cellBits)) = true) :
    valCell (B2C.cellJ j) (FnV.of j) = valCell (fun v ↦ X.locAt v.idx) ⟨C.locs, ex, fs⟩ := by
  have hl' : (certOf j).locs = C.locs := by rw [hC]; cases C; rfl
  rw [FnV.of, hl', hex, hfs]
  refine valCell_congr fun v hi hx ↦ ?_
  rw [← hX, Bridge.locAt_ofData hl hx hi, B2C.cellJ, hl']

/-- The cells fit, from a context with its cells packed (`AlignCtx.ofPacked`) that is equal to the one built from them. -/
theorem locs_all_of_eq {locs : List ℕ} {ex : List (ℕ × ℕ)} {entry halt len : ℕ} {main : Bool}
    {p : B2C.Plumb} {pows : Exec.PowTree} {jt : Exec.Trie ℕ} {ents : List (FnId × ℕ)} {Y : Bridge.AlignCtx}
    (h : Bridge.AlignCtx.ofData locs ex entry main p pows jt ents halt len = Y) (hY : Y.locOk = true) :
    locs.all (fun c ↦ Nat.blt c (2 ^ Bridge.cellBits)) = true := by
  rw [← hY, ← h, ← Bridge.locOkK_eq]; rfl

theorem ptrCellAt_congr {c c' : V → ℕ} {D D' : FnV} (h : valCell c D = valCell c' D') :
    ptrCellAt c D = ptrCellAt c' D' := by
  funext s
  unfold ptrCellAt
  rw [h]

theorem retCellAt_congr {c c' : V → ℕ} {D D' : FnV} (h : valCell c D = valCell c' D') :
    retCellAt c D = retCellAt c' D' := by
  funext s
  unfold retCellAt
  rw [h]

theorem selGo_cell {j : ℕ} {c : V → ℕ} {D : FnV} (h : valCell (B2C.cellJ j) (FnV.of j) = valCell c D)
    (ps : List V) (B : List Stmt) : selGo j ps B = selGoK (valCell c D) ps B List.cons := by
  unfold selGo cellB
  rw [h]

/-- The numbers `l` as the bits of a number (`testBit_keyBits`). -/
def keyBits : List ℕ → ℕ
  | [] => 0
  | f :: l => keyBits l ||| 1 <<< f

theorem testBit_keyBits (l : List ℕ) (f : ℕ) : (keyBits l).testBit f = l.contains f := by
  induction l with
  | nil => simp [keyBits]
  | cons g l ih =>
    rw [keyBits, Nat.testBit_or, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, List.contains_cons,
      Bool.or_comm]
    cases h : f == g
    · simp only [beq_eq_false_iff_ne, ne_eq] at h
      simp [Ne.symm h]
    · simp only [beq_iff_eq] at h
      simp [h]

theorem lookup_isSome_eq {β : Type} (l : List (ℕ × β)) (f : ℕ) : (l.lookup f).isSome = (l.map (·.1)).contains f := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.contains_cons, List.lookup_cons]
    cases f == p.1 <;> simp [ih]

/-- The functions whose semantic contract has a linked stream (`SemC.lk`), as bits (`FnReg.sems`). -/
kernel_lit lkSemBits : ℕ := keyBits ((FnReg.sems.filter fun p ↦ p.2.lk.isSome).map (·.1))

/-- The functions with a linked stream's family, as bits (`FnReg.lkFams`). -/
kernel_lit lkFamBits : ℕ := keyBits (FnReg.lkFams.map (·.1))

/-- **A linked stream in sight has its family**: the function `f` is one with a linked stream's family
(`FnReg.lkFams`, whose soundness gives the callee's run at each call, `LkF.call`), or neither it nor a callee `en` has
a semantic contract with a link. -/
noncomputable def lkCl (en : List (FnId × ℕ)) (f : FnId) : Bool :=
  lkFamBits.testBit f || (!lkSemBits.testBit f && en.all fun p ↦ !lkSemBits.testBit p.1)

/-- A semantic contract of a function off `lkSemBits` has no link. -/
theorem lkSem_none {f : FnId} {S : SemC} (h : FnReg.semOf f = some S) (hb : lkSemBits.testBit f = false) :
    S.lk = none := by
  by_contra hne
  have hm : (f, S) ∈ FnReg.sems := lookup_memL h
  have hc : ((FnReg.sems.filter fun p ↦ p.2.lk.isSome).map (·.1)).contains f = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(f, S), List.mem_filter.mpr ⟨hm, by
      simpa [Option.isSome_iff_ne_none] using hne⟩, rfl⟩)
  rw [← lkSemBits_eq, testBit_keyBits, hc] at hb
  cases hb

/-- **A function's part in the semantic contracts**, its callees `en`: `main` has none; and it is one whose
obligations are proved by hand (`FnReg.semFns`), its runs exempt from the static checks among those its entry allows (but a linked stream's run, for a function with one, `lkK`, `CFun.semV`),
the runs those proofs take as written at entry (`FnReg.semReqOf`) among its heap signature's, the cells, runs and pointer runs they take as written by a callee (`FnReg.semPostOf`) among that callee's heap signature's guarantees, the frame run cells a contract may name guaranteed at return but in a loop (`faNeedK`), a linked stream in sight having its family (`lkCl`), or neither it nor a callee has one and no run of it is exempt. -/
noncomputable def semB (en : List (FnId × ℕ)) (Cf : CFun) : Bool :=
  (!Cf.X.main || (FnReg.semOf Cf.fn.id).isNone) &&
    match FnReg.semFns.lookup Cf.fn.id with
    | some x => (bif (lkK Cf.fn).isSome then Cf.semV.xpre.all x.1 else Cf.xpre.all x.1) && Cf.xpost.all x.2 &&
        (Cf.fn.loop || !faTail Cf || faNeedK Cf) &&
        ((FnReg.semReqOf Cf.fn.id).all fun q ↦ Cf.H.sig.preR.any q.eqK) &&
        ((FnReg.semPostOf Cf.fn.id).all fun p ↦ p.2.1.all (fun c ↦ (Cf.sigOf p.1).post.any c.eqK) &&
          p.2.2.1.all (fun q ↦ (Cf.sigOf p.1).postR.any q.eqK) &&
          p.2.2.2.all fun q ↦ (Cf.sigOf p.1).postPR.any fun q' ↦ q.1.eqK q'.1 && decide (q.2 = q'.2)) &&
        lkCl en Cf.fn.id
    | none => Cf.xpre.isEmpty && Cf.xpost.isEmpty && (FnReg.semOf Cf.fn.id).isNone &&
        en.all fun p ↦ (FnReg.semOf p.1).isNone

/-- The functions with a semantic contract, as bits (`FnReg.sems`). -/
kernel_lit semsBits : ℕ := keyBits (FnReg.sems.map (·.1))

/-- The functions whose semantic obligations are proved by hand, as bits (`FnReg.semFns`). -/
kernel_lit semFnsBits : ℕ := keyBits (FnReg.semFns.map (·.1))

/-- `semB` reading the registries' keys from their bits: a function off the hand-proved list without a search of the
lists (`semBK_eq`). -/
noncomputable def semBK (en : List (FnId × ℕ)) (Cf : CFun) : Bool :=
  Bool.rec ((!Cf.X.main || !semsBits.testBit Cf.fn.id) && (Cf.xpre.isEmpty && Cf.xpost.isEmpty &&
      !semsBits.testBit Cf.fn.id && en.all fun p ↦ !semsBits.testBit p.1))
    (semB en Cf) (semFnsBits.testBit Cf.fn.id)

theorem semOf_isNone (f : FnId) : (FnReg.semOf f).isNone = !semsBits.testBit f := by
  rw [← semsBits_eq, testBit_keyBits, ← lookup_isSome_eq, FnReg.semOf]
  cases FnReg.sems.lookup f <;> rfl

theorem semBK_eq (en : List (FnId × ℕ)) (Cf : CFun) : semBK en Cf = semB en Cf := by
  unfold semBK
  cases h : semFnsBits.testBit Cf.fn.id
  · have hn : FnReg.semFns.lookup Cf.fn.id = none := by
      rw [← Option.not_isSome_iff_eq_none, lookup_isSome_eq, ← testBit_keyBits, semFnsBits_eq, h]
      simp
    simp only [semB, hn, semOf_isNone]
  · rfl

theorem semOf_isSome (f : FnId) : (FnReg.semOf f).isSome = semsBits.testBit f := by
  rw [← Bool.not_not (b := semsBits.testBit f), ← semOf_isNone]
  cases FnReg.semOf f <;> rfl

/-- `faTail` reading the semantic contracts' keys from their bits (`semsBits`), of core data whose contracts are the
registry's: no search of its list. -/
noncomputable def faTailBits (Cf : CFun) : Bool :=
  (semsBits.testBit Cf.fn.id || Cf.fn.loop && !Cf.H.sig.postPR.isEmpty) && !noFA Cf.fn.body

/-- `faOkB` with `faTailBits` for `faTail`, for the kernel (`faOkBK_eq`). -/
noncomputable def faOkBK (j : ℕ) (Cf : CFun) : Bool :=
  !(!(Cf.H.fac.isEmpty && Cf.H.far.isEmpty) || faTailBits Cf || faNeedK Cf) || stmtsAll (faCellB j) Cf.fn.body

theorem faOkBK_eq {j : ℕ} {Cf : CFun} (hsm : Cf.sm = FnReg.semOf) : faOkBK j Cf = faOkB j Cf := by
  rw [faOkBK, faTailBits, faOkB, faPtrK, faTail, hsm, semOf_isSome]

/-- The functions of a ghost family (`lkK`, `vgK`, `cmK`, `stK`, `mlK`), as bits. -/
kernel_lit glBits : ℕ := keyBits (FnReg.lkLoops.map (·.1) ++ FnReg.vgLoops.map (·.1) ++ FnReg.cmLoops.map (·.1) ++
  stLoops.map (·.1) ++ FnReg.mlLoops.map (·.1))

/-- `glOk` reading the ghost families' keys from their bits: a function of no ghost family without a search of their
lists (`glOkK_eq`). -/
noncomputable def glOkK (Cf : CFun) : Bool :=
  Bool.rec (glTail Cf) (glOk Cf) (glBits.testBit Cf.fn.id)

theorem glOkK_eq (Cf : CFun) : glOkK Cf = glOk Cf := by
  unfold glOkK
  cases h : glBits.testBit Cf.fn.id
  · rw [← glBits_eq, testBit_keyBits] at h
    simp only [List.contains_append, Bool.or_eq_false_iff, ← lookup_isSome_eq] at h
    obtain ⟨⟨⟨⟨hl, hv⟩, hc⟩, hs⟩, hm⟩ := h
    simp only [glOk, glOk1, glOk0, lkK, vgK, cmK, stK, mlK, hl, hv, hc, hs, hm, Bool.cond_false]
  · rfl

/-- The frame walk's function the core route checks for compiled function `j` (`frameTab`), `none` off the route. -/
noncomputable def frameOf (j : ℕ) : Option FFun := frameTab.getD j none

/-- **Core data of the deployed guest's function `j`**, its frame walk's function the checked one. -/
def CfOk (Cf : CFun) : Prop :=
  ∃ j, j < nFns ∧ (fnOf j).entryPc = Cf.frame.entry ∧ coreOf j = Cf.fn ∧ frameOf j = some Cf.frame ∧
    Bridge.ctxOf j = Cf.X ∧
    (honB j Cf.fn && resOk Cf && glOk Cf && faOkB j Cf) = true ∧ Cf.sm = FnReg.semOf ∧
    semB (Bridge.entsOf j) Cf = true

/-- **Core data of the deployed guest**, from the tables' entries of function `j` and its checks. -/
theorem cfOk_of {j : ℕ} {f : CompiledFunction} {cf : Fn} {C : Check.Cert} {P : B2C.Plumb} {ex : List (ℕ × ℕ)}
    {en : List (FnId × ℕ)} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {Cf : CFun} (hj : j < nFns)
    (hf : fnOf j = f) (hcf : coreOf j = cf) (hC : certOf j = C.withPows Data.powTree) (hP : B2C.plumbOf j = P)
    (ht : (Bridge.extraOf j, Bridge.entsOf j, Bridge.adviceOf j) = (ex, en, d)) (he : f.entryPc = Cf.frame.entry)
    (hfn : cf = Cf.fn)
    (hX : Bridge.AlignCtx.ofData C.locs ex f.entryPc (j == 1) P Data.powTree Data.jtTrie en Bridge.alignHalt
      f.instructionCount = Cf.X)
    (hfr : frameOf j = some Cf.frame)
    (hb : (honB j Cf.fn && resOk Cf && glOk Cf && faOkB j Cf) = true)
    (hsm : Cf.sm = FnReg.semOf := by rfl)
    (hsb : semB en Cf = true := by rw [← LeanVM.Guest.CoreMode.semBK_eq]; decide +kernel) : CfOk Cf := by
  simp only [Prod.mk.injEq] at ht
  obtain ⟨hex, hen, -⟩ := ht
  have hl : (certOf j).locs = C.locs := by rw [hC]; cases C; rfl
  refine ⟨j, hj, by rw [hf, he], by rw [hcf, hfn], hfr, ?_, hb, hsm, hen ▸ hsb⟩
  rw [← hX, Bridge.ctxOf, hl, hex, hen, hf, hP]

/-- **A callee the context of function `j` names by entry** is a compiled function entered there, one of `j`'s
callees. -/
theorem ctxOf_callee {j t : ℕ} {g : FnId} (h : Check.getF (Bridge.ctxOf j).ents t = some g) :
    (g, t) ∈ Bridge.entsOf j ∧ ∃ c, c < nFns ∧ (fnOf c).entryPc = t ∧ (coreOf c).id = g := by
  simp only [Bridge.ctxOf, Bridge.AlignCtx.ofData] at h
  have hm := Bridge.getF_trieOf h
  obtain ⟨⟨g', t'⟩, hm', he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨hm', ?_⟩
  simp only [Bridge.entsOf, List.mem_map, Prod.mk.injEq] at hm'
  obtain ⟨c, hc, rfl, rfl⟩ := hm'
  exact ⟨c, (Bridge.calleesOf_mem hc).2, rfl, rfl⟩

/-- **No semantic contract in sight**: a function not on the hand-proved list has none, nor has a callee its context
names, and no run of it is exempt from the static checks. -/
theorem CfOk.semNone {Cf : CFun} (h : CfOk Cf) (hn : FnReg.semFns.lookup Cf.fn.id = none) :
    Cf.sm Cf.fn.id = none ∧ (∀ t g, Check.getF Cf.X.ents t = some g → Cf.sm g = none) ∧ Cf.xpre = [] ∧ Cf.xpost = [] := by
  obtain ⟨j, -, -, -, -, hx, -, hsm, hsb⟩ := h
  simp only [semB, hn, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none, List.all_eq_true] at hsb
  obtain ⟨-, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hsb
  refine ⟨by rw [hsm]; exact h3, fun t g hg ↦ ?_, h1, h2⟩
  rw [← hx] at hg
  rw [hsm]
  exact h4 _ (ctxOf_callee hg).1

/-- **The exempt runs of a function on the hand-proved list** are among those its entry allows, those that may be a
linked stream's aside (`CFun.semV`), and all of them where the function has no linked stream (`lkK`); but in a loop
frame run cells its semantic contract may name are guaranteed at return (`faNeed`), the runs its proofs take as
written at entry are its heap signature's, and the cells, runs and pointer runs they take as written by a callee are
that callee's heap signature's guarantees. -/
theorem CfOk.semX {Cf : CFun} (h : CfOk Cf) {x : (CRun → Bool) × (CRun → Bool)}
    (hx : FnReg.semFns.lookup Cf.fn.id = some x) :
    (∀ q ∈ Cf.semV.xpre, x.1 q = true) ∧ (lkK Cf.fn = none → ∀ q ∈ Cf.xpre, x.1 q = true) ∧
      (∀ q ∈ Cf.xpost, x.2 q = true) ∧
      (Cf.fn.loop || !faTail Cf || faNeed Cf) = true ∧ (∀ q ∈ FnReg.semReqOf Cf.fn.id, q ∈ Cf.H.sig.preR) ∧
      ∀ p ∈ FnReg.semPostOf Cf.fn.id,
        (∀ c ∈ p.2.1, c ∈ (Cf.sigOf p.1).post) ∧ (∀ q ∈ p.2.2.1, q ∈ (Cf.sigOf p.1).postR) ∧
          ∀ q ∈ p.2.2.2, q ∈ (Cf.sigOf p.1).postPR := by
  obtain ⟨j, -, -, -, -, -, -, -, hsb⟩ := h
  simp only [semB, hx, Bool.and_eq_true, List.all_eq_true, faNeedK_eq] at hsb
  obtain ⟨-, ⟨⟨⟨⟨h1, hpost⟩, hfa⟩, hreq⟩, hposts⟩, -⟩ := hsb
  refine ⟨fun q hq ↦ ?_, fun hlk q hq ↦ ?_, hpost, hfa, fun q hq ↦ ?_,
    fun p hp ↦ ⟨fun c hc ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩⟩
  · cases hk : lkK Cf.fn with
    | some L =>
      rw [hk] at h1
      exact List.all_eq_true.mp h1 q hq
    | none =>
      rw [hk] at h1
      exact List.all_eq_true.mp h1 q (List.mem_filter.mp hq).1
  · rw [hlk] at h1
    exact List.all_eq_true.mp h1 q hq
  · obtain ⟨q', hq', he⟩ := List.any_eq_true.mp (hreq q hq)
    rwa [CRun.eqK_iff.mp he]
  · obtain ⟨c', hc', he⟩ := List.any_eq_true.mp ((hposts p hp).1.1 c hc)
    rwa [CCell.eqK_iff.mp he]
  · obtain ⟨q', hq', he⟩ := List.any_eq_true.mp ((hposts p hp).1.2 q hq)
    rwa [CRun.eqK_iff.mp he]
  · obtain ⟨q', hq', he⟩ := List.any_eq_true.mp ((hposts p hp).2 q hq)
    rw [Bool.and_eq_true, CRun.eqK_iff, decide_eq_true_eq] at he
    rwa [Prod.ext he.1 he.2]

/-- **No linked stream in sight**: a function with no linked stream's family has no semantic contract with a link,
nor has a callee its context names (`lkCl`). -/
theorem CfOk.lkNone {Cf : CFun} (h : CfOk Cf) (hn : FnReg.lkFams.lookup Cf.fn.id = none) :
    (∀ S, Cf.sm Cf.fn.id = some S → S.lk = none) ∧
      ∀ t g, Check.getF Cf.X.ents t = some g → ∀ S, Cf.sm g = some S → S.lk = none := by
  cases hs : FnReg.semFns.lookup Cf.fn.id with
  | none =>
    obtain ⟨h1, h2, -, -⟩ := h.semNone hs
    refine ⟨fun S hS ↦ ?_, fun t g hg S hS ↦ ?_⟩
    · rw [h1] at hS
      cases hS
    · rw [h2 t g hg] at hS
      cases hS
  | some x =>
    obtain ⟨j, -, -, -, -, hx, -, hsm, hsb⟩ := h
    simp only [semB, hs, Bool.and_eq_true] at hsb
    have hcl := hsb.2.2
    have hfb : lkFamBits.testBit Cf.fn.id = false := by
      rw [← lkFamBits_eq, testBit_keyBits, ← lookup_isSome_eq, hn]
      rfl
    simp only [lkCl, hfb, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hcl
    refine ⟨fun S hS ↦ lkSem_none (by rw [← hsm]; exact hS) hcl.1, fun t g hg S hS ↦ ?_⟩
    rw [← hx] at hg
    exact lkSem_none (by rw [← hsm]; exact hS) (hcl.2 _ (ctxOf_callee hg).1)

/-- `main` has no semantic contract. -/
theorem CfOk.semMain {Cf : CFun} (h : CfOk Cf) (hm : Cf.X.main = true) : Cf.sm Cf.fn.id = none := by
  obtain ⟨j, -, -, -, -, -, -, hsm, hsb⟩ := h
  simp only [semB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hsb
  rw [hsm]
  exact hsb.1.resolve_left (by simp [hm])

/-- **`FnV.of` from the tables at `j`** (the glue's `Fn.«k».tie`) and its frame size (`Checked.fsEq`). -/
theorem FnV.of_tie {j : ℕ} {f : CompiledFunction} {cf : Fn} {C : Check.Cert} {P : B2C.Plumb} {ex : List (ℕ × ℕ)}
    {en : List (FnId × ℕ)} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {fs : ℕ}
    (ht : fnOf j = f ∧ coreOf j = cf ∧ certOf j = C.withPows Data.powTree ∧ B2C.plumbOf j = P ∧
      (Bridge.extraOf j, Bridge.entsOf j, Bridge.adviceOf j) = (ex, en, d)) (hfs : B2C.fsN j = fs) :
    FnV.of j = ⟨C.locs, ex, fs⟩ := by
  obtain ⟨-, -, hC, -, he⟩ := ht
  simp only [Prod.mk.injEq] at he
  rw [FnV.of, hC, he.1, hfs]
  cases C
  rfl

/-- `cfOk_of` from the tables at `j` as one fact (the glue's `Fn.«k».tie`, so the route names a function by its
key, its index only in the glue). -/
theorem cfOk_of_tie {j : ℕ} {f : CompiledFunction} {cf : Fn} {C : Check.Cert} {P : B2C.Plumb} {ex : List (ℕ × ℕ)}
    {en : List (FnId × ℕ)} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {Cf : CFun} (hj : j < nFns)
    (ht : fnOf j = f ∧ coreOf j = cf ∧ certOf j = C.withPows Data.powTree ∧ B2C.plumbOf j = P ∧
      (Bridge.extraOf j, Bridge.entsOf j, Bridge.adviceOf j) = (ex, en, d)) (he : f.entryPc = Cf.frame.entry)
    (hfn : cf = Cf.fn)
    (hX : Bridge.AlignCtx.ofData C.locs ex f.entryPc (j == 1) P Data.powTree Data.jtTrie en Bridge.alignHalt
      f.instructionCount = Cf.X)
    (hfr : frameOf j = some Cf.frame)
    (hb : (honB j Cf.fn && resOk Cf && glOk Cf && faOkB j Cf) = true)
    (hsm : Cf.sm = FnReg.semOf := by rfl)
    (hsb : semB en Cf = true := by rw [← LeanVM.Guest.CoreMode.semBK_eq]; decide +kernel) : CfOk Cf :=
  cfOk_of hj ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 he hfn hX hfr hb hsm hsb

end

end LeanVM.Guest.CoreMode
