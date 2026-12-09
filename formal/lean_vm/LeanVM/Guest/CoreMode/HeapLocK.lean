/-
  LeanVM.Guest.CoreMode.HeapLocK

  The heap check's walk and items as the kernel evaluates them: `HeapLoc.lean`'s checks with each dispatch on the
  recursor and each case's work in a definition of its own, equal to them.
-/

module

public import LeanVM.Guest.CoreMode.HeapLoc

/-!
# The kernel's form of the lean items' checks

The kernel substitutes a definition's whole body at each unfolding, and a `match` on an inductive type unfolds its
matcher and the type's `casesOn` too, each holding every case: a check whose cases sit in one body pays for all of them
at every use. Here each dispatch is the recursor itself (`Ex.rec`, `Atom.rec`, `Hint.rec`, `Option.rec`, `Prod.rec`)
and each case a call of a small definition, so a step substitutes into the case it takes: the walk over positions
(`stepK`, an atom's step called at once), an item's step (`oneK`, `oneExK`), an atom's items and
obligations (`atomItemsK`, `atomFinK`), a call's items (`callItemK`, `preItemK`), the witnesses (`witAtK`, `witROneK`),
and the items' own checks (`itemK`: `defItem` without the fields it does not read).

Each is equal to the check it replaces (`pieceOkK_eq`, `walkOkK_eq`, `itemsK_eq`), so the generated modules decide
the `K` forms (`pieceOk_of_K`, `walkOk_of_K`, `items_of_K`) and every proof reads the checks of `HeapLoc.lean`.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (natSeq PowTree)

@[expose] public noncomputable section

/-! ## The items -/

/-- A kind's check of `defItem`, from its fields `T x p r1 c r2 r3 X`. -/
abbrev DCase := Tabs → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- **`defItem`'s check of kind `k`**, the kinds tested in the order of their frequency in the guest's items
(loads, runs, bases first): each case a closed term, so that the dispatch substitutes the kind alone and the
case taken then its fields. -/
def defSel (k : ℕ) : DCase :=
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase) (
  Bool.rec (motive := fun _ => DCase)
    (fun T x p r1 c r2 r3 X => Nat.beq k 17 && dSrc T x p r1 c r2 r3 X)
    dJoin (Nat.beq k 16))
    (fun T x p r1 c r2 r3 X => kif (Nat.beq (fld x 301 16) 1) (dEqd T x p r1 c r2 r3 X) (dPfd T x p r1 c r2 r3 X))
    (Nat.beq k 28))
    dPfr (Nat.beq k 30))
    dSum (Nat.beq k 25))
    dAdd (Nat.beq k 24))
    dDiv (Nat.beq k 14))
    dRet (Nat.beq k 20 || Nat.beq k 22))
    dQcov (Nat.beq k 26))
    dHint (Nat.beq k 15))
    dCopy (Nat.beq k 9))
    (fun T x p r1 c r2 r3 X => kif (Nat.beq (fld x 301 16) 3) (dApp T x p r1 c r2 r3 X) (dPrep T x p r1 c r2 r3 X))
    (Nat.beq k 31))
    dQd (Nat.beq k 29))
    (fun T x p r1 c r2 r3 X => !Nat.ble 6 (fld x 297 16) || dDead T x p r1 c r2 r3 X) (Nat.beq k 18))
    (fun T x p r1 c r2 r3 X => !Nat.beq (fld x 297 16) 1 || dEmpty T x p r1 c r2 r3 X) (Nat.beq k 27))
    dConst (Nat.beq k 10))
    dPf (Nat.beq k 12))
    dRdef (Nat.beq k 21))
    dFact (Nat.beq k 11))
    dFac (Nat.beq k 23))
    dMul (Nat.beq k 8))
    dBase (Nat.beq k 13))
    dRun (Nat.beq k 19))
    dLoad (Nat.beq k 7)

/-- **`defItem`**, its fields `r2`, `r3`, `X` read where a kind reads them. -/
def defItemK (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  defSel k T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616)

/-- `witItem`'s kinds 2 to 6 past the run row's lanes `rb`, `rS`, `rlo`, `rhi`. -/
def witRunGo (T : Tabs) (x k p r1 c r2 : ℕ) (q : Bool) (i rb rS rlo rhi : ℕ) : Bool :=
  Nat.blt r1 (kif q T.nQ T.nR) && live (runLane T q (kif q (i + 5) (i + 4))) p &&
  kif (Nat.beq k 2) (Nat.blt rlo 4294967296 && Nat.blt rhi 4294967296 && inRun c rb rS rlo rhi)
  (kif (Nat.beq k 3)
    (natSeq (lane T.F (4 * r2)) fun fa =>
      ltF T (fld x 305 18446744073709551616) r2 p && Nat.blt rlo 4294967296 && Nat.blt fa 4294967296 &&
      Nat.beq (lane T.F (4 * r2 + 1)) rhi &&
      kif (Nat.beq (fld x 297 16) 0) (inRun c rb rS rlo (Nat.add fa 1))
        (natSeq (fld x 169 18446744073709551616) fun k =>
          Nat.beq (fld x 297 16) 1 && Nat.ble 1 k && Nat.ble (Nat.add (Nat.sub k 1) rlo) fa &&
            isM T (fld x 129 1048576) c rb rhi rS &&
            Nat.beq (Nat.add (Nat.mod c 4294967296) (Nat.mul rS k))
              (Nat.add (Nat.mod rb 4294967296) (Nat.mul rS (Nat.mod rhi 4294967296)))))
  (kif (Nat.beq k 4)
    (natSeq (fld x 305 18446744073709551616) fun Y =>
      sideR T p (fld x 129 1048576) (Nat.mod Y 2097152) rlo &&
        sideR T p (fld x 149 1048576) (Nat.mod (Nat.div Y 2097152) 2097152) rhi)
    (runItem T x k p r2 c rb rS rlo rhi)))

/-- `witItem`'s kinds 2 to 6 from the run row's first lane `i`. -/
def witRuns (T : Tabs) (x k p r1 c r2 : ℕ) (q : Bool) (i : ℕ) : Bool :=
  natSeq (runLane T q i) fun rb => natSeq (runLane T q (i + 1)) fun rS =>
  natSeq (runLane T q (i + 2)) fun rlo => natSeq (runLane T q (i + 3)) fun rhi =>
  witRunGo T x k p r1 c r2 q i rb rS rlo rhi

/-- **`witItem`**, the run rows' cases a definition of their own, so that each lane forced substitutes into a small
body. -/
def witItemK (T : Tabs) (x k p r1 c : ℕ) : Bool :=
  kif (Nat.beq k 0) (Nat.blt r1 T.nW && Nat.beq (lane T.W (3 * r1)) c && live (lane T.W (3 * r1 + 1)) p)
  (kif (Nat.beq k 1) (Nat.blt r1 T.nP && Nat.beq (lane T.P r1) c)
  (natSeq (fld x 109 1048576) fun r2 =>
  kif (Nat.beq k 3 && Nat.beq (fld x 301 16) 2) (derItem T x p r2 c)
  (bseq (Nat.beq (fld x 301 16) 1 && !Nat.beq k 6) fun q =>
  natSeq (kif q (6 * r1) (5 * r1)) fun i => witRuns T x k p r1 c r2 q i)))

theorem witItemK_eq : witItemK = witItem := rfl

/-- **One item**, against the tables (`item`). -/
def itemK (T : Tabs) (x : ℕ) : Bool :=
  natSeq (Nat.mod x 32) fun k => natSeq (fld x 5 1048576) fun p => natSeq (fld x 89 1048576) fun r1 =>
  natSeq (fld x 25 18446744073709551616) fun c =>
  kif (Nat.blt k 7) (witItemK T x k p r1 c) (defItemK T x k p r1 c)

/-- Every item of a chunk of the stream (`items`). -/
def itemsK (T : Tabs) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ r => kif (itemK T x) r false) L

/-- A dispatch on a `Bool` applied to the fields: the dispatch of the cases applied. -/
theorem rec_dcase (e t : DCase) (b : Bool) (T : Tabs) (x p r1 c r2 r3 X : ℕ) :
    Bool.rec (motive := fun _ => DCase) e t b T x p r1 c r2 r3 X =
      kif b (t T x p r1 c r2 r3 X) (e T x p r1 c r2 r3 X) := by
  cases b <;> rfl

theorem defItemK_eq : defItemK = defItem := by
  funext T x k p r1 c
  simp only [defItemK, defItem, Exec.natSeq_eq, defSel, rec_dcase]
  -- the kinds are distinct, so both chains take the same case: by cases on the kind below `32`, the rest alike
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | k + 32 =>
    have ne : ∀ n, k + 32 ≠ n → Nat.beq (k + 32) n = false := fun n hn =>
      Bool.eq_false_iff.mpr fun h => hn (Nat.eq_of_beq_eq_true h)
    simp (disch := omega) only [ne, Bool.or_self, Bool.false_and]

theorem itemK_eq : itemK = item := by
  funext T x; simp only [itemK, item, defItemK_eq, witItemK_eq]

theorem itemsK_eq : itemsK = items := by
  funext T L; simp only [itemsK, items, itemK_eq]

theorem items_of_K {T : Tabs} {L : List ℕ} (h : itemsK T L = true) : items T L = true := by rwa [itemsK_eq] at h

/-! ## An item at a position -/

/-- Nothing expected (`Ex.noneB`), by the recursor. -/
def exNoneB (ex : Ex) : Bool :=
  Ex.rec (motive := fun _ => Bool) true (fun _ => false) (fun _ _ _ => false) (fun _ _ _ _ _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ => false) ex

/-- `witAt`'s cases past a read's witness: a cell among cells (kind 18), past the word at a pointer run's cell (30),
of a run extended by the points before it (31), of a run witnessed next (3). -/
def witAtRest (g : G) (fs : List Fr) (x : ℕ) (nx : Ex) : Option Ex :=
  kif (Nat.beq (Nat.mod x 32) 18) ((permJ g (pathY g fs x) x).map fun l => cellsEx l nx)
    (kif (Nat.beq (Nat.mod x 32) 30)
      (kif (Nat.beq (fld x 301 16) 1) (some nx)
        (some (.mem (lane g.T.W (3 * fld x 109 1048576)) (fld x 89 1048576) nx)))
    (kif (Nat.beq (Nat.mod x 32) 31)
      (kif (Nat.beq (fld x 301 16) 3) (some (.pts (fld x 233 18446744073709551616) 1 1 nx))
      (natSeq (lane g.T.R (5 * fld x 89 1048576 + 1)) fun S =>
        some (.pts (Nat.sub (lane g.T.R (5 * fld x 89 1048576)) S) S (kif (Nat.beq (fld x 301 16) 2) 2 1) nx)))
      (kif (Nat.beq (Nat.mod x 32) 3 && Nat.beq (fld x 301 16) 2)
        (some (.witR (fld x 233 18446744073709551616) (fld x 149 1048576) (fld x 369 1048576)
          (lane g.T.F (4 * fld x 109 1048576 + 1)) nx))
        none)))

/-- **A witness of the cell `cw`**, then `nx` (`witAt`). -/
def witAtK (g : G) (fs : List Fr) (x cw : ℕ) (nx : Ex) : Option Ex :=
  kif (witOne g fs x cw) (some nx)
    (kif (Nat.beq (fld x 25 18446744073709551616) cw) (witAtRest g fs x nx) none)

/-- `witROne`'s kind 18 cases (`lv` 1 to 5). -/
def witRDer (g : G) (q : ℕ) (fs : List Fr) (cn : Cn) (cu : Cur) (x c0 S lo hi : ℕ) (nx : Ex) (k lv : ℕ) : Out :=
  kif (Nat.beq k 18 && Nat.beq lv 1 && subRJ g (pathY g fs x) x c0 S lo hi)
    (some (cn, cu, .witR (fld x 25 18446744073709551616) (fld x 129 1048576) (fld x 169 18446744073709551616)
      (fld x 233 18446744073709551616) nx))
  (kif (Nat.beq k 18 && Nat.beq lv 2 && catJ g.T q x c0 S hi)
    (some (cn, cu, .witR c0 S lo (fld x 169 18446744073709551616)
      (.witR (fld x 25 18446744073709551616) S 0 (fld x 233 18446744073709551616) nx)))
  (kif (Nat.beq k 18 && Nat.beq lv 3 && mrgJ g.T q x lo hi)
    (natSeq (fld x 369 1048576) fun n =>
      some (cn, cu, .runs c0 (Nat.mul S n) (Nat.div lo n) (fld x 169 18446744073709551616) S n nx))
  (kif (Nat.beq k 18 && Nat.beq lv 4 && Nat.blt (fld x 169 18446744073709551616) 4294967296)
    (some (cn, cu, .witR c0 S lo (fld x 169 18446744073709551616)
      (.witR c0 S (fld x 169 18446744073709551616) hi nx)))
  (kif (Nat.beq k 18 && Nat.beq lv 5 && Nat.beq (fld x 233 18446744073709551616) hi && Nat.blt lo 4294967296 &&
      Nat.blt (fld x 169 18446744073709551616) 4294967296 &&
      Nat.ble (Nat.add (fld x 169 18446744073709551616) (fld x 369 1048576)) lo &&
      plus c0 (Nat.mul S (fld x 369 1048576)) (fld x 25 18446744073709551616))
    (some (cn, cu, .witR (fld x 25 18446744073709551616) S (fld x 169 18446744073709551616) hi nx)) none))))

/-- **A witness of the run `(c0, S, lo, hi)`**, then `nx` (`witROne`). -/
def witROneK (g : G) (q : ℕ) (fs : List Fr) (cn : Cn) (cu : Cur) (x c0 S lo hi : ℕ) (nx : Ex) : Out :=
  natSeq (Nat.mod x 32) fun k => natSeq (fld x 297 16) fun lv =>
  kif (Nat.beq k 6 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi) (some (cn, cu, nx))
  (kif (Nat.beq k 27 && Nat.beq lv 1 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi) (some (cn, cu, nx))
  (kif (ptsIs x c0 S lo hi) ((ptsEx c0 S lo hi nx).map fun e => (cn, cu, e))
    (witRDer g q fs cn cu x c0 S lo hi nx k lv)))

/-- **A witness of the run `(c0, S, lo, hi)`** (`witROne`): a run in scope (kind 6, most witnesses of a run) tested
first in a small body, else `witROneK`. -/
def witRK (g : G) (q : ℕ) (fs : List Fr) (cn : Cn) (cu : Cur) (x c0 S lo hi : ℕ) (nx : Ex) : Out :=
  kif (Nat.beq (Nat.mod x 32) 6 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi) (some (cn, cu, nx)) (witROneK g q fs cn cu x c0 S lo hi nx)

theorem witRK_eq : witRK = witROne := by
  funext g q fs cn cu x c0 S lo hi nx
  unfold witRK
  cases h : (Nat.beq (Nat.mod x 32) 6 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi)
  · rfl
  · simp only [witROne, Exec.natSeq_eq, h]

/-- A witness expected (`oneEx`'s `wit`). -/
def exWit (g : G) (fs : List Fr) (cn : Cn) (cu : Cur) (x cw : ℕ) : Out :=
  (witAtK g fs x cw .none).map fun e => (cn, cu, e)

/-- The next of `n` runs expected (`oneEx`'s `runs`). -/
def exRuns (g : G) (q : ℕ) (fs : List Fr) (cn : Cn) (cu : Cur) (x c0 S lo hi d n : ℕ) (nx : Ex) : Out :=
  Option.rec (motive := fun _ => Out) none (fun nx' => witRK g q fs cn cu x c0 S lo hi nx')
    (runsNext c0 S lo hi d n nx)

/-- The next of `n` cells expected (`oneEx`'s `pts`). -/
def exPts (g : G) (fs : List Fr) (cn : Cn) (cu : Cur) (x c0 S n : ℕ) (nx : Ex) : Out :=
  Option.rec (motive := fun _ => Out) none (fun nx' => (witAtK g fs x c0 nx').map fun e => (cn, cu, e))
    (ptsNext c0 S n nx)

/-- The next pointer fact of `n` cells expected (`oneEx`'s `ptsP`). -/
def exPtsP (cn : Cn) (cu : Cur) (x c0 S n kk : ℕ) : Out :=
  kif (Nat.beq (Nat.mod x 32) 12 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 369 1048576) kk) ((ptsPNext c0 S n kk).map fun e => (cn, cu, pfuEx x e)) none

/-- A cell of a pointer run expected (`oneEx`'s `mem`). -/
def exMem (cn : Cn) (cu : Cur) (x c0 r : ℕ) (nx : Ex) : Out :=
  natSeq (Nat.mod x 32) fun k =>
    kif ((Nat.beq k 2 || Nat.beq k 3 || Nat.beq k 5) && Nat.beq (fld x 301 16) 1 &&
        Nat.beq (fld x 25 18446744073709551616) c0 && Nat.beq (fld x 89 1048576) r) (some (cn, cu, nx)) none

/-- The witnesses of cells expected (`oneEx`'s `cells`). -/
def exCells (g : G) (fs : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) (l : List CCell) (nx : Ex) : Out :=
  List.rec (motive := fun _ => Out) none
    (fun cc l' _ => kif (cellV g.T (fld x 25 18446744073709551616) cc && witOne g fs x (fld x 25 18446744073709551616))
      (some (cn, cu, cellsEx l' nx)) none) l

/-- The next factor expected (`oneEx`'s `fac`). -/
def exFac (cn : Cn) (cu : Cur) (x : ℕ) (l : List (ℕ × ℕ × ℕ)) (acc fin : ℕ) (nx : Ex) : Out :=
  List.rec (motive := fun _ => Out) none
    (fun f l' _ => Prod.rec (motive := fun _ => Out)
      (fun v oe => Prod.rec (motive := fun _ => Out) (fun o e => facOne cn cu x v o e acc fin l' nx) oe) f) l

/-- A pointer run's witness expected (`oneEx`'s `witQ`). -/
def exWitQ (cn : Cn) (cu : Cur) (x c0 S lo hi kk : ℕ) : Out :=
  kif (Nat.beq (Nat.mod x 32) 26 && Nat.beq (fld x 25 18446744073709551616) c0 &&
      Nat.beq (fld x 129 1048576) S && Nat.beq (fld x 169 18446744073709551616) lo &&
      Nat.beq (fld x 233 18446744073709551616) hi &&
      Nat.beq (Nat.add (Nat.mul (fld x 389 4294967296) 1048576) (fld x 369 1048576)) kk) (some (cn, cu, .none))
    (kif (ptsIs x c0 S lo hi) ((ptsPEx c0 S lo hi kk).map fun e => (cn, cu, e)) none)

/-- **One item at `q` by what is expected** (`oneEx`), by the recursor. -/
def oneExK (g : G) (q : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (ex : Ex) (x : ℕ) :
    Out :=
  Ex.rec (motive := fun _ => Out)
    (oneNone g q si c pp fs cn cu x)
    (fun cw => exWit g fs cn cu x cw)
    (fun r lv arms => srcOne cn cu x r lv arms)
    (fun c0 S lo hi nx _ => witRK g q fs cn cu x c0 S lo hi nx)
    (fun c0 S lo hi => rdefOne q c cn cu x c0 S lo hi)
    (fun l acc fin nx _ => exFac cn cu x l acc fin nx)
    (fun c0 S lo hi kk => exWitQ cn cu x c0 S lo hi kk)
    (fun c0 S lo hi kk => qdefOne q c cn cu x c0 S lo hi kk)
    (fun c0 S n nx _ => exPts g fs cn cu x c0 S n nx)
    (fun c0 S n kk => exPtsP cn cu x c0 S n kk)
    (fun l nx _ => exCells g fs cn cu x l nx)
    (fun c0 r nx _ => exMem cn cu x c0 r nx)
    (fun c0 S lo hi d n nx _ => exRuns g q fs cn cu x c0 S lo hi d n nx)
    ex

theorem oneExK_eq (g : G) (q : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (ex : Ex)
    (x : ℕ) : oneExK g q si c pp fs cn cu ex x = oneEx g q si c pp fs cn cu ex x := by
  cases ex with
  | cells l nx => cases l <;> rfl
  | fac l acc fin nx => rcases l with _ | ⟨⟨v, o, e⟩, l⟩ <;> rfl
  | pts c0 S n nx =>
    show exPts g fs cn cu x c0 S n nx = (match ptsNext c0 S n nx with
      | some nx' => (witAt g fs x c0 nx').map fun e => (cn, cu, e)
      | none => none)
    unfold exPts
    cases ptsNext c0 S n nx <;> rfl
  | runs c0 S lo hi d n nx =>
    show exRuns g q fs cn cu x c0 S lo hi d n nx = (match runsNext c0 S lo hi d n nx with
      | some nx' => witROne g q fs cn cu x c0 S lo hi nx'
      | none => none)
    unfold exRuns
    rw [witRK_eq]
    cases runsNext c0 S lo hi d n nx <;> rfl
  | witR c0 S lo hi nx =>
    show witRK g q fs cn cu x c0 S lo hi nx = witROne g q fs cn cu x c0 S lo hi nx
    rw [witRK_eq]
  | _ => rfl

/-- The kinds a guard applies to (`guardOk`: 3, 5, 6, 11, 18, 26, 31): bit `k` of `2214856808`. -/
theorem guard_bits : ∀ k, k < 32 → Nat.beq (Nat.land (Nat.shiftRight 2214856808 k) 1) 0 =
    !(Nat.beq k 3 || Nat.beq k 5 || Nat.beq k 6 || Nat.beq k 11 || Nat.beq k 18 || Nat.beq k 26 || Nat.beq k 31) := by
  decide +kernel

/-- **An item's guard** (`guardOk`), its kind tested by one bit. -/
def guardOkK (gq x : ℕ) : Bool :=
  natSeq (Nat.mod x 32) fun k =>
    kif (Nat.beq (Nat.land (Nat.shiftRight 2214856808 k) 1) 0) true
      (kif (Nat.beq (fld x 305 18446744073709551616) 0) true (Nat.beq (fld x 305 18446744073709551616) gq))

theorem kif_or3 (b c d : Bool) : kif (!b) true (kif c true d) = (!b || c || d) := by
  cases b <;> cases c <;> rfl

theorem guardOkK_eq : guardOkK = guardOk := by
  funext gq x
  simp only [guardOkK, guardOk, Exec.natSeq_eq]
  rw [guard_bits (Nat.mod x 32) (Nat.mod_lt _ (by decide))]
  exact kif_or3 _ _ _

/-- The kinds `oneNone` takes before the statement's own (9, 10, 11, 13, 16): bit `k` of `77312`. -/
theorem none_bits : ∀ k, k < 32 → Nat.beq (Nat.land (Nat.shiftRight 77312 k) 1) 0 = true →
    Nat.beq k 11 = false ∧ Nat.beq k 13 = false ∧ Nat.beq k 16 = false ∧ Nat.beq k 9 = false ∧
      Nat.beq k 10 = false := by
  decide +kernel

/-- **One item at `q`, nothing expected** (`oneNone`): a kind of the statement's own found by one bit. -/
def oneNoneK (g : G) (q : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) : Out :=
  natSeq (Nat.mod x 32) fun k =>
    kif (Nat.beq (Nat.land (Nat.shiftRight 77312 k) 1) 0) (si cn cu x k) (oneNone g q si c pp fs cn cu x)

theorem oneNoneK_eq : oneNoneK = oneNone := by
  funext g q si c pp fs cn cu x
  simp only [oneNoneK, Exec.natSeq_eq]
  cases h : Nat.beq (Nat.land (Nat.shiftRight 77312 (Nat.mod x 32)) 1) 0
  · rfl
  · obtain ⟨h11, h13, h16, h9, h10⟩ := none_bits (Nat.mod x 32) (Nat.mod_lt _ (by decide)) h
    rw [oneNone, h11, h13, h16, h9, h10]
    rfl

/-- **One item at `q`** (`one`). -/
def oneK (g : G) (q gq : ℕ) (si : SI) (c : Local.Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (ex : Ex) (x : ℕ) :
    Out :=
  kif (guardOkK gq x) (kif (exNoneB ex) (oneNoneK g q si c pp fs cn cu x) (oneExK g q si c pp fs cn cu ex x)) none

theorem oneK_eq : oneK = one := by
  funext g q gq si c pp fs cn cu ex x
  rw [one_eq, oneK, oneExK_eq, guardOkK_eq, oneNoneK_eq]
  cases ex <;> rfl

/-- A position's end (`posEnd`), nothing expected by the recursor. -/
def posEndK (fr : List Fr) (fin : ℕ → Cur → Bool) (I : List ℕ) (cn : Cn) (cu : Cur) (ex : Ex) : Option WS :=
  Cn.rec (motive := fun _ => Option WS) (fun nW nR nF nE nA nPF nQ nEQ k _ =>
    kif (exNoneB ex && fin k cu) (some ⟨I, fr, nW, nR, nF, nE, nA, nPF, nQ, nEQ⟩) none) cn

theorem posEndK_eq : posEndK = posEnd := by
  funext fr fin I cn cu ex; obtain ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, k, s⟩ := cn; cases ex <;> rfl

/-- **The items of position `q`** (`runGo`). -/
def runGoK (g : G) (q gq : ℕ) (si : SI) (c : Local.Ctx) (pp fs fr : List Fr) (fin : ℕ → Cur → Bool) :
    List ℕ → Cn → Cur → Ex → Option WS :=
  fun I => List.rec (motive := fun _ => Cn → Cur → Ex → Option WS) (posEndK fr fin [])
    (fun x xs r cn cu ex => kif (Nat.beq (fld x 5 1048576) q)
      (Option.rec (motive := fun _ => Option WS) none
        (fun t => Prod.rec (motive := fun _ => Option WS)
          (fun cn' t' => Prod.rec (motive := fun _ => Option WS) (fun cu' ex' => r cn' cu' ex') t') t)
        (oneK g q gq si c pp fs cn cu ex x))
      (posEndK fr fin (x :: xs) cn cu ex)) I

theorem runGoK_eq : runGoK = runGo := by
  funext g q gq si c pp fs fr fin I
  induction I with
  | nil => funext cn cu ex; show posEndK fr fin [] cn cu ex = posEnd fr fin [] cn cu ex; rw [posEndK_eq]
  | cons x xs ih =>
    funext cn cu ex
    show kif (Nat.beq (fld x 5 1048576) q)
        (Option.rec (motive := fun _ => Option WS) none
          (fun t => Prod.rec (motive := fun _ => Option WS)
            (fun cn' t' => Prod.rec (motive := fun _ => Option WS)
              (fun cu' ex' => runGoK g q gq si c pp fs fr fin xs cn' cu' ex') t') t)
          (oneK g q gq si c pp fs cn cu ex x))
        (posEndK fr fin (x :: xs) cn cu ex) =
      kif (Nat.beq (fld x 5 1048576) q)
        (match one g q gq si c pp fs cn cu ex x with
        | some (cn', cu', ex') => runGo g q gq si c pp fs fr fin xs cn' cu' ex'
        | none => none)
        (posEnd fr fin (x :: xs) cn cu ex)
    rw [oneK_eq, posEndK_eq, ih]
    cases one g q gq si c pp fs cn cu ex x with
    | none => rfl
    | some t => obtain ⟨cn', cu', ex'⟩ := t; rfl

/-- **A statement's walk** at `q` (`stepWith`). -/
def stepWithK (g : G) (q gq : ℕ) (c : Local.Ctx) (si : SI) (cu : Cur) (fin : ℕ → Cur → Bool)
    (push : List Fr → List Fr) (st : WS) : Option WS :=
  WS.rec (motive := fun _ => Option WS) (fun I fr nW nR nF nE nA nPF nQ nEQ =>
    Prod.rec (motive := fun _ => Option WS) (fun pp fs =>
      Option.rec (motive := fun _ => Option WS) none
        (fun fs => runGoK g q gq si c pp fs (push fs) fin I ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, 0, 0⟩ cu .none)
        (advance c fs)) (popF c.t fr)) st

theorem stepWithK_eq : stepWithK = stepWith := by
  funext g q gq c si cu fin push st
  obtain ⟨I, fr, nW, nR, nF, nE, nA, nPF, nQ, nEQ⟩ := st
  show Prod.rec (motive := fun _ => Option WS) (fun pp fs =>
      Option.rec (motive := fun _ => Option WS) none
        (fun fs => runGoK g q gq si c pp fs (push fs) fin I ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, 0, 0⟩ cu .none)
        (advance c fs)) (popF c.t fr) =
    (match popF c.t fr with
    | (pp, fs) => match advance c fs with
      | some fs => runGo g q gq si c pp fs (push fs) fin I ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, 0, 0⟩ cu .none
      | none => none)
  rw [runGoK_eq]
  cases popF c.t fr with
  | mk pp fs => dsimp only; cases advance c fs <;> rfl

/-! ## The statements -/

/-- A hint's items (`atomItems`' hints). -/
def hintItemsK (q : ℕ) (c : Local.Ctx) (h : Hint) : SI :=
  match h with
  | .log2Ceil (.heap ptr off len) nbits _ _ => bitItem ptr off len nbits
  | h => match hintHeap h with
    | some (ptr, off, len) => hintItem q c ptr off len
    | none => noItem

/-- **An atom's items** (`atomItems`), by the recursor. -/
def atomItemsK (g : G) (q : ℕ) (c : Local.Ctx) (a : Atom) : SI :=
  Atom.rec (motive := fun _ => SI) (fun d e => constItem g q c d e) (fun d a b => addItem q c d a b)
    (fun d a b => mulItem q c d a b) (fun d s0 => copyItem q c d s0) (fun d ptr off => loadItem g q c d ptr off)
    (fun a b => copyItem q c a b) (fun _ _ _ => noItem) (fun _ _ _ _ _ => noItem) (fun _ _ => noItem)
    (fun _ _ _ _ => noItem) (fun _ _ _ => noItem) (fun _ _ => noItem) (fun h => hintItemsK q c h) (fun _ _ => noItem) a

theorem atomItemsK_eq : atomItemsK = atomItems := by
  funext g q c a
  cases a with
  | hint h =>
    cases h with
    | log2Ceil bits nbits floor dst => cases bits <;> rfl
    | _ => rfl
  | _ => rfl

/-- A hint's obligations (`atomFin`'s hints). -/
def hintFinK (h : Hint) : ℕ → Bool :=
  Hint.rec (motive := fun _ => ℕ → Bool) (fun _ _ _ => true) (fun _ _ _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ _ _ _ _ _ => true) (fun _ _ _ _ _ _ => true) (fun _ _ _ => true)
    (fun bits nbits _ _ => Dest.rec (motive := fun _ => ℕ → Bool) (fun _ _ => true)
      (fun _ _ len k => Nat.beq k (min nbits len)) bits)
    (fun _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ => true) h

/-- **An atom's obligations** (`atomFin`), by the recursor. -/
def atomFinK (a : Atom) : ℕ → Bool :=
  Atom.rec (motive := fun _ => ℕ → Bool) (fun _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ => true) (fun _ _ _ k => !Nat.beq k 0) (fun _ _ _ => true) (fun _ _ _ _ => true)
    (fun _ _ _ _ _ _ => true) (fun _ _ _ => true) (fun _ _ _ _ _ => true) (fun _ _ _ _ => true) (fun _ _ _ => true)
    (fun h => hintFinK h)
    (fun _ _ _ => true) a

theorem atomFinK_eq : atomFinK = atomFin := by
  funext a
  cases a with
  | hint h =>
    cases h with
    | log2Ceil bits nbits floor dst => cases bits <;> rfl
    | _ => rfl
  | _ => rfl

/-- An atom's step (`stepAtom`). -/
def stepAtomK (g : G) (st : WS) (q : ℕ) (a : Atom) (c : Local.Ctx) : Option WS :=
  stepWithK g q 0 c (atomItemsK g q c a) Cur.e (fun k _ => atomFinK a k) id st

theorem stepAtomK_eq : stepAtomK = stepAtom := by
  funext g st q a c; simp only [stepAtomK, stepAtom, stepWithK_eq, atomItemsK_eq, atomFinK_eq]

/-- A call's items past its preconditions, its lists used up (`callItem`'s guarantees and equations). -/
def callPostK (q : ℕ) (c : Local.Ctx) (args rets : List V) (retM : List (ℕ × CCell))
    (retEq : List (CCell × CCell)) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
    (kif (Nat.beq k 7)
      (match skipTo cu.pb cu.ib (fld x 369 1048576) with
      | some (s, pb) =>
        kif (Nat.beq (fld x 169 18446744073709551616) 0 && Nat.beq (fld x 149 1048576) cn.nW &&
            Nat.beq (fld x 305 18446744073709551616) 0 &&
            Nat.beq (fld x 233 18446744073709551616) (defSc q c))
          ((sigCellX (callSlot args rets retM) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
            (fld x 25 18446744073709551616) .none).map
            fun e => (cn.setW (fld x 149 1048576 + 1), cu.setPb pb (fld x 369 1048576 + 1), e)) none
      | none => none)
    (kif (Nat.beq k 19)
      (kif (Nat.beq (fld x 297 16) 1)
        (match skipTo cu.rb cu.jb (fld x 369 1048576) with
        | some (s, rb) =>
          (sigRun (callSlot args rets retM) s x (.rdef (fld x 25 18446744073709551616) s.stride
            (fld x 169 18446744073709551616) (fld x 233 18446744073709551616))).map
            fun e => (cn, cu.setRb rb (fld x 369 1048576 + 1), e)
        | none => none)
        (match skipTo cu.qb cu.jq (fld x 369 1048576) with
        | some ((s, offs), qb) => kif (Nat.beq (fld x 297 16) 3)
          ((sigRun (callSlot args rets retM) s x (.qdef (fld x 25 18446744073709551616) s.stride
            (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) (rngGot offs))).map
            fun e => (cn, cu.setQb qb (fld x 369 1048576 + 1), e)) none
        | none => none))
    (callEqK q c args rets retM retEq cn cu x k)))
where
  /-- `callItem`'s equations, guarantee pointer facts and returned words. -/
  callEqK (q : ℕ) (c : Local.Ctx) (args rets : List V) (retM : List (ℕ × CCell)) (retEq : List (CCell × CCell))
      (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
    (kif (Nat.beq k 28 && Nat.beq (fld x 301 16) 1)
      (match nth retEq (fld x 369 1048576) with
      | some (a, b) =>
        kif (b.bases.isEmpty && Nat.beq (fld x 169 18446744073709551616) b.off &&
            Nat.beq (fld x 149 1048576) cn.nEQ && Nat.beq (fld x 233 18446744073709551616) (defSc q c))
          ((sigCellX (callSlot args rets retM) a (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
            (fld x 25 18446744073709551616) .none).map
            fun e => (cn.setEQ (fld x 149 1048576 + 1), cu, e)) none
      | none => none)
    (kif (Nat.beq k 28)
      (match skipTo cu.fb cu.jf (fld x 369 1048576) with
      | some ((s, offs), fb) =>
        kif (Nat.beq (fld x 169 18446744073709551616) (rngGot offs) && Nat.beq (fld x 149 1048576) cn.nPF &&
            Nat.beq (fld x 233 18446744073709551616) (defSc q c))
          ((sigCellX (callSlot args rets retM) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
            (fld x 25 18446744073709551616) .none).map
            fun e => (cn.setPF (fld x 149 1048576 + 1), cu.setFb fb (fld x 369 1048576 + 1), e)) none
      | none => none)
    (kif (Nat.beq k 20)
      (match skipTo cu.mb cu.kb (fld x 369 1048576) with
      | some ((j, s), mb) => match nth rets j with
        | some v => kif (Nat.beq (fld x 89 1048576) cn.nE && Nat.beq (fld x 233 18446744073709551616) (defSc q c) &&
              vIs v (fld x 169 18446744073709551616))
            ((sigCellX (argSlot args) s (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
              (fld x 25 18446744073709551616) .none).map
              fun e => (cn.setE (fld x 89 1048576 + 1), cu.setMb mb (fld x 369 1048576 + 1), e)) none
        | none => none
      | none => none) none)))

/-- A needed pointer fact or pointer run's items (`preItem` past its points and runs). -/
def prePQK (sl : ℕ → Option (ℕ × ℕ)) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  match cu.pp with
  | (s, offs) :: pp => kif (Nat.beq k 12 && Nat.beq (fld x 369 1048576) (rngOf offs))
      ((sigCellX sl s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
        (pfuEx x .none)).map
        fun e => (cn, cu.setPp pp, e)) none
  | [] => match cu.qa with
    | (s, offs) :: qa => kif (Nat.beq k 19 && Nat.beq (fld x 297 16) 2)
        ((sigRun sl s x (.witQ (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
          (fld x 233 18446744073709551616) (qNeed offs))).map fun e => (cn, cu.setQa qa, e)) none
    | [] => none

/-- A needed run's items (`preItem` past its points). -/
def preRK (sl : ℕ → Option (ℕ × ℕ)) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  match cu.ra with
  | s :: ra => kif (Nat.beq k 19 && Nat.beq (fld x 297 16) 0)
      ((sigRun sl s x (.witR (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616) .none)).map fun e => (cn, cu.setRa ra, e))
      none
  | [] => prePQK sl cn cu x k

/-- A needed point's item (`preItem`'s points). -/
def prePK (sl : ℕ → Option (ℕ × ℕ)) (cn : Cn) (cu : Cur) (x k : ℕ) (s : CCell) (pa : List CCell) : Out :=
  kif (Nat.beq k 7 && Nat.beq (fld x 169 18446744073709551616) 1 && Nat.beq (fld x 149 1048576) 1048575)
    ((sigCellX sl s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
      (.wit (fld x 25 18446744073709551616))).map
      fun e => (cn, cu.setPa pa, e)) none

/-- **A needed point or run's items** (`preItem`). -/
def preItemK (sl : ℕ → Option (ℕ × ℕ)) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 18 && Nat.beq (fld x 297 16) 6) (some (cn, (((cu.setPa []).setRa []).setPp []).setQa [], .none)) <|
  List.rec (motive := fun _ => Out) (preRK sl cn cu x k) (fun s pa _ => prePK sl cn cu x k s pa) cu.pa

theorem preItemK_eq : preItemK = preItem := by
  funext sl cn cu x k
  obtain ⟨pa, ra, pb, ib, rb, jb, mb, kb, pp, qa, fb, jf, qb, jq⟩ := cu
  cases pa <;> rfl

/-- **A call's items** (`callItem`). -/
def callItemK (q : ℕ) (c : Local.Ctx) (args rets : List V) (retM : List (ℕ × CCell))
    (retEq : List (CCell × CCell)) (ga : List CCell) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  kif (Nat.beq k 18 && Nat.beq (fld x 297 16) 7) (deadItem q c cn cu x) <|
  kif (Nat.beq k 21) (drunItem q c cn cu x) <|
  kif cu.done (callPostK q c args rets retM retEq cn cu x k) (preItemK (gSlot args ga) cn cu x k)

theorem callItemK_eq : callItemK = callItem := by
  funext q c args rets retM retEq ga cn cu x k
  simp only [callItemK, preItemK_eq]; rfl

/-- **The walk's step** at `q`, by the statement (`stepStmt`). -/
def stepStmtK (g : G) (st : WS) (q : ℕ) (s : Stmt) (c : Local.Ctx) : Option WS :=
  match s with
  | .atom a => stepAtomK g st q a c
  | .ite x z n => stepWithK g q 0 c noItem Cur.e (fun _ _ => true) (branchFr q x true [z, n] c :: ·) st
  | .match_ x arms => stepWithK g q 0 c noItem Cur.e (fun _ _ => true) (branchFr q x false arms c :: ·) st
  | .call f args rets => match g.sigOf f with
    | G => stepWithK g q 0 c (callItemK q c args rets G.retM G.retEq (gargsOf g.ga f args))
        ⟨G.pre, G.preR, G.post, 0, G.postR, 0, G.retM, 0, G.preP, G.prePR, G.postP, 0, G.postPR, 0⟩
        (fun _ cu => cu.done && callFin G (gargsOf g.ga f args)) id st
  | .callIf cv f args => match g.sigOf f with
    | G => stepWithK g q (guardOf cv) c (callIfItem cv args (gargsOf g.ga f args))
        ⟨G.pre, G.preR, [], 0, G.postR, 0, [], 0, G.preP, G.prePR, [], 0, G.postPR, 0⟩
        (fun _ cu => cu.done && callFin G (gargsOf g.ga f args)) id st
  | .ret vs => match g.lp with
    | some (ip, ei) => kif (Nat.beq (q + 1) c.e && Nat.beq c.a 0) (stepWithK g q 0 c (loopRetItem g.m ip ei)
        ⟨g.own.post, g.own.postR, [], 0, [], 0, [], 0, g.own.postP, g.own.postPR, [], 0, [], 0⟩
        (fun _ cu => cu.done && loopFin g.own) id st) none
    | none => stepWithK g q 0 c (retItem g q c vs)
        ⟨g.own.post, g.own.postR, g.own.postN, 0, g.own.postRN, 0, g.own.retM, 0,
          g.own.postP, g.own.postPR, [], 0, [], 0⟩
        (fun k cu => cu.done && cu.mb.isEmpty && cu.pb.isEmpty && cu.rb.isEmpty && retFin g.own k) id st
  | .dispatch .. => none

theorem stepStmtK_eq : stepStmtK = stepStmt := by
  funext g st q s c
  cases s <;> simp only [stepStmtK, stepStmt, stepAtomK_eq, stepWithK_eq, callItemK_eq]
  rfl

/-! ## The walk -/

/-- **The walk's step** at `q` (`step`): by the recursor, an atom's at once. -/
def stepK (g : G) (st : WS) (q : ℕ) (s : Stmt) (c : Local.Ctx) : Option WS :=
  Stmt.rec (motive_1 := fun _ => Option WS) (motive_2 := fun _ => Unit) (motive_3 := fun _ => Unit)
    (fun a => stepAtomK g st q a c) (fun x z n _ _ => stepStmtK g st q (.ite x z n) c)
    (fun x arms _ => stepStmtK g st q (.match_ x arms) c) (fun f args rets => stepStmtK g st q (.call f args rets) c)
    (fun cv f args => stepStmtK g st q (.callIf cv f args) c) (fun _ _ _ _ => none)
    (fun vs => stepStmtK g st q (.ret vs) c) () (fun _ _ _ _ => ()) () (fun _ _ _ _ => ()) s

theorem stepK_eq : stepK = step := by
  funext g st q s c
  cases s <;> simp only [stepK, step, stepStmtK_eq, stepAtomK_eq]
  rfl

/-- A statement other than an atom in `foldK`: `Local.foldS`, then the rest `r` from the triple it returns. -/
def foldKOther (g : G) (s : Stmt) (r : Local.Ctx → ℕ → WS → List ℕ → Option (Local.FoldR WS))
    (c : Local.Ctx) (p : ℕ) (st : WS) (es : List ℕ) : Option (Local.FoldR WS) :=
  Local.bindO (Local.foldS (stepK g) s c p st es) fun t =>
    Prod.rec (motive := fun _ => Option (Local.FoldR WS)) (fun p' t' =>
      Prod.rec (motive := fun _ => Option (Local.FoldR WS)) (fun st' es' => r c p' st' es') t') t

/-- A statement of a block in `foldK`, then the rest `r`: an atom's step called at once. -/
def foldKStep (g : G) (s : Stmt) (r : Local.Ctx → ℕ → WS → List ℕ → Option (Local.FoldR WS)) (c : Local.Ctx)
    (p : ℕ) (st : WS) (es : List ℕ) : Option (Local.FoldR WS) :=
  Stmt.rec (motive_1 := fun _ => Option (Local.FoldR WS)) (motive_2 := fun _ => Unit) (motive_3 := fun _ => Unit)
    (fun a => Local.bindO (stepAtomK g st p a c) fun st' => Local.seqN (Nat.succ p) fun p' => r c p' st' es)
    (fun x z n _ _ => foldKOther g (.ite x z n) r c p st es)
    (fun x arms _ => foldKOther g (.match_ x arms) r c p st es)
    (fun f args rets => foldKOther g (.call f args rets) r c p st es)
    (fun cv f args => foldKOther g (.callIf cv f args) r c p st es)
    (fun x fs args rets => foldKOther g (.dispatch x fs args rets) r c p st es)
    (fun vs => foldKOther g (.ret vs) r c p st es) () (fun _ _ _ _ => ()) () (fun _ _ _ _ => ()) s

/-- **The walk of a block** (`Local.foldL (stepK g)`, `foldK_eq`): an atom's step called at once and the rest handed
its position and state, where `foldL` dispatches on the statement twice and builds and projects a triple. -/
def foldK (g : G) (ss : List Stmt) : Local.Ctx → ℕ → WS → List ℕ → Option (Local.FoldR WS) :=
  List.rec (motive := fun _ => Local.Ctx → ℕ → WS → List ℕ → Option (Local.FoldR WS))
    (fun _ p st es => some (p, st, es)) (fun s _ r => foldKStep g s r) ss

theorem foldKOther_eq (g : G) (s : Stmt) (ss : List Stmt) (c : Local.Ctx) (p : ℕ) (st : WS) (es : List ℕ) :
    foldKOther g s (Local.foldL (stepK g) ss) c p st es = Local.foldL (stepK g) (s :: ss) c p st es := by
  rw [Local.foldL_cons]
  unfold foldKOther Local.consF
  cases Local.foldS (stepK g) s c p st es with
  | none => rfl
  | some t => obtain ⟨p', st', es'⟩ := t; rfl

theorem foldK_eq (g : G) : ∀ (ss : List Stmt) (c : Local.Ctx) (p : ℕ) (st : WS) (es : List ℕ),
    foldK g ss c p st es = Local.foldL (stepK g) ss c p st es
  | [], _, _, _, _ => rfl
  | s :: ss, c, p, st, es => by
    have ih := foldK_eq g ss
    have hr : foldK g ss = Local.foldL (stepK g) ss := by funext c p st es; exact ih c p st es
    show foldKStep g s (foldK g ss) c p st es = _
    rw [hr]
    cases s with
    | atom a =>
      rw [Local.foldL_cons]
      show Local.bindO (stepAtomK g st p a c) (fun st' => Local.seqN (Nat.succ p) fun p' =>
          Local.foldL (stepK g) ss c p' st' es) =
        Local.bindO (Local.leafF (stepK g) (.atom a) c p st es) fun r => Local.foldL (stepK g) ss c r.1 r.2.1 r.2.2
      unfold Local.leafF
      show _ = Local.bindO (Local.bindO (stepAtomK g st p a c) _) _
      cases stepAtomK g st p a c with
      | none => rfl
      | some st' => simp only [Local.bindO_some, Local.seqN_eq]
    | _ => exact foldKOther_eq g _ ss c p st es

/-- **A piece** (`pieceOk`). -/
def pieceOkK (g : G) (exit : ℕ) (ss : List Stmt) (p : ℕ) (st : WS) (es : List ℕ) (p' : ℕ) (st' : WS) : Bool :=
  match foldK g ss (root exit) p st es with
  | some (q, s, e) => Nat.beq q p' && e.isEmpty && frsEq s.fr st'.fr && eqL s.I st'.I &&
      Nat.beq s.nW st'.nW && Nat.beq s.nR st'.nR && Nat.beq s.nF st'.nF && Nat.beq s.nE st'.nE && Nat.beq s.nA st'.nA &&
      Nat.beq s.nPF st'.nPF && Nat.beq s.nQ st'.nQ && Nat.beq s.nEQ st'.nEQ
  | none => false

theorem pieceOkK_eq : pieceOkK = pieceOk := by
  funext g exit ss p st es p' st'; simp only [pieceOkK, pieceOk, foldK_eq, stepK_eq]; rfl

theorem pieceOk_of_K {g : G} {exit : ℕ} {ss : List Stmt} {p : ℕ} {st : WS} {es : List ℕ} {p' : ℕ} {st' : WS}
    (h : pieceOkK g exit ss p st es p' st' = true) : pieceOk g exit ss p st es p' st' = true := by
  rwa [pieceOkK_eq] at h

/-- **The walk from position `p`** (`walkFrom`). -/
def walkFromK (g : G) (ss : List Stmt) (exit p : ℕ) (st : WS) (es : List ℕ) : Option (ℕ × WS) :=
  match foldK g ss (root exit) p st es with
  | some (p', st', []) => (stepWithK g exit 0 (root exit) noItem Cur.e (fun _ _ => true) (fun _ => []) st').map (p', ·)
  | _ => none

/-- **A walk from `p` reaching the body's end** (`walkOk`). -/
def walkOkK (g : G) (ss : List Stmt) (exit p : ℕ) (st : WS) (es : List ℕ) : Bool :=
  match walkFromK g ss exit p st es with
  | some (p', st') => Nat.beq p' exit && done g.T st'
  | none => false

theorem walkOkK_eq : walkOkK = walkOk := by
  funext g ss exit p st es
  simp only [walkOkK, walkOk, walkFromK, walkFrom, foldK_eq, stepK_eq, stepWithK_eq]; rfl

theorem walkOk_of_K {g : G} {ss : List Stmt} {exit p : ℕ} {st : WS} {es : List ℕ}
    (h : walkOkK g ss exit p st es = true) : walkOk g ss exit p st es = true := by
  rwa [walkOkK_eq] at h

/-! ## A piece's statements by the recursors

A piece's statements are `(L.drop a).take n` or `L.drop a ++ R` (at an arm `F` of them), which the kernel reduces
through the structural recursion of `List.drop`, `List.take` and `List.append` at each statement the walk reads. A
check reads the same lists by the recursors (`Core.dropR`, `takeR`, `Core.appR`). -/

/-- `l.take n` by the recursors (`takeR_eq`). -/
def takeR {α : Type} (l : List α) (n : ℕ) : List α :=
  List.rec (motive := fun _ => ℕ → List α) (fun _ => [])
    (fun a _ r n => Nat.rec (motive := fun _ => List α) [] (fun m _ => a :: r m) n) l n

theorem takeR_eq {α : Type} : ∀ (l : List α) (n : ℕ), takeR l n = l.take n
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => congrArg (a :: ·) (takeR_eq l n)

theorem pieceOk_take {g : G} {exit : ℕ} (F : List Stmt → List Stmt) {l : List Stmt} {a n p : ℕ} {st : WS}
    {es : List ℕ} {p' : ℕ} {st' : WS} (h : pieceOk g exit (F (takeR (Core.dropR l a) n)) p st es p' st' = true) :
    pieceOk g exit (F ((l.drop a).take n)) p st es p' st' = true := by
  rwa [takeR_eq, Core.dropR_eq] at h

theorem walkOk_drop {g : G} (F : List Stmt → List Stmt) {l : List Stmt} {a exit p : ℕ} {st : WS} {es : List ℕ}
    (h : walkOk g (F (Core.dropR l a)) exit p st es = true) : walkOk g (F (l.drop a)) exit p st es = true := by
  rwa [Core.dropR_eq] at h

theorem walkOk_app {g : G} (F : List Stmt → List Stmt) {l r : List Stmt} {a exit p : ℕ} {st : WS} {es : List ℕ}
    (h : walkOk g (F (Core.appR (Core.dropR l a) r)) exit p st es = true) :
    walkOk g (F (l.drop a ++ r)) exit p st es = true := by
  rwa [Core.appR_eq, Core.dropR_eq] at h

/-! ## The certificate's tries as literals

A check of a function with several pieces reads its residuals and frame run cells from trie literals stated once
(`gOfL`), so that no piece's check builds the tries again. -/

section
variable {T : Tabs} {pows : PowTree} {sigOf : FnId → HSig} {f : Fn} {H : HCert} {RT : Exec.Trie CRes}
  {FT : Exec.Trie (ℕ × ℕ)} (hR : trieFrom H.res 0 .nil = RT) (hF : trieFrom H.fas 0 .nil = FT)
include hR hF

theorem pieceOk_of_L {exit : ℕ} {ss : List Stmt} {p : ℕ} {st : WS} {es : List ℕ} {p' : ℕ} {st' : WS}
    (h : pieceOkK (gOfL T pows sigOf f H hR hF) exit ss p st es p' st' = true) :
    pieceOk (gOf T pows sigOf f H) exit ss p st es p' st' = true := by
  rw [← gOfL_eq hR hF]; exact pieceOk_of_K h

theorem walkOk_of_L {ss : List Stmt} {exit p : ℕ} {st : WS} {es : List ℕ}
    (h : walkOkK (gOfL T pows sigOf f H hR hF) ss exit p st es = true) :
    walkOk (gOf T pows sigOf f H) ss exit p st es = true := by
  rw [← gOfL_eq hR hF]; exact walkOk_of_K h

theorem pieceOk_of_LA {x r exit : ℕ} {ss : List Stmt} {p : ℕ} {st : WS} {es : List ℕ} {p' : ℕ} {st' : WS}
    (h : pieceOkK (gArmL T pows sigOf f H x r hR hF) exit ss p st es p' st' = true) :
    pieceOk (gArm T pows sigOf f H x r) exit ss p st es p' st' = true := by
  rw [← gArmL_eq hR hF]; exact pieceOk_of_K h

theorem walkOk_of_LA {x r : ℕ} {ss : List Stmt} {exit p : ℕ} {st : WS} {es : List ℕ}
    (h : walkOkK (gArmL T pows sigOf f H x r hR hF) ss exit p st es = true) :
    walkOk (gArm T pows sigOf f H x r) ss exit p st es = true := by
  rw [← gArmL_eq hR hF]; exact walkOk_of_K h

end

end

end LeanVM.Guest.CoreMode.HLoc
