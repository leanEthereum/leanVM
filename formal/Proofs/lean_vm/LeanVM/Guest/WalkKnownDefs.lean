/-
  LeanVM.Guest.WalkKnownDefs

  The decided checks of the walks' certificates: the cut obligations of `opening_queries`'
  specializations and loops, of `opening_first` and of `level_queries` follow from the records'
  windows they assume and the statements before the cut (`qwOk`); those of a function that passes
  the window table on are tuples it assumes itself (`passOk`).
-/

module

public import LeanVM.Guest.Glob
public import LeanVM.Guest.Pow
import Mathlib.Tactic.NormNum

/-!
# The walks' certificates, checked

A light module of Bool checks on the certificates (`certOf`) and the core IR (`coreOf`), so a
kernel check `qwOk j pd = true` imports neither the proofs nor the checker's certificates of the
windows (`WalkKnown.lean` reads them).

A function on the way from `open_stacked` to a walk assumes the records' windows of its `queries`
and `n_last` (`qwTag pd`, or `lqTag n pd` where `n_last` is the constant `g^n`). At a cut it hands
on:

* a tuple of its own precondition (the cells of arguments it passes on), or `qwTag pd` on
  `[queries, n_last]` conditional on `n_last`'s cell holding the one-limb word `g^n`
  (`Check.impTag`), from its `lqTag n pd` on `queries` (`lqTupOk`);
* a window bound `(o, i, n)`: the word at `fp[o]·g^i`, if read, is `g^e`, `e < n`. The statements
  before the cut load the pointer in cell `o` from a record `q` at `qWins`, `q` the product of
  `queries` and a slot range checked against `n_last` (`qwTripOk`), and run in order (`flatD`).

A function of the leanPCS opening, from `main`'s raw loop down to `pcs_level` and `pcs_final`,
assumes the window table of its parameter `tabs` (`tagTabs`) and passes that parameter to its
callees, down to `level_positions`. Its cuts hand on that tuple alone (`passOk`).
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check LeanVM.Guest.B1

@[expose] public section

/-- A statement a prefix runs in order: an atom, a call, a conditional call, a dispatch or a
match whose arms are atoms. -/
def flatD : Stmt → Bool
  | .atom _ | .call .. | .callIf .. | .dispatch .. => true
  | .match_ _ arms => arms.all fun a ↦ a.all fun
    | .atom _ => true
    | _ => false
  | _ => false

/-- A statement of a body, by index (a `ret` past its end). -/
def stmtAt (body : List Stmt) (i : ℕ) : Stmt := body.getD i (.ret [])

/-- The certificate's cell of a value. -/
def cellV (C : Cert) (v : V) : ℕ := C.locs.getD v.idx 0

/-- The statements `pre` range check the value `s` against a value in cell `nc`. -/
def rcIn (C : Cert) (pre : List Stmt) (s : V) (nc : ℕ) : Bool :=
  pre.any fun
    | .atom (.rangeCheck x _ _ _ k) => Nat.beq x.idx s.idx && Nat.beq (cellV C k) nc
    | _ => false

/-- The statements `pre` make the value `q` a record below `n_last`: the product of a value in
`queries`' cell and a slot range checked against `n_last`'s, for a tuple `[queries, n_last]` the
certificate assumes at `qwTag pd`. -/
def recIn (C : Cert) (pre : List Stmt) (pd : ℕ) (q : V) : Bool :=
  pre.any fun
    | .atom (.mul d a b) => Nat.beq d.idx q.idx && C.sem.any fun u ↦
        Nat.beq u.1 (qwTag pd) && Nat.beq u.2.length 2 &&
          ((Nat.beq (cellV C a) (u.2.getD 0 0) && rcIn C pre b (u.2.getD 1 0)) ||
            (Nat.beq (cellV C b) (u.2.getD 0 0) && rcIn C pre a (u.2.getD 1 0)))
    | _ => false

/-- **A window bound `m = (o, i, n)` the statements `pre` justify**: path window `i < pwN pd`,
`n` at least `64`, the pointer in cell `o` loaded at `qWins` from a record below `n_last`
(`recIn`). -/
def qwTripOk (C : Cert) (pre : List Stmt) (pd : ℕ) (m : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt m.2.1 (pwN pd) && Nat.ble 64 m.2.2 && pre.any fun
    | .atom (.load w q off) => Nat.beq off qWins && Nat.beq (cellV C w) m.1 && recIn C pre pd q
    | _ => false

/-- The word `l` is `g^e` for `e < 2^20`, on words in `ℕ` (`Pow.gpowM`). -/
def isGPow (l e : ℕ) : Bool := Nat.blt e 1048576 && Nat.beq l (Pow.gpowM e)

theorem isGPow_sound {l e : ℕ} (h : isGPow l e = true) : K.ofBits l = gpowK e := by
  simp only [isGPow, Bool.and_eq_true, Nat.blt_eq] at h
  rw [Nat.eq_of_beq_eq_true h.2, Pow.ofBits_gpowM h.1,
    gpowK_eq (lt_trans h.1 (by unfold u128Bound; norm_num))]

/-- **A tuple `level_queries` hands `opening_queries`**: `qwTag pd` on `[queries, n_last]`,
conditional on `n_last`'s cell holding the one-limb word `g^n`, for an `lqTag n pd` the
certificate assumes of `queries`' cell. -/
def lqTupOk (C : Cert) (pd : ℕ) (t : ℕ × List ℕ) : Bool :=
  Nat.beq t.1 (impTag (qwTag pd) 1 (impImm t.1)) && Nat.beq t.2.length 2 && C.sem.any fun u ↦
    Nat.beq u.1 (lqTag (lqN u.1) pd) && Nat.blt (lqN u.1) 992 && isGPow (impImm t.1) (lqN u.1) &&
      u.2 == [t.2.getD 0 0]

/-- **A cut of a function assuming the records' windows**: no plain bound; each tuple one of its
precondition's or an `lqTupOk`; its window bounds, if any, each a `qwTripOk` of the statements
before it, which run in order. -/
def qwCutOk (C : Cert) (body : List Stmt) (pd : ℕ) (c : Cut) : Bool :=
  c.known.isEmpty && c.sems.all (fun t ↦ C.sem.contains t || lqTupOk C pd t) &&
    (c.knownIf.isEmpty ||
      ((body.take c.start).all flatD && c.knownIf.all (qwTripOk C (body.take c.start) pd)))

/-- **The certificate of function `j`, a function assuming the records' windows at path depth
`pd`**: every cut a `qwCutOk`. -/
noncomputable def qwOk (j pd : ℕ) : Bool :=
  (certOf j).cuts.all (qwCutOk (certOf j) (coreOf j).body pd)

/-! ## A function that passes its tuples on -/

/-- Two lists of cells are equal, by `Nat.beq`. -/
def cellsEqb : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && cellsEqb as bs
  | _, _ => false

theorem cellsEqb_eq : ∀ {a b : List ℕ}, cellsEqb a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [cellsEqb, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, cellsEqb_eq h.2]
  | [], _ :: _, h => by simp [cellsEqb] at h
  | _ :: _, [], h => by simp [cellsEqb] at h

/-- The tuple `t` is one of the certificate's precondition's: the same tag on the same cells. -/
def semHas (C : Cert) (t : ℕ × List ℕ) : Bool :=
  C.sem.any fun u ↦ Nat.beq u.1 t.1 && cellsEqb u.2 t.2

/-- **A cut of a function that passes its tuples on**: no bound, and each tuple one of its
precondition's. -/
def passCutOk (C : Cert) (c : Cut) : Bool :=
  c.known.isEmpty && c.knownIf.isEmpty && c.sems.all (semHas C)

/-- **The certificate of function `j`, a function that hands its callees only what it assumes
itself** (the window table, `tagTabs`, on its own `tabs`): every cut a `passCutOk`. -/
noncomputable def passOk (j : ℕ) : Bool :=
  (certOf j).cuts.all (passCutOk (certOf j))

end
end LeanVM.Guest.End
