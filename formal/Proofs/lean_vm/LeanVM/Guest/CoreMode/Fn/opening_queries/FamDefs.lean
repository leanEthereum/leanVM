/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.FamDefs

  The checks of the opening functions' own residual families (`Fam.lean`): in a loop or `opening_first`, a path window
  read through the run of the path before; in a level-0 specialization, the parity `odd_g` in each branch of its test.
-/

module

public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.CoreMode.Fam.FamDefs

/-!
# The opening functions' own families

A path's run keeps its position's windows from cell `winAt pd` on (`walk_run`). The tie of a path to the one before
(`walk_link`) reads, in the arm of the level they part at, a window of the run before: a word `g^e`, `e < 64`, whose
exponent indexes the split table. `winFam` takes that fact: under the arm of a top-level `match`, the exponent of a
word the arm loads at a path window's offset, through the linked run (`prev`, read back from the links) or through a
run of the frame's own whose cell is a record's window (`ownWin`, level 0's second path).

`oddFam` takes the parity of a level-0 specialization: `odd_g = 1` where its guard `odd_g + 1` is `0`, and `odd_g = g`
in the other branch, which asserts it.

The checks read the events every returning path passes: the top-level atoms and calls of a block (`topEvs`), of an arm
of a top-level `match` (`topArms`), of the nonzero branch of a top-level `ite` (`topElse`).
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- Two values are equal, their numbers compared first. -/
def veq (a b : V) : Bool := Nat.beq a.idx b.idx && decide (a = b)

/-! ## What every returning path passes -/

/-- **The events of a block's top-level atoms and calls**, before its first statement that may return. -/
noncomputable def topEvs : List Stmt → List Ev
  | [] => []
  | .atom a :: ss => .atom a :: topEvs ss
  | .call f args rets :: ss => .call f args rets :: topEvs ss
  | s :: ss => if Memory.noRetR s then topEvs ss else []

/-- **The arms of a block's top-level `match`es on `x`**, before its first statement that may return. -/
noncomputable def topArms (x : V) : List Stmt → List (List (List Stmt))
  | [] => []
  | s :: ss => (match s with
      | .match_ y arms => if veq y x then [arms] else []
      | _ => []) ++ (if Memory.noRetR s then topArms x ss else [])

/-- **The nonzero branches of a block's top-level `ite`s on `c`**, before its first statement that may return. -/
noncomputable def topElse (c : V) : List Stmt → List (List Stmt)
  | [] => []
  | s :: ss => (match s with
      | .ite y _ n => if veq y c then [n] else []
      | _ => []) ++ (if Memory.noRetR s then topElse c ss else [])

/-! ## A path window -/

/-- Where the run of a path of depth `pd` keeps its position's windows. -/
def winAt (pd : ℕ) : ℕ := 4 * pd + 2

/-- **`wp` is the windows' pointer of a record below `nLast`**: the word loaded at `qWins` through `queries·slot`,
`slot` range checked against `nLast`. -/
noncomputable def recPtr (evs : List Ev) (queries nLast wp : V) : Bool :=
  evs.any fun
    | .atom (.load d query k) => veq d wp && Nat.beq k B1.qWins && evs.any fun
        | .atom (.mul d' a b) => veq d' query && veq a queries && evs.any fun
            | .atom (.rangeCheck x _ _ _ k') => veq x b && veq k' nLast
            | _ => false
        | _ => false
    | _ => false

/-- **A cell of a run is a record's window**: `p` is the address of a run whose cell `off` is the word loaded at
offset `i` through a record's windows' pointer (`recPtr`). -/
noncomputable def ownWin (evs : List Ev) (queries nLast p : V) (off i : ℕ) : Bool :=
  evs.any fun
    | .atom (.frameAddr p' run) => veq p' p && match run[off]? with
        | some wv => evs.any fun
            | .atom (.load d wp k) => veq d wv && Nat.beq k i && recPtr evs queries nLast wp
            | _ => false
        | none => false
    | _ => false

/-- The word and the offset of an index `w` or `w·g^j`. -/
def winOf : CIdx → Option (ℕ × ℕ)
  | .val w => some (w, 0)
  | .mono ⟨[(w, 1)], j⟩ => some (w, j)
  | _ => none

/-- **A path window read through a run before**: `e(w·g^j) < n`, `64 + j ≤ n`, under an arm of a top-level `match`
that loads `w` at a path window's offset, of a path of depth `pd`, through `prev` or through a run of the frame's own
whose cell there is a window of a record of `q` below `nl` (`ownWin`). -/
noncomputable def winFam (pd q nl prev : ℕ) (fn : Fn) : CRes → Bool
  | .under g (.lt x (.num n)) => match winOf x with
      | some (w, j) => Nat.ble (64 + j) n && Nat.blt n capE && g.any fun
          | .arm t c => Nat.blt c capE && (topArms (.n t) fn.body).any fun arms ↦
              (topEvs (arms.getD c [])).any fun
                | .atom (.load d p off) => veq d (.n w) && Nat.ble (winAt pd) off &&
                    Nat.blt off (winAt pd + pd / 6) &&
                    (veq p (.n prev) || ownWin (topEvs fn.body) (.n q) (.n nl) p off (off - winAt pd))
                | _ => false
          | _ => false
      | none => false
  | _ => false

/-! ## The parity -/

/-- The events hold a constant `k` of word `g^e` (`Res.powOf1`). -/
noncomputable def constPow (evs : List Ev) (k : V) (e : ℕ) : Bool :=
  evs.any fun
    | .atom (.const d w) => veq d k && Res.powOf1 w == some e
    | _ => false

/-- **`c` is the parity test's guard**: `c = odd + 1` among the events. -/
noncomputable def isGuard (evs : List Ev) (odd c : ℕ) : Bool :=
  evs.any fun
    | .atom (.add d a b) => veq d (.n c) &&
        ((veq a (.n odd) && constPow evs b 0) || (veq b (.n odd) && constPow evs a 0))
    | _ => false

/-- A block asserts `odd = g`. -/
noncomputable def pinsG (odd : ℕ) (ss : List Stmt) : Bool :=
  (topEvs ss).any fun
    | .atom (.assertEq a b) => veq a (.n odd) && constPow (topEvs ss) b 1
    | _ => false

/-- **A bound of `e(odd)`, plus one, under the conditions `g`**: `1` in the zero branch of the parity test, `2` in a
nonzero branch that asserts `odd = g`. -/
noncomputable def oddBound (odd : ℕ) (body : List Stmt) (g : List CCond) : Option ℕ :=
  g.findSome? fun
    | .zero c => if isGuard (topEvs body) odd c then some 1 else none
    | .nonzero c => if (topElse (.n c) body).any (pinsG odd) then some 2 else none
    | _ => none

/-- **`e(odd) < m` as a residual**: `e(odd) < n`, `m ≤ n`; or a cell `[B]·[odd]·g^o` among the cells
`[B]·g^(o + t)`, `t < m`. -/
noncomputable def oddRes (odd m : ℕ) : CRes → Bool
  | .lt (.val x) (.num n) => Nat.beq x odd && Nat.ble m n && Nat.blt n capE
  | .subP ⟨[(a, 1), (b, 1)], o⟩ cs =>
      (Nat.beq a odd && (List.range m).all fun t ↦ cs.contains ⟨[(b, 1)], o + t⟩) ||
        (Nat.beq b odd && (List.range m).all fun t ↦ cs.contains ⟨[(a, 1)], o + t⟩)
  | _ => false

/-- **The parity in a branch of its test**: `oddRes` at the branch's bound (`oddBound`). -/
noncomputable def oddFam (odd : ℕ) (fn : Fn) : CRes → Bool
  | .under g r => match oddBound odd fn.body g with
      | some m => oddRes odd m r
      | none => false
  | _ => false

/-- The linked path's `prev` of a function: the first of its ghost words (`vgLoops`). -/
def prevOf (vg : List (FnId × List ℕ)) (f : FnId) : ℕ := ((vg.lookup f).bind List.head?).getD 0

end

end LeanVM.Guest.CoreMode.Own.opening_queries
