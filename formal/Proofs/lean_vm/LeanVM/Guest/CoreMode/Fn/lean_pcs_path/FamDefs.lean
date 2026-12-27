/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_path.FamDefs

  The check of `lean_pcs_path`'s own residual family (`Fam.lean`): a window read through a record's
  windows pointer, a merged path's hinted owner before the path, and the arm of its part's dispatch.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.FamDefs
public import LeanVM.Guest.B1.LeanPcs.PathT

/-!
# `lean_pcs_path`'s own family

`pathFam` is three families of residuals.

`pathWinFam`: the exponent of a window read through the windows pointer of the path's record, of the
record before or of a merge's hinted owner's (`winsPtr`). A record keeps that pointer at `REC_WINS`:
`w` words `g^e`, `e < 64`, then the cap leaf's index. The exponents index the split tables and pick
`shake_window`'s and `shake_part`'s functions.

`ownerFam`: `e(owner) < e(xi)`, from the body's range check of the owner against `xi·g⁻¹`. A merged
path reads its owner's record `links·g^(LEAN_PCS_REC·(o + 1))`, the owner `g^o`, the counter
`xi = g^n`.

`partFam`: `2^b - 3 < e(part)`. A merged path that parts at a bit `b ≥ 2` dispatches on `shake_part`'s
functions with the selector `g^a`, `a = 2^b - 2 + (the window's bits below b)`.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_path

open LeanVM.Guest LeanVM.Core
open LeanVM.Guest.B1.LeanPcs
open LeanVM.Guest.CoreMode.Own.opening_queries (veq winOf)

@[expose] public section

/-- **`p` is a record's windows pointer**: the word a top-level load of the body reads at `REC_WINS`
through the path's record, the record before or, at a tie `c ≥ 3`, the owner's record. -/
noncomputable def winsPtr (c : ℕ) (body : List Stmt) (p : V) : Bool :=
  body.any fun
    | .atom (.load d r k) => veq d p && Nat.beq k recWins &&
        (veq r ppRec || veq r ppPrev || (Nat.ble 3 c && veq r (.n (ppOrec (c - 3)))))
    | _ => false

/-- **`e(x) < n` for a window `x`**: `x` is `v` or `v·g^j`, `64 + j ≤ n`, `v` the word a top-level
load of the body reads at an offset below `w` through a record's windows pointer. -/
noncomputable def winLt (c w : ℕ) (body : List Stmt) (x : CIdx) (n : ℕ) : Bool :=
  match winOf x with
  | some (v, j) => Nat.ble (64 + j) n && Nat.blt n capE && body.any fun
      | .atom (.load d p i) => veq d (.n v) && Nat.blt i w && winsPtr c body p
      | _ => false
  | none => false

/-- **A window read through a record's windows pointer**, at the tie `c` of `w` windows:
`e(v·g^j) < n`, `64 + j ≤ n`, under any branch conditions or none. -/
noncomputable def pathWinFam (c w : ℕ) (fn : Fn) : CRes → Bool
  | .under _ (.lt x (.num n)) => winLt c w fn.body x n
  | .lt x (.num n) => winLt c w fn.body x n
  | _ => false

/-- **`e(owner) < e(xi)`** at a tie `c ≥ 3`: the hinted owner's exponent below the path's counter's.
-/
def ownerLt (c : ℕ) : CRes → Bool
  | .lt (.val a) (.val b) => Nat.ble 3 c && Nat.beq a (ppOwner (c - 3)) && veq (.n b) ppXi
  | _ => false

/-- **A merged path's hinted owner is an earlier path**: `ownerLt`, under any branch conditions or
none. -/
def ownerFam (c : ℕ) : CRes → Bool
  | .under _ r => ownerLt c r
  | r => ownerLt c r

/-- **`k < e(part)`**, `k ≤ 2^b - 3`, at a tie `c ≥ 3` of parting bit `b ≥ 2`: the selector of the
part's dispatch past the arms of fewer than `b` levels. -/
def partLt (c w : ℕ) : CRes → Bool
  | .lt (.num k) (.val v) =>
      Nat.ble 3 c && Nat.ble 2 (ppB (c - 3)) && Nat.ble k (2 ^ ppB (c - 3) - 3) &&
      Nat.beq v (ppPartV (ppB (c - 3)) (ppMergeX (c - 3) w))
  | _ => false

/-- **The arm of a merged path's part is of the parting bit's levels at least**: `partLt`, under any
branch conditions or none. -/
def partFam (c w : ℕ) : CRes → Bool
  | .under _ r => partLt c w r
  | r => partLt c w r

/-- **`lean_pcs_path`'s family**, at the tie `c` of `w` windows: a window read through a record's windows
pointer (`pathWinFam`), a merged path's owner before the path (`ownerFam`), or the arm of its part's
dispatch (`partFam`). -/
noncomputable def pathFam (c w : ℕ) (fn : Fn) (x : CRes) : Bool :=
  pathWinFam c w fn x || ownerFam c x || partFam c w x

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_path
