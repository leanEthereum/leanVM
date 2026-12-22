/-
  LeanVM.Guest.CoreMode.Fn.pcs_path.FamDefs

  The check of `pcs_path`'s own residual family (`Fam.lean`): a window read through a record's windows pointer.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.FamDefs
public import LeanVM.Guest.B1.Pcs.PathT

/-!
# `pcs_path`'s own family

A path's record keeps at `REC_WINS` the pointer to its position's windows, `w` words `g^e`, `e < 64`, then the cap
leaf's index. `pcs_path` reads windows through the windows pointer of its own record, of the record before and, at a
merge, of its hinted owner's record, and their exponents index the split tables and pick `shake_window`'s and
`shake_part`'s functions. `pathWinFam` takes that fact: the exponent of a word a top-level load of the body reads at an
offset below `w` through such a pointer (`winsPtr`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_path

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1.Pcs
open LeanVM.Guest.CoreMode.Own.opening_queries (veq winOf)

@[expose] public section

/-- **`p` is a record's windows pointer**: the word a top-level load of the body reads at `REC_WINS` through the
path's record, the record before or, at a tie `c ≥ 3`, the owner's record. -/
noncomputable def winsPtr (c : ℕ) (body : List Stmt) (p : V) : Bool :=
  body.any fun
    | .atom (.load d r k) => veq d p && Nat.beq k recWins &&
        (veq r ppRec || veq r ppPrev || (Nat.ble 3 c && veq r (.n (ppOrec (c - 3)))))
    | _ => false

/-- **`e(x) < n` for a window `x`**: `x` is `v` or `v·g^j`, `64 + j ≤ n`, `v` the word a top-level load of the body
reads at an offset below `w` through a record's windows pointer. -/
noncomputable def winLt (c w : ℕ) (body : List Stmt) (x : CIdx) (n : ℕ) : Bool :=
  match winOf x with
  | some (v, j) => Nat.ble (64 + j) n && Nat.blt n capE && body.any fun
      | .atom (.load d p i) => veq d (.n v) && Nat.blt i w && winsPtr c body p
      | _ => false
  | none => false

/-- **A window read through a record's windows pointer**, at the tie `c` of `w` windows: `e(v·g^j) < n`,
`64 + j ≤ n`, under any branch conditions or none. -/
noncomputable def pathWinFam (c w : ℕ) (fn : Fn) : CRes → Bool
  | .under _ (.lt x (.num n)) => winLt c w fn.body x n
  | .lt x (.num n) => winLt c w fn.body x n
  | _ => false

end

end LeanVM.Guest.CoreMode.Own.pcs_path
