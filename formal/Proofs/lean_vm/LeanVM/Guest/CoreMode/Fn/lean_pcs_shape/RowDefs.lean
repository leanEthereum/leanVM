/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowDefs

  A residual on the counts of the leanPCS shape record, decided by evaluating it at every row of the
  guest's `LEAN_PCS_*` tables.
-/

module

public import LeanVM.Guest.CoreMode.Defs
public import LeanVM.Guest.Data.Consts
public import LeanVM.Core.Compiled
import LeanVM.Guest.GuestConst

/-!
# Residuals decided on the rows of the shape tables

The leanPCS verifier reads its counts from the shape record `lean_pcs_shape` writes from the `LEAN_PCS_*`
tables, one row a size `n` and a level `l`. At an honest instance of a function under `lean_pcs_open`,
the count values of its frame are powers of `g` whose exponents are fields of one row
(`Fn/lean_pcs_shape/ShapeQ.lean`). So a residual over those values holds at every honest instance when it
holds at every row.

* `rowFields n l`: the fields of row `(n, l)`, by code (the list's index), read from the tables.
* `rowsOf kind`: the rows a function can be at, by kind: `0` a size alone (level `0`), `1` every
  level, `2` the levels before the final one, `3` the final level, `4` level `0`, `5` the levels
  between the first and the final, `6` the levels after the first.
* `evalRes env r`: a residual `r` at an assignment `env` of exponents to value numbers. An index is
  a number, a listed value or a monomial of listed values. A cell is compared with a run's base
  through the listed values' exponents, the other bases equal.
* `rowFam kind vals`: the family of a function whose listed values `vals` (value number, field code)
  are at the rows of `kind`: `r` holds at each of them. Its soundness is
  `Fn/lean_pcs_shape/RowSound.lean`'s `rowFam_sound`.

The same evaluation in Python is `scripts/core-mode/fn/lean_pcs_shape.py`'s `row_fam`, which the rule
files' `fam` hooks call: the solver states a residual only when it accepts it.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-! ## The rows -/

/-- Entry `i` of a table, its low limb. -/
noncomputable def tab (a : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (elemR a i (0, 0, 0)).1

/-- The index of size `n` in the per-size tables. -/
def sizeAt (n : ℕ) : ℕ := Nat.sub n (guest_const% LEAN_PCS_MIN_VARIABLES)

/-- The index of row `(n, l)` in the per-level tables. -/
def rowAt (n l : ℕ) : ℕ := Nat.add (Nat.mul (sizeAt n) (guest_const% LEAN_PCS_MAX_LEVELS)) l

/-- The levels of size `n`. -/
noncomputable def levelsOf (n : ℕ) : ℕ := tab Data.arr_LEAN_PCS_LEVELS (sizeAt n)

/-- **The fields of row `(n, l)`**, by code: `0` the queries, `1` and `2` their quotient and
remainder by `RES_BATCH`, `3` the squeezes less two, `4` the squeezes, `5` the fold grind, `6` the
pair, `7` the windows less one, `8` the windows, `9` the variables left from `LEAN_PCS_LEVEL_MU_MIN`, `10` the
variables left, `11` the cap's depth from `LEAN_PCS_CAP_MIN`, `12` the cap's leaves, `13` the levels less
two, `14` the levels less one, `15` the final polynomial's variables less one, `16`
`n - LEAN_PCS_FOLD_0`, `17` `n - LEAN_PCS_MIN_VARIABLES`, `18` the level, `19` the tree's depth, `20` the
cap's depth, `21` `n`, `22` the levels, `23` the final polynomial's variables. -/
noncomputable def rowFields (n l : ℕ) : List ℕ :=
  [tab Data.arr_LEAN_PCS_Q (rowAt n l),
    Nat.div (tab Data.arr_LEAN_PCS_Q (rowAt n l)) (guest_const% RES_BATCH),
    Nat.mod (tab Data.arr_LEAN_PCS_Q (rowAt n l)) (guest_const% RES_BATCH),
    Nat.sub (tab Data.arr_LEAN_PCS_SQZ (rowAt n l)) 2,
    tab Data.arr_LEAN_PCS_SQZ (rowAt n l),
    tab Data.arr_LEAN_PCS_GRIND (rowAt n l),
    tab Data.arr_LEAN_PCS_PAIR (rowAt n l),
    Nat.sub (tab Data.arr_LEAN_PCS_W (rowAt n l)) 1,
    tab Data.arr_LEAN_PCS_W (rowAt n l),
    Nat.sub (tab Data.arr_LEAN_PCS_MU (rowAt n l)) (guest_const% LEAN_PCS_LEVEL_MU_MIN),
    tab Data.arr_LEAN_PCS_MU (rowAt n l),
    Nat.sub (tab Data.arr_LEAN_PCS_CAPD (rowAt n l)) (guest_const% LEAN_PCS_CAP_MIN),
    Nat.pow 2 (tab Data.arr_LEAN_PCS_CAPD (rowAt n l)),
    Nat.sub (levelsOf n) 2,
    Nat.sub (levelsOf n) 1,
    Nat.sub (tab Data.arr_LEAN_PCS_YR (sizeAt n)) 1,
    Nat.sub n (guest_const% LEAN_PCS_FOLD_0),
    sizeAt n,
    l,
    tab Data.arr_LEAN_PCS_PAIR_DEPTH (tab Data.arr_LEAN_PCS_PAIR (rowAt n l)),
    tab Data.arr_LEAN_PCS_CAPD (rowAt n l),
    n,
    levelsOf n,
    tab Data.arr_LEAN_PCS_YR (sizeAt n)]

/-- Field `code` of row `(n, l)`, `0` past the last code. -/
noncomputable def field (n l code : ℕ) : ℕ := elemR (rowFields n l) code 0

/-- The levels of size `n` a function of kind `kind` can be at. -/
noncomputable def levelsAt (kind n : ℕ) : List ℕ :=
  elemR [[0], List.range (levelsOf n), List.range (Nat.sub (levelsOf n) 1),
      [Nat.sub (levelsOf n) 1], [0],
    List.range' 1 (Nat.sub (levelsOf n) 2), List.range' 1 (Nat.sub (levelsOf n) 1)] kind []

/-- **The rows of a kind**, over the sizes from `LEAN_PCS_MIN_VARIABLES` to `LEAN_PCS_MAX_VARIABLES`. -/
noncomputable def rowsOf (kind : ℕ) : List (ℕ × ℕ) :=
  (List.range' (guest_const% LEAN_PCS_MIN_VARIABLES)
    (Nat.sub (Nat.succ (guest_const% LEAN_PCS_MAX_VARIABLES))
        (guest_const% LEAN_PCS_MIN_VARIABLES))).flatMap fun n ↦
      (levelsAt kind n).map fun l ↦ (n, l)

/-! ## A residual at exponents -/

/-- The exponent `env` gives value `v`. -/
def envGet : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | p :: env, v => bif Nat.beq p.1 v then some p.2 else envGet env v

/-- A monomial's bases split by `env`: the exponent of the listed bases' product, and the other
bases in order. -/
def splitB (env : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | [] => (0, [])
  | b :: l => match envGet env b.1 with
    | some x => (Nat.add (Nat.mul x b.2) (splitB env l).1, (splitB env l).2)
    | none => ((splitB env l).1, b :: (splitB env l).2)

/-- The exponent of a cell's part over listed values, its offset included. -/
def expC (env : List (ℕ × ℕ)) (c : CCell) : ℕ := Nat.add (splitB env c.bases).1 c.off

/-- A cell's bases that `env` does not list. -/
def restC (env : List (ℕ × ℕ)) (c : CCell) : List (ℕ × ℕ) := (splitB env c.bases).2

/-- The exponent of an index: a number, a listed value, a monomial of listed values. -/
def expI (env : List (ℕ × ℕ)) : CIdx → Option ℕ
  | .num n => some n
  | .val v => envGet env v
  | .mono c => bif (restC env c).isEmpty then some (expC env c) else none

/-- The bound below which a word `g^y` is read as its exponent (`CoreMode.capE`). -/
def cap : ℕ := 4611686018427387904

/-- `e(a) < e(b)`, both exponents known. -/
def ltB (env : List (ℕ × ℕ)) (a b : CIdx) : Bool :=
  match expI env a, expI env b with
  | some x, some y => Nat.blt x y && Nat.blt y cap
  | _, _ => false

/-- A branch condition that fails at `env`: an arm of a listed selector whose exponent is another.
-/
def condNo (env : List (ℕ × ℕ)) : CCond → Bool
  | .arm x j => match envGet env x with
    | some e => !Nat.beq e j && Nat.blt e cap && Nat.blt j cap
    | none => false
  | _ => false

/-- The `j` with `c = b · g^(S j)`: the unlisted bases equal, the listed parts' exponents `S j`
apart. -/
def stepOf (env : List (ℕ × ℕ)) (c b : CCell) (S : ℕ) : Option ℕ :=
  bif basesEqK (restC env c) (restC env b) && Nat.ble (expC env b) (expC env c) && Nat.blt 0 S &&
      Nat.beq (Nat.mod (Nat.sub (expC env c) (expC env b)) S) 0 then
    some (Nat.div (Nat.sub (expC env c) (expC env b)) S)
  else none

/-- The cell is one of the run's. -/
def subB (env : List (ℕ × ℕ)) (c : CCell) (r : CRun) : Bool :=
  match stepOf env c r.base r.stride, expI env r.lo, expI env r.hi with
  | some j, some lo, some hi => Nat.ble lo j && Nat.blt j hi && Nat.blt hi cap
  | _, _, _ => false

/-- Every cell of the first run is one of the second's, the second's stride dividing the first's:
cell `j` of the first is cell `t + (S / S') j` of the second. An empty first run passes. -/
def subRB (env : List (ℕ × ℕ)) (q r : CRun) : Bool :=
  Nat.beq (Nat.mod q.stride r.stride) 0 &&
    match stepOf env q.base r.base r.stride, expI env q.lo, expI env q.hi, expI env r.lo,
        expI env r.hi with
    | some t, some ql, some qh, some rl, some rh =>
      Nat.blt ql cap && Nat.blt qh cap && Nat.blt rl cap && Nat.blt rh cap &&
        (Nat.ble qh ql ||
          (Nat.ble rl (Nat.add t (Nat.mul (Nat.div q.stride r.stride) ql)) &&
            Nat.blt (Nat.add t (Nat.mul (Nat.div q.stride r.stride) (Nat.sub qh 1))) rh))
    | _, _, _, _, _ => false

/-- Two cells have one address: the unlisted bases equal, the listed parts' exponents equal. -/
def eqB (env : List (ℕ × ℕ)) (c c' : CCell) : Bool :=
  basesEqK (restC env c) (restC env c') && Nat.beq (expC env c) (expC env c')

/-- **A residual at the exponents `env`.** `nz` is refused: no family of the rows states it. -/
def evalRes (env : List (ℕ × ℕ)) : CRes → Bool
  | .lt a b => ltB env a b
  | .nz _ => false
  | .sub c r => subB env c r
  | .subR q r => subRB env q r
  | .under g r => g.any (condNo env) || evalRes env r
  | .subP c cs => cs.any (eqB env c)

/-! ## The family -/

/-- The exponents of the listed values `vals` (value number, field code) at the row `p`. -/
noncomputable def envAt (vals : List (ℕ × ℕ)) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  vals.map fun vc ↦ (vc.1, field p.1 p.2 vc.2)

/-- **A residual that holds at every row of `kind`**, the listed values at the row's fields. -/
noncomputable def rowFam (kind : ℕ) (vals : List (ℕ × ℕ)) (_ : Fn) (r : CRes) : Bool :=
  (rowsOf kind).all fun p ↦ evalRes (envAt vals p) r

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
