/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorDefs

  The leanPCS verifier's stream cursor on the rows of the guest's `LEAN_PCS_*` tables: where a level's
  cursor stands in the opening proof's stream, and a residual on cursor values decided at every row.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowDefs
import LeanVM.Guest.GuestConst

/-!
# The stream cursor on the rows

`lean_pcs_open` hints one stream of `LEAN_PCS_STREAM_CAP` scalars and each level reads its own from a cursor
it loads from its chain record. Where the cursor stands depends on the size `n` and the level `l`:
the levels before it have read their words.

* `readsOf n l`: the words level `l` reads. A level before the final one reads its fold rounds'
  words, two a round, three where the level grinds, then the next root's two words, the
  out-of-domain value and the query nonce. The final level reads its fold rounds' words, the final
  polynomial's `2^yr` words, the query nonce and the closing rounds' `2 yr` words.
* `curOff n l`: the cursor's offset at level `l`, the sum of the earlier levels' reads.
* `curField n l code`: a cursor value's offset at the row, by code: `0` at the level's start, `1`
  after its fold rounds, `2` after the final polynomial and the nonce.
* `substRes u al r`: the residual `r` with each value `v` of `al` replaced by the word of the slot
  `u` times `g^x`, `(v, x) ∈ al`. It holds where `r` does when the values are those products
  (`CursorSound.lean`).
* `curFam u kind vals curs`: the family of a function whose listed counts `vals` are at the rows of
  `kind` and whose cursor values `curs` (value number, code) stand at the row's offsets past the
  stream's word, the slot `u`: `r` holds at each row.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Guest LeanVM.Core

@[expose] public section

/-! ## The cursor's offsets -/

/-- The words a fold round reads at a level of grind width `b`: its two coefficients, and its nonce
where it grinds. -/
def roundReads (b : ℕ) : ℕ := bif Nat.beq b 0 then 2 else 3

/-- The fold rounds of level `l`. -/
def foldsOf (l : ℕ) : ℕ := bif Nat.beq l 0 then guest_const% LEAN_PCS_FOLD_0 else guest_const% LEAN_PCS_FOLD

/-- The words level `l` of size `n` reads after its fold rounds: before the final level the next
root's two words, the out-of-domain value and the query nonce; at the final level the final
polynomial's `2^yr` words, the query nonce and the closing rounds' `2 yr` words. -/
noncomputable def tailOf (n l : ℕ) : ℕ :=
  bif Nat.beq (Nat.succ l) (levelsOf n) then
    Nat.add (Nat.succ (Nat.pow 2 (field n l 23))) (Nat.mul 2 (field n l 23))
  else 4

/-- **The words level `l` of size `n` reads.** -/
noncomputable def readsOf (n l : ℕ) : ℕ :=
  Nat.add (Nat.mul (roundReads (field n l 5)) (foldsOf l)) (tailOf n l)

/-- **The cursor's offset at level `l`** of size `n`: the earlier levels' reads. -/
noncomputable def curOff (n : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun l acc ↦ Nat.add acc (readsOf n l)

/-- **A cursor value's offset at the row `(n, l)`**, by code: `0` at the level's start, `1` after
its fold rounds, `2` after the final polynomial and the nonce. -/
noncomputable def curField (n l code : ℕ) : ℕ :=
  elemR [curOff n l, Nat.add (curOff n l) (Nat.mul (roundReads (field n l 5)) (foldsOf l)),
    Nat.add (Nat.add (curOff n l) (Nat.mul (roundReads (field n l 5)) (foldsOf l)))
      (Nat.succ (Nat.pow 2 (field n l 23)))] code 0

/-! ## Cursor values as offsets past the stream's word -/

/-- A monomial's bases split by the cursor values `al`: the exponent of the stream's word, the
offset, and the other bases in order. -/
def splitA (al : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ × ℕ × List (ℕ × ℕ)
  | [] => (0, 0, [])
  | b :: l => match envGet al b.1 with
    | some x =>
        (Nat.add b.2 (splitA al l).1, Nat.add (Nat.mul x b.2) (splitA al l).2.1, (splitA al l).2.2)
    | none => ((splitA al l).1, (splitA al l).2.1, b :: (splitA al l).2.2)

/-- A cell with each cursor value of `al` replaced: the other bases, then the slot `u` to the cursor
values' exponents, the offsets added. -/
def substC (u : ℕ) (al : List (ℕ × ℕ)) (c : CCell) : CCell :=
  ⟨bif Nat.beq (splitA al c.bases).1 0 then (splitA al c.bases).2.2
    else (splitA al c.bases).2.2 ++ [(u, (splitA al c.bases).1)],
    Nat.add (splitA al c.bases).2.1 c.off⟩

/-- An index with each cursor value of `al` replaced. -/
def substI (u : ℕ) (al : List (ℕ × ℕ)) : CIdx → CIdx
  | .num n => .num n
  | .val v => match envGet al v with
    | some x => .mono ⟨[(u, 1)], x⟩
    | none => .val v
  | .mono c => .mono (substC u al c)

/-- A run with each cursor value of `al` replaced. -/
def substR (u : ℕ) (al : List (ℕ × ℕ)) (r : CRun) : CRun :=
  ⟨substC u al r.base, r.stride, substI u al r.lo, substI u al r.hi⟩

/-- **A residual with each cursor value of `al` replaced** by the slot `u`'s word times `g` to its
offset. The branch conditions are kept: they name selectors. -/
def substRes (u : ℕ) (al : List (ℕ × ℕ)) : CRes → CRes
  | .lt a b => .lt (substI u al a) (substI u al b)
  | .nz v => .nz v
  | .sub c r => .sub (substC u al c) (substR u al r)
  | .subR q r => .subR (substR u al q) (substR u al r)
  | .under g r => .under g (substRes u al r)
  | .subP c cs => .subP (substC u al c) (cs.map (substC u al))

/-! ## The family -/

/-- The offsets of the cursor values `curs` (value number, code) at the row `p`. -/
noncomputable def curAt (curs : List (ℕ × ℕ)) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  curs.map fun vc ↦ (vc.1, curField p.1 p.2 vc.2)

/-- **A residual on cursor values that holds at every row of `kind`**: the listed counts `vals` at
the row's fields, the cursor values `curs` at the row's offsets past the word of the slot `u`. -/
noncomputable def curFam (u kind : ℕ) (vals curs : List (ℕ × ℕ)) (_ : Fn) (r : CRes) : Bool :=
  (rowsOf kind).all fun p ↦ evalRes (envAt vals p) (substRes u (curAt curs p) r)

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
