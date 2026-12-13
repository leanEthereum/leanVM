/-
  LeanVM.Guest.CoreMode.Fam.FoldDefs

  The fold cells of a WHIR level's query records, as the semantic contracts name them (`CoreMode.SemC`).
-/

module

public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits

/-!
# The folds of a level's queries

A level of `n` queries keeps query `j`'s mark at `Q·g^(qMark + j)` and its row's fold at `Q·g^(qFold + j)`
(`Guest/QueryRecord.lean`). No static signature says that `opening_queries` writes every query's fold: each of its
paths writes its own query's, the one it marks with its own cell of the links (`B1/Opening/Marks.lean`). These sets are
what the semantic contracts of `opening_queries` and its loop state (`formal/notes/core-mode.md`, "Semantic
contracts").

* `Folds Q n`: the fold cells of the level's `n` queries;
* `FoldsAt`: the same at a frame's slot words, the level's size read off its last query's word `g^(n-1)`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.B1 (qMark qFold)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The address of query `j`'s fold cell, in the records at `Q`. -/
def foldAddr (Q : E) (j : ℕ) : K := Q.limb 0 * addressOfIndex (qFold + j)

/-- A cell through a record's pointer `Q·g^j`. -/
theorem limb_mul_gen_pow (Q : E) (j k : ℕ) :
    (Q * gen ^ j).limb 0 * addressOfIndex k = Q.limb 0 * addressOfIndex (j + k) := by
  rw [Value.gen_pow_eq_ofK, B1.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]

/-- Distinct exponents below `2^32` give distinct powers of `g`. -/
theorem exp_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : gen ^ a = gen ^ b) : a = b :=
  Value.gen_pow_inj (by omega) (by omega) h

/-- **The fold cells** of a level of `n` queries at `Q`. -/
def Folds (Q : E) (n : ℕ) (y : K) : Prop := ∃ j < n, y = foldAddr Q j

/-- `Folds` at a frame's words `ws`: the records at slot `q`, the last query's word `g^(n-1)` at slot `l`. -/
def FoldsAt (q l : ℕ) (_ : Reader) (ws : List E) (y : K) : Prop :=
  ∃ m < 2 ^ 32, ws.getD l 0 = gen ^ m ∧ Folds (ws.getD q 0) (m + 1) y

end

end LeanVM.Guest.CoreMode
