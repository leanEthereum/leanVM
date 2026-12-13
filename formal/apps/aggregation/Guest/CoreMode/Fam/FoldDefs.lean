/-
  Guest.CoreMode.Fam.FoldDefs

  The fold cells of a WHIR level's query records, as the semantic contracts name them (`CoreMode.SemC`).
-/

module

public import Guest.QueryRecord
public import Guest.Functions.Common.Basic
import Guest.Value.Bits

/-!
# The folds of a level's queries

A level of `n` queries keeps query `j`'s mark at `Q·g^(qMark + j)` and its row's fold at `Q·g^(qFold + j)`
(`Guest/QueryRecord.lean`). No static signature says which fold cells are written between the opening of the level's
distinct positions and the end of its repeats: the opened queries are those marked `1`, repeat `d`'s is the one marked
`g^(d+1)` (`Functions/Opening/Marks.lean`). These sets are what the semantic contracts of `opening_queries`, `level_repeats`
and their loops state (`formal/notes/core-mode.md`, "Semantic contracts").

* `Opened rd Q n`: the fold cells of the queries marked `1`;
* `Repeated rd Q n d R`: the fold cells of the queries marked `g^(d'+1)`, `d ≤ d' < R`;
* `OpenedAt`, `RepeatedAt`: the same at a frame's slot words, the level's size read off its last query's word
  `g^(n-1)`, the repeats' range off the loop's counter `g^d` and bound `g^R`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Functions (qMark qFold)
open Common.Parameters (gen)

@[expose] public section

/-- The address of query `j`'s fold cell, in the records at `Q`. -/
def foldAddr (Q : E) (j : ℕ) : K := Q.limb 0 * addressOfIndex (qFold + j)

/-- A cell through a record's pointer `Q·g^j`. -/
theorem limb_mul_gen_pow (Q : E) (j k : ℕ) :
    (Q * gen ^ j).limb 0 * addressOfIndex k = Q.limb 0 * addressOfIndex (j + k) := by
  rw [Value.gen_pow_eq_ofK, Functions.limb0_mul_ofK, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]

/-- Distinct exponents below `2^32` give distinct powers of `g`. -/
theorem exp_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : gen ^ a = gen ^ b) : a = b :=
  Value.gen_pow_inj (by omega) (by omega) h

/-- **The opened queries' fold cells**, of a level of `n` queries at `Q`: those of the queries marked `1`. -/
def Opened (rd : Reader) (Q : E) (n : ℕ) (y : K) : Prop :=
  ∃ j < n, LoadHolds rd Q (qMark + j) 1 ∧ y = foldAddr Q j

/-- **The repeats' fold cells** from repeat `d` to below `R`: those of the queries marked `g^(d'+1)`,
`d ≤ d' < R`. -/
def Repeated (rd : Reader) (Q : E) (n d R : ℕ) (y : K) : Prop :=
  ∃ j < n, ∃ d', d ≤ d' ∧ d' < R ∧ LoadHolds rd Q (qMark + j) (gen ^ (d' + 1)) ∧ y = foldAddr Q j

/-- `Opened` at a frame's words `ws`: the records at slot `q`, the last query's word `g^(n-1)` at slot `l`. -/
def OpenedAt (q l : ℕ) (rd : Reader) (ws : List E) (y : K) : Prop :=
  ∃ m < 2 ^ 32, ws.getD l 0 = gen ^ m ∧ Opened rd (ws.getD q 0) (m + 1) y

/-- `Repeated` at a frame's words `ws`: the records at slot `q`, the last query's word at slot `l`, the repeats'
counter `g^d` at slot `x` and their bound `g^R` at slot `b`. -/
def RepeatedAt (q l x b : ℕ) (rd : Reader) (ws : List E) (y : K) : Prop :=
  ∃ m d R, m < 2 ^ 32 ∧ d < 2 ^ 32 ∧ R < 2 ^ 32 ∧ ws.getD l 0 = gen ^ m ∧ ws.getD x 0 = gen ^ d ∧
    ws.getD b 0 = gen ^ R ∧ Repeated rd (ws.getD q 0) (m + 1) d R y

end

end LeanVM.Guest.CoreMode
