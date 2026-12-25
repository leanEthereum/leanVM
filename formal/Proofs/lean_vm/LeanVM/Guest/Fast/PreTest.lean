module

import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Guest.Fast.LogG
public import LeanVM.Protocol.Extraction.Fast.DiscreteLog
public import LeanVM.Guest.Fast.GLanes
public import LeanVM.Guest.Located.ReplayFast
import LeanVM.Guest.Fast.GLanesCheck

/-!
# The decoder's powers and bounds, from tables built once

The checks the decoder's readers and its replay make: `g^e`, `e < n`, by the logarithm's baby-step
tables `D` (`discreteLogWith D`, passed as a value, so that it compiles to the cost
machine; `discreteLog x` builds its tables at every call), and the powers `g^o`, `o < 128`, and
`gen^(2^j)`, `j < 34`, of the exponent tables (`Pw`: `genPows`, `34` squarings), read off a table
built once by the caller (`gpowAt`, `wordAt`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Core
open LeanVM.Guest.Located LeanVM.Extraction.Fast

@[expose] public section

/-! ## The powers `g^o`, `o < 128`, read off the powers table

The powers table `Pw` (`genPows`, built once by the caller) holds the powers `gen^(2^j)`,
`j < 34`, then the powers `g^o`, `o < 128` (as words, at `34 + o`): a check reads `g^o` off it
(`gpowAt`), not by squaring; above `128` (no entry of the deployed table) by squaring. -/

/-- The powers `g^o` the table holds: `o < 128`. -/
def smallPowBound : ℕ := 128

/-- **`g^o`, read off the powers table `Pw`** at `34 + o` for `o < 128`, else by squaring
(`gpowAt_genPows`: at `Pw = genPows` it is `gpow o`, on every input). -/
def gpowAt (Pw : Array E) (o : ℕ) : K :=
  if o < smallPowBound then (Pw.getD (B1.sizeBits + o) 0).limb 0 else addressOfIndex o

/-! ## The powers table, built once -/

/-- `x, x^2, x^4, …`: `n` squarings. -/
def squaresFrom (x : E) : ℕ → List E
  | 0 => []
  | n + 1 => x :: squaresFrom (x * x) n

/-- `ofK y, ofK (y·g), …`: `n` products by `g`. -/
def powsFrom (y : K) : ℕ → List E
  | 0 => []
  | n + 1 => ofK y :: powsFrom (y * Parameters.g) n

/-- **The powers table**, built once by the caller and passed down (`Pw`): the powers
`gen^(2^j)`, `j < 34`, by `34` squarings (the exponent tables' right column), then the powers
`g^o`, `o < 128`, by `128` products (`gpowAt`). -/
def genPows : Array E :=
  (squaresFrom Protocol.Verifier.gen B1.sizeBits ++ powsFrom 1 smallPowBound).toArray

/-! ## They are the definitions they replace -/

theorem length_squaresFrom : ∀ (n : ℕ) (x : E), (squaresFrom x n).length = n
  | 0, _ => rfl
  | n + 1, x => by rw [squaresFrom, List.length_cons, length_squaresFrom n]

/-- The products are the powers `y·g^o`. -/
theorem powsFrom_getD : ∀ (n : ℕ) (y : K) (o : ℕ), o < n →
    (powsFrom y n).getD o 0 = ofK (y * Parameters.g ^ o)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, y, 0, _ => by simp [powsFrom]
  | n + 1, y, o + 1, h => by
    rw [powsFrom, List.getD_cons_succ, powsFrom_getD n (y * Parameters.g) o (by omega), mul_assoc,
      ← pow_succ']

/-- **Entry `34 + o`, `o < 128`, of the powers table is `g^o`.** -/
theorem genPows_getD_small {o : ℕ} (ho : o < smallPowBound) :
    genPows.getD (B1.sizeBits + o) 0 = ofK (addressOfIndex o) := by
  rw [genPows, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    List.getD_append_right _ _ _ _ (by rw [length_squaresFrom]; omega), length_squaresFrom,
    Nat.add_sub_cancel_left, powsFrom_getD _ _ _ ho, one_mul]

/-- **The power read off the powers table is `g^o`**, on every input. -/
theorem gpowAt_genPows (o : ℕ) : gpowAt genPows o = addressOfIndex o := by
  unfold gpowAt
  split_ifs with ho
  · rw [genPows_getD_small ho]; simp [limb_ofK]
  · rfl

end

end LeanVM.Guest.Fast
