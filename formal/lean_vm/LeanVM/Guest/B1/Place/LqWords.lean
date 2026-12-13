/-
  LeanVM.Guest.B1.Place.LqWords

  `level_queries`' tree's words, and its placed statement by exactly those.
-/

module

public import LeanVM.Guest.B1.Place.Lq
public import LeanVM.Guest.B1.Place.FfAt
public import LeanVM.Guest.B1.Whir.TableKeys

/-!
# `level_queries`' words

`lqN`: `level_queries`' words at `q` queries: its frame, its cap and flags, `verify_merkle_cap`'s
frame, `opening_queries`' words (`oqBound`, `oqRowsB`) and, at the final level, `final_folds`'
(`lqFfN`). `lqNB`, `lqN_le`: a bound of `lqN` at every count of zero lanes. `OsLqBounds`: every
entry's within a bound of its name.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- The final level's `final_folds`' words over `q` queries: its frame, its loop's frames and the
tail of its last call. -/
def lqFfN (fs : FnId → ℕ) (q mu nhs hbits fin : ℕ) : ℕ :=
  if fin = 1 then ffN fs (finalFoldsName mu nhs hbits) (ffLoopK mu nhs hbits) q else 0

/-- `level_queries`' words: its frame, its cap and flags, `verify_merkle_cap`'s frame,
`opening_queries`' words on its `q` queries (at level 0 with its rows' frames at `z` zero lanes)
and the final level's `final_folds`'. -/
def lqN (fs : FnId → ℕ) (name : FnId) (q base folds leaf d cd mu nhs hbits fin z : ℕ) : ℕ :=
  fs name + 6 * 2 ^ cd + (fs (merkleCapName cd) +
    ((oqBound fs (lqOqN base folds leaf d cd) (oqLoopOf (lqOqN base folds leaf d cd)) base
        (lqIters q base) +
      oqRowsB fs (oqFirstOf (lqOqN base folds leaf d cd)) base z (lqOdd q base) (lqIters q base)) +
    lqFfN fs q mu nhs hbits fin))

/-! ## A closed bound -/

/-- The largest frame of level 0's row functions `fns`, over the zero lanes a row leads with. -/
def l0RowMax (fs : FnId → ℕ) (fns : List FnId) : ℕ :=
  ((List.range l0Zeros).map fun z ↦ fs (fns.getD z 1)).foldr max 0

theorem le_foldr_max : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max h) (le_max_right _ _)

theorem le_l0RowMax (fs : FnId → ℕ) (fns : List FnId) {z : ℕ} (hz : z < l0Zeros) :
    fs (fns.getD z 1) ≤ l0RowMax fs fns :=
  le_foldr_max (List.mem_map.mpr ⟨z, List.mem_range.mpr hz, rfl⟩)

/-- **A bound of `level_queries`' words** at every count `z` of zero lanes: level 0's rows' frames
the largest. -/
def lqNB (fs : FnId → ℕ) (name : FnId) (q base folds leaf d cd mu nhs hbits fin : ℕ) : ℕ :=
  fs name + 6 * 2 ^ cd + (fs (merkleCapName cd) +
    ((oqBound fs (lqOqN base folds leaf d cd) (oqLoopOf (lqOqN base folds leaf d cd)) base
        (lqIters q base) +
      (if base = 1 then
        lqOdd q base * (fs (oqFirstOf (lqOqN base folds leaf d cd)) + l0RowMax fs level0RowFns) +
          lqIters q base * l0RowMax fs level0RowsFns
      else 0)) +
    lqFfN fs q mu nhs hbits fin))

theorem lqN_le {fs : FnId → ℕ} {name : FnId} {q base folds leaf d cd mu nhs hbits fin z : ℕ}
    (hz : base = 1 → z < l0Zeros) :
    lqN fs name q base folds leaf d cd mu nhs hbits fin z ≤
      lqNB fs name q base folds leaf d cd mu nhs hbits fin := by
  unfold lqN lqNB oqRowsB
  split
  · next hb =>
    have a1 := Nat.mul_le_mul_left (lqOdd q base)
      (Nat.add_le_add_left (le_l0RowMax fs level0RowFns (hz hb))
        (fs (oqFirstOf (lqOqN base folds leaf d cd))))
    have a2 := Nat.mul_le_mul_left (lqIters q base) (le_l0RowMax fs level0RowsFns (hz hb))
    omega
  · exact le_rfl

/-- **`level_queries`' words bounds**: every specialization's words, at any count of zero lanes,
within `Bnd` of its name. -/
def OsLqBounds (fs : FnId → ℕ) (Bnd : FnId → ℕ) : Prop :=
  ∀ e ∈ lqTable, lqNB fs e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
    e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 ≤ Bnd e.1

end
end LeanVM.Guest.B1
