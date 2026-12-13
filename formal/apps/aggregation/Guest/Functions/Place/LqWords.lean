/-
  Guest.Functions.Place.LqWords

  `level_queries`' tree's words, and its placed statement by exactly those.
-/

module

public import Guest.Functions.Place.Lq
public import Guest.Functions.Place.LrpAt
public import Guest.Functions.Place.FfAt
public import Guest.Functions.Whir.TableKeys

/-!
# `level_queries`' words

`lqN`: `level_queries`' words at `D` distinct positions among `q` queries: its frame, its cap and
flags, `verify_merkle_cap`'s frame, `opening_queries`' words (`oqBound`, `oqRowsB`),
`level_repeats`' (`lrpN`) and, at the final level, `final_folds`' (`lqFfN`). `lqNB`, `lqN_le`: a
bound of `lqN` at every count of distinct positions and zero lanes. `OsLqBounds`: every entry's within a bound of
its name.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- The final level's `final_folds`' words over `q` queries: its frame, its loop's frames and the
tail of its last call. -/
def lqFfN (fs : FnId → ℕ) (q mu nhs hbits fin : ℕ) : ℕ :=
  if fin = 1 then ffN fs (finalFoldsName mu nhs hbits) (ffLoopK mu nhs hbits) q else 0

/-- `level_queries`' words: its frame, its cap and flags, `verify_merkle_cap`'s frame,
`opening_queries`' words on `D` distinct positions (at level 0 with its rows' frames at `z` zero
lanes), `level_repeats`' on the `q - D` others and the final level's `final_folds`'. -/
def lqN (fs : FnId → ℕ) (name : FnId) (q base folds leaf d cd mu nhs hbits fin z D : ℕ) : ℕ :=
  fs name + 6 * 2 ^ cd + (fs (merkleCapName cd) +
    ((oqBound fs (lqOqN base folds leaf d cd) (oqLoopOf (lqOqN base folds leaf d cd)) base
        (lqIters base D) +
      oqRowsB fs (oqFirstOf (lqOqN base folds leaf d cd)) base z (lqOdd base D) (lqIters base D)) +
    (lrpN fs (q - D) + lqFfN fs q mu nhs hbits fin)))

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

/-- **A bound of `level_queries`' words** at every count `1 ≤ D ≤ q` of distinct positions and
every `z` zero lanes: `opening_queries` on `q / (1 + base)` iterations, `level_repeats` on `q - 1`
repeats, a loop's last call counted as a frame of its own. -/
def lqNB (fs : FnId → ℕ) (name : FnId) (q base folds leaf d cd mu nhs hbits fin : ℕ) : ℕ :=
  fs name + 6 * 2 ^ cd + (fs (merkleCapName cd) +
    ((fs (lqOqN base folds leaf d cd) + (if base = 1 then 2 * (q / (1 + base)) + 2 else q / (1 + base) + 2) +
        (q / (1 + base) * fs (oqLoopOf (lqOqN base folds leaf d cd)) +
          fs (oqLoopOf (lqOqN base folds leaf d cd))) +
      (if base = 1 then
        fs (oqFirstOf (lqOqN base folds leaf d cd)) + l0RowMax fs level0RowFns +
          q / (1 + base) * l0RowMax fs level0RowsFns
      else 0)) +
    (fs levelRepeatsName + ((q - 1) * fs lrpLoop + fs lrpLoop) +
      (if fin = 1 then
        fs (finalFoldsName mu nhs hbits) + (q * fs (ffLoopK mu nhs hbits) + fs (ffLoopK mu nhs hbits))
      else 0))))

theorem lqN_le {fs : FnId → ℕ} {name : FnId} {q base folds leaf d cd mu nhs hbits fin z D : ℕ}
    (htl : ∀ f, fs (tailKey f) ≤ fs f) (hD1 : 1 ≤ D) (hDq : D ≤ q) (hz : base = 1 → z < l0Zeros) :
    lqN fs name q base folds leaf d cd mu nhs hbits fin z D ≤
      lqNB fs name q base folds leaf d cd mu nhs hbits fin := by
  have hN : lqIters base D ≤ q / (1 + base) := Nat.div_le_div_right hDq
  have e1 : oqBound fs (lqOqN base folds leaf d cd) (oqLoopOf (lqOqN base folds leaf d cd)) base
      (lqIters base D) ≤ fs (lqOqN base folds leaf d cd) +
        (if base = 1 then 2 * (q / (1 + base)) + 2 else q / (1 + base) + 2) +
        (q / (1 + base) * fs (oqLoopOf (lqOqN base folds leaf d cd)) +
          fs (oqLoopOf (lqOqN base folds leaf d cd))) := by
    unfold oqBound
    have := Nat.mul_le_mul_right (fs (oqLoopOf (lqOqN base folds leaf d cd))) hN
    have := htl (oqLoopOf (lqOqN base folds leaf d cd))
    split <;> omega
  have e2 : oqRowsB fs (oqFirstOf (lqOqN base folds leaf d cd)) base z (lqOdd base D)
      (lqIters base D) ≤ (if base = 1 then
        fs (oqFirstOf (lqOqN base folds leaf d cd)) + l0RowMax fs level0RowFns +
          q / (1 + base) * l0RowMax fs level0RowsFns else 0) := by
    unfold oqRowsB
    split
    · next hb =>
      have hodd : lqOdd base D ≤ 1 := by
        rw [lqOdd, hb]; exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
      have a1 : lqOdd base D * (fs (oqFirstOf (lqOqN base folds leaf d cd)) + fs (level0RowFns.getD z 1)) ≤
          1 * (fs (oqFirstOf (lqOqN base folds leaf d cd)) + l0RowMax fs level0RowFns) :=
        Nat.mul_le_mul hodd (Nat.add_le_add_left (le_l0RowMax fs _ (hz hb)) _)
      have a2 := Nat.mul_le_mul hN (le_l0RowMax fs level0RowsFns (hz hb))
      omega
    · exact le_rfl
  have e3 : lrpN fs (q - D) ≤ fs levelRepeatsName + ((q - 1) * fs lrpLoop + fs lrpLoop) := by
    unfold lrpN
    have := Nat.mul_le_mul_right (fs lrpLoop) (show q - D ≤ q - 1 by omega)
    have := htl lrpLoop
    omega
  have e4 : lqFfN fs q mu nhs hbits fin ≤ (if fin = 1 then
      fs (finalFoldsName mu nhs hbits) + (q * fs (ffLoopK mu nhs hbits) + fs (ffLoopK mu nhs hbits))
      else 0) := by
    unfold lqFfN ffN
    have := htl (ffLoopK mu nhs hbits)
    split <;> omega
  unfold lqN lqNB
  omega

/-- **`level_queries`' words bounds**: every specialization's words, at any count of distinct positions, within
`Bnd` of its name. -/
def OsLqBounds (fs : FnId → ℕ) (Bnd : FnId → ℕ) : Prop :=
  ∀ e ∈ lqTable, lqNB fs e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
    e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 ≤ Bnd e.1

end
end LeanVM.Guest.Functions
