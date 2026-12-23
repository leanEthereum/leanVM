module

public import ProverAsm.Commit.X64.Complete.Inv
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave
public import ProverAsm.Heavy

/-!
# A round of `complete`, against the model's steps

Between two of `complete`'s `lock xadd`s a claim takes two of the model's steps (`absorbStep`): the climb of
its group (`.node`) and the arrival at the unit above (`.arrive`). `round_absorbStep`: from a builder of four
lanes and a group short of its level's width, the two steps leave the builder the arrival leaves on the
machine (`Complete.arriveSt`, of the climb `climbHeight 4 n` levels and the unit `(F >> h) / unit`), and the
place `complete`'s next round starts from: the unit's group on its last arrival, else done.
-/

namespace ProverAsm.Commit.X64.Keep

open ProverAsm.Runtime ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder
open ProverAsm.Commit.X64.Complete
open LeanVM.Semantics

@[expose] public section

/-- **A round of `complete` is the model's climb then arrival**: from `st` of four lanes, the group of `n`
nodes of `L` from `F`, short of the level's width, climbs `h = climbHeight 4 n` levels and arrives at unit
`(F >> h) / unit` of `L + h`, `unit = min UNIT (width (L + h))`: the builder `arriveSt`, then the unit's group
when the count fills the unit, else done. -/
theorem round_absorbStep {st : Builder} (hl : st.lanes = 4) {fuel L F n : Nat} (hw : n ≠ st.width L) :
    let h := climbHeight 4 n
    let unit := min unitNodes (st.width (L + h))
    let u := (F >>> h) / unit
    absorbStep keccakF1600 (absorbStep keccakF1600 (.node (fuel + 1) L F n) st).2
        (absorbStep keccakF1600 (.node (fuel + 1) L F n) st).1 =
      (Call.arriveSt st L F n h (L + h) u (n >>> h),
        if (st.climb keccakF1600 L F n h).units (L + h) u + (n >>> h) = unit then
          .node fuel (L + h) ((F >>> h) - (F >>> h) % unit) unit
        else .done) := by
  have hc := climb_with (π := keccakF1600) st L F n (climbHeight 4 n)
  have hwid : ∀ j, (st.climb keccakF1600 L F n (climbHeight 4 n)).width j = st.width j := fun j => by
    rw [hc]; rfl
  simp only [absorbStep, ite_eq_right hw, hl]
  show absorbStep keccakF1600 (.arrive fuel (L + climbHeight 4 n) (F >>> climbHeight 4 n) (n >>> climbHeight 4 n))
      (st.climb keccakF1600 L F n (climbHeight 4 n)) = _
  simp only [absorbStep, hwid]
  rfl

end

#guard_axioms round_absorbStep

end ProverAsm.Commit.X64.Keep
