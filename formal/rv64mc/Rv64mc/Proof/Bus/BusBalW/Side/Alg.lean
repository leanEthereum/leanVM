/-
  Rv64mc.Proof.Bus.BusBalW.Side.Alg

  The mirror at the side loop's tail: once side `k`'s selectors are known (`SideSel`), the rest of the run from side
  `k` is the rest from side `k + 1` over the blocks' forms and the totals with side `k`'s total pushed (`run_next`),
  or, after the last side, the result (`run_last`). The code's total (template labels 828 to 835: the xors of
  `known + acc`, the chain's sum, the tree value, and `1` into the low limb) is the mirror's (`total_limbs`).

  ## Main definitions

  * `sideTot`

  ## Main results

  * `drop_cons`, `run_next`, `run_last`, `sum_limbs`, `total_limbs`
-/

import Rv64mc.Proof.Bus.BusBalW.Run

namespace Rv64mc.Proof.Bus.BusBalW.Side

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **Side `k`'s total**, from its selectors, `known` and the blocks' sum `acc`. -/
def sideTot (treeValues : List E) (k : ℕ) (known : E) (fwSel tabSel : List E) (acc : E) : E :=
  treeValues.getD k 0 + known + ((fwSel ++ tabSel).foldl (· + ·) 0 + 1) + acc

theorem drop_cons (ps : List SideP) {k : ℕ} (hk : k < ps.length) :
    ps.drop k = ps.getD k default :: ps.drop (k + 1) := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.drop_eq_getElem_cons hk

/-- **The run after side `k`'s blocks**: the rest from side `k + 1`, its total pushed. -/
theorem run_next {l : LayoutRust} {v : V1} {bcp pushF pullF : List E} {forms : List (List Form)} {totals : List E}
    {tc : TState} {k : ℕ} {fwSel tabSel : List E} {known : E} {G : Option (BusResultRust × TState)}
    (hG : G = (sidesRun l.tables v.point v.treeValues ((sidePs l v.weights v.beta pushF pullF).drop k) k forms
      totals).map (fun r => (resultOf l v bcp r, tc))) (hk : k < 3)
    (hs : SideSel v.point ((sidePs l v.weights v.beta pushF pullF).getD k default) fwSel tabSel known) :
    G = (sidesRun l.tables v.point v.treeValues ((sidePs l v.weights v.beta pushF pullF).drop (k + 1)) (k + 1)
      ((tabSel.zip ((sidePs l v.weights v.beta pushF pullF).getD k default).blocks).foldl
        (sideStepRust l.tables v.point k ((sidePs l v.weights v.beta pushF pullF).getD k default).weights
          ((sidePs l v.weights v.beta pushF pullF).getD k default).beta) (forms, 0)).1
      (totals ++ [sideTot v.treeValues k known fwSel tabSel
        ((tabSel.zip ((sidePs l v.weights v.beta pushF pullF).getD k default).blocks).foldl
          (sideStepRust l.tables v.point k ((sidePs l v.weights v.beta pushF pullF).getD k default).weights
            ((sidePs l v.weights v.beta pushF pullF).getD k default).beta) (forms, 0)).2])).map
      (fun r => (resultOf l v bcp r, tc)) := by
  rw [hG, drop_cons _ (by rw [sidePs_length]; exact hk), sidesRun_cons, sideRust_sel hs]
  rfl

/-- **After the last side** the rest of the run is the result. -/
theorem run_last {l : LayoutRust} {v : V1} {bcp pushF pullF : List E} {forms : List (List Form)} {totals : List E}
    {tc : TState} {G : Option (BusResultRust × TState)}
    (hG : G = (sidesRun l.tables v.point v.treeValues ((sidePs l v.weights v.beta pushF pullF).drop 3) 3 forms
      totals).map (fun r => (resultOf l v bcp r, tc))) :
    G = some (resultOf l v bcp (forms, totals), tc) := by
  rw [hG]
  rfl

/-- **The chain's sum** is the selectors' sum. -/
theorem sum_limbs (fwSel tabSel : List E) :
    eSum (fwSel.map limbs ++ tabSel.map limbs) = limbs ((fwSel ++ tabSel).foldl (· + ·) 0) := by
  rw [← List.map_append, eSum_eq]
  rfl

/-- **The code's total is the mirror's**: the low limb `ka ^ s ^ t ^ 1`, the high one `ka ^ s ^ t`, where `ka` is
    `known + acc`, `s` the chain's sum and `t` the tree value. -/
theorem total_limbs (t known acc S : E) :
    (limbs (known + acc)).1 ^^^ (limbs S).1 ^^^ (limbs t).1 ^^^ 1#64 = (limbs (t + known + (S + 1) + acc)).1 ∧
      (limbs (known + acc)).2 ^^^ (limbs S).2 ^^^ (limbs t).2 = (limbs (t + known + (S + 1) + acc)).2 := by
  simp only [← eAdd_eq, limbs_one, eAdd, eOne, BitVec.xor_zero]
  constructor <;> ac_rfl

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.run_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.run_next

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.total_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.total_limbs
