/-
  Rv64mcFaithful.ProofF.Walk.P7Six

  **P7, the tables' head** (labels 639 to 660, 700 to 708): from `C6` at table `t`, its row read (`seg639`); the
  reserve (`seg700`) where its values do not fit, then value `0`'s clone (`seg674`) to `C7` at value `0`; the next
  table (`seg632`) where it has none.

  ## Main results

  * `gC6`
-/

import Rv64mcFaithful.ProofF.Walk.P7Rsv

namespace Rv64mc.ProofF.Walk

/-- **P7, the tables' head.** -/
theorem gC6 : GC6 := by
  intro V L need hO v t h7 h6 hT k lv r M hC
  exact seg639 hO hC (fun _ _ hS => seg674 hO hS fun bN lv' r' M' hC' => h7 hS.idx.2.2.2 k bN lv' r' M' hC')
    (fun _ _ hS hn0 => seg632 hO hS (h6 hn0) (hT hn0))
    (fun _ _ hR => seg700 hO hR fun k' _ _ _ hS =>
      seg674 hO hS fun bN lv' r' M' hC' => h7 hS.idx.2.2.2 k' bN lv' r' M' hC')

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gC6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gC6

end Rv64mc.ProofF.Walk
