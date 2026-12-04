/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.MCC

  **CC of `build_layout`** (`GCC`, labels 606 to 718, 583 to 605, 230 to 234): count column `c`'s block, `col`
  inlined, the block built and cloned, the original freed; `MCC0`'s segments composed, each allocation's stop
  branch charged from `Stops V (D + cCC)`.

  ## Main results

  * `gCC`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.MCC0

namespace Rv64mc.ProofF.Layout.BuildLayout

open Rv64mc.Heap.Llff

/-- **CC** (labels 606 to 718, 583 to 605, 230 to 234). -/
theorem gCC : GCC := fun _ _ _ hO D _ _ hS kC kO kX => by
  have e : D + alignSize 8 + alignSize 40 + alignSize 24 + alignSize 40 + alignSize 8 = D + cCC := by
    unfold cCC; omega
  rw [← e] at hS kC kO kX
  exact MCC.segA1 hO (Frame.stops_mono hS (by omega)) (MCC.segA2 hO (Frame.stops_mono hS (by omega))
    (MCC.segA3 hO (Frame.stops_mono hS (by omega)) (MCC.segA4 hO (Frame.stops_mono hS (by omega))
      (MCC.segA5 hO hS (MCC.segF1 hO (MCC.segF2 hO kC kO kX))))))

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gCC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gCC
