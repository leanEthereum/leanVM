/-
  Rv64mcFaithful.ProofF.Walk.P11

  **P11** (labels 998 to 1002, 1059 to 1067, 1138 to 1196, 1271 to 1291): from `C10`, by cases on the opening's
  Model run: `none` stores its `Err` (`p998N`) to the error tail (`p1274`, `p1282`); `some` runs `finish`'s tests
  (`p998S`), a failure to the same tail, its passing writes the `Summary` (`p1146`) and continues through `p1168`,
  `p1179`, `p1191` and `p1194` to `COk`.

  ## Main results

  * `g11`
-/

import Rv64mcFaithful.ProofF.Walk.P11A
import Rv64mcFaithful.ProofF.Walk.P11B
import Rv64mcFaithful.ProofF.Walk.P11C
import Rv64mcFaithful.ProofF.Walk.P11E

namespace Rv64mc.ProofF.Walk

open Rv64mc.ProofF.Whir.StackedOpening (vsoRun)

/-- **`G11`**: on the opening's `none`, `p998N` into `p1274` and `p1282`; on its `some`, `p998S` into the same tail
and into `p1146`, `p1168`, `p1179`, `p1191` and `p1194`. -/
theorem g11 : G11 := fun _ _ _ hO hK hE v _ _ _ _ hC => by
  have hT := p1274 hO (p1282 hO hE)
  rcases hs : vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) with _ | ⟨⟨⟩, t9⟩
  · exact p998N hO hT hC hs
  · exact p998S hO hT (p1146 hO (p1168 hO (p1179 hO (p1191 hO (p1194 hO hK))))) hC hs

/-- info: 'Rv64mc.ProofF.Walk.g11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g11

end Rv64mc.ProofF.Walk
