/-
  Rv64mcFaithful.ProofF.Walk.P10

  **Part P10** (labels 908 to 997, 1033 to 1052): from `C9`, by cases on `ring_switch`'s Model, its `none` to
  `E1053` (`seg10E`); its `some` through `committed(QKECCAK)` (`seg10A`), the box (`seg10B`), the claims on the stack
  (`seg10C`), the OOD claim's push (`seg10P`) and `verify_stacked_opening` (`seg10V`) to `C10`.

  ## Main results

  * `g10`
-/

import Rv64mcFaithful.ProofF.Walk.P10V

namespace Rv64mc.ProofF.Walk

/-- **`G10`**: every state at `C9` is total from label 908. -/
theorem g10 : G10 := fun _ _ _ hO hK hE v k _ _ _ hC => by
  rcases hs : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 with _ | ⟨⟨rt, w⟩, t8⟩
  · exact seg10E hO hE hC hs
  · exact seg10A hO hE (fun _ _ _ _ _ _ _ hS => seg10B hO hS fun _ _ _ h => seg10C hO h fun _ _ _ h' =>
      seg10P hO h' fun _ _ h'' => seg10V hO hK h'') hC hs

/-- info: 'Rv64mc.ProofF.Walk.g10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms g10

end Rv64mc.ProofF.Walk
