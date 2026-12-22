/-
  LeanVM.Guest.B1.KeccakGkr.LayerHolds

  `keccak_layer`'s two specializations meet `MeaningKeccakLayer`.
-/

module

import LeanVM.Guest.B1.KeccakGkr.LayerProof
import LeanVM.Guest.B1.KeccakGkr.LayerWeight0
import LeanVM.Guest.B1.KeccakGkr.LayerBody264
import LeanVM.Guest.B1.KeccakGkr.LayerBody265
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

theorem find_layer264 : coreProgram.find? fn_idx% «keccak_layer__L1» = some fn% «keccak_layer__L1» :=
  coreProgram_find?_at (j := idx% «keccak_layer__L1») rfl
theorem find_layer265 : coreProgram.find? fn_idx% «keccak_layer__L0» = some fn% «keccak_layer__L0» :=
  coreProgram_find?_at (j := idx% «keccak_layer__L0») rfl

/-- **`keccak_layer`**: its two specializations are sound on every reader. -/
theorem keccak_layer_holds (rd : Reader) : keccak_layer_Spec rd := by
  intro first hf args rets h
  interval_cases first
  · exact layer_sound (first := 0) (by native_decide) (weightOk_zero _) find_layer265 layer_body265 rfl
      rd args rets h
  · exact layer_sound (first := 1) (by native_decide) (weightOk_one _) find_layer264 layer_body264 rfl
      rd args rets h

end
end LeanVM.Guest.B1.VerifySub
