/-
  Rv64mc.Proof.Multilinear.EqAboveSafeT

  `Placement::eq_above`'s safety (`eqAboveSafe`): `EqAboveT.specT` at the point its slice's bytes hold, so a caller
  that only needs `eq_above` to return, not its value, states no elements (as `DotSafeT.dotSafe` does for `dot`).
  `StackWeight::evaluate` (99) uses it.

  ## Main results

  * `eqAboveSafe`
-/

import Rv64mc.Proof.Multilinear.EqAboveT
import Rv64mc.Proof.Multilinear.EqEvalSafeT

namespace Rv64mc.Proof.Multilinear.EqAboveSafeT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt elemsAt_length sliceArgs_elemsAt)

/-- **`eq_above`'s safety**: from the point `OwnSlice` it returns, writing nothing outside its stack, or ends the run
    with `a0 = 2`. -/
theorem eqAboveSafe {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : EqAboveT.specT env p i need) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat)
      (fun _ _ _ _ => True) (Stop := AbortStop) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h (elemsAt m (regs .x12) (regs .x13).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨sliceArgs_elemsAt (EqEvalSafeT.lt_of_ownSlice hP), by rw [elemsAt_length]; exact hP⟩,
        hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

end Rv64mc.Proof.Multilinear.EqAboveSafeT

/-- info: 'Rv64mc.Proof.Multilinear.EqAboveSafeT.eqAboveSafe' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqAboveSafeT.eqAboveSafe
