/-
  Rv64mc.Proof.Multilinear.PolyEvalSafeT

  `poly_eval`'s safety (`polySafe`): `PolyEvalOwnT.specT` at the coefficients its slice's bytes hold and the point its
  registers hold, so a caller that only needs `poly_eval` to return, not its value, states no elements (as
  `DotSafeT.dotSafe` does for `dot`). `sumcheck` (85) uses it.

  ## Main results

  * `preT_of_ownSlice`, `polySafe`
-/

import Rv64mc.Proof.Multilinear.PolyEvalOwnT
import Rv64mc.Proof.Multilinear.DotSafeT

namespace Rv64mc.Proof.Multilinear.PolyEvalSafeT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt elemsAt_length sliceArgs_elemsAt)

/-- `OwnSlice` of the coefficients gives `PolyEvalOwnT.PreT` at the elements the bytes hold. -/
theorem preT_of_ownSlice {env : Env} {regs : Reg → Word} {m : MachineState}
    (h : OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat) :
    PolyEvalOwnT.PreT env (elemsAt m (regs .x10) (regs .x11).toNat) (Model.ofLimbsW (regs .x12, regs .x13))
      regs m := by
  have hb : (regs .x10).toNat + 16 * (regs .x11).toNat < 2 ^ 64 := by
    rcases h with h0 | ⟨ho, -, -⟩
    · rw [h0]; exact (regs .x10).isLt
    · exact ho.2
  refine ⟨sliceArgs_elemsAt hb, ?_, ?_, ?_⟩
  · rw [elemsAt_length]; exact h
  · rw [Model.limbs_ofLimbsW]
  · rw [Model.limbs_ofLimbsW]

/-- **`poly_eval`'s safety**: from the coefficients `OwnSlice` it returns, writing nothing outside its stack. -/
theorem polySafe {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : PolyEvalOwnT.specT env p i need) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat)
      (fun _ _ _ _ => True) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, preT_of_ownSlice hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

end Rv64mc.Proof.Multilinear.PolyEvalSafeT

/-- info: 'Rv64mc.Proof.Multilinear.PolyEvalSafeT.polySafe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.PolyEvalSafeT.polySafe
