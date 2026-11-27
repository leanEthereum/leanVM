/-
  Rv64mc.Proof.Multilinear.EqEvalSafeT

  `eq_eval`'s safety (`eqSafe`): `EqEvalOwnT.specT` at the elements its slices' bytes hold, so a caller that only needs
  `eq_eval` to return, not its value, states no elements (as `DotSafeT.dotSafe` does for `dot`). `GluedWeight::evaluate`
  (89) uses it.

  ## Main results

  * `preT_of_ownSlice`, `eqSafe`
-/

import Rv64mc.Proof.Multilinear.EqEvalOwnT
import Rv64mc.Proof.Multilinear.DotSafeT

namespace Rv64mc.Proof.Multilinear.EqEvalSafeT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt elemsAt_length sliceArgs_elemsAt)

/-- A slice `OwnSlice` does not wrap. -/
theorem lt_of_ownSlice {env : Env} {m : MachineState} {top a n : Word} (h : OwnSlice env m top a n.toNat) :
    a.toNat + 16 * n.toNat < 2 ^ 64 := by
  rcases h with h0 | ⟨ho, -, -⟩
  · rw [h0]; exact a.isLt
  · exact ho.2

/-- Both slices `OwnSlice` give `EqEvalOwnT.PreT` at the elements the bytes hold. -/
theorem preT_of_ownSlice {env : Env} {regs : Reg → Word} {m : MachineState}
    (hx : OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat)
    (hy : OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat) :
    EqEvalOwnT.PreT env (elemsAt m (regs .x10) (regs .x11).toNat) (elemsAt m (regs .x12) (regs .x13).toNat)
      regs m := by
  refine ⟨sliceArgs_elemsAt (lt_of_ownSlice hx), sliceArgs_elemsAt (lt_of_ownSlice hy), ?_, ?_⟩
  · rw [elemsAt_length]; exact hx
  · rw [elemsAt_length]; exact hy

/-- **`eq_eval`'s safety**: from both slices `OwnSlice` it returns, writing nothing outside its stack, or ends the
    run with `a0 = 2`. -/
theorem eqSafe {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : EqEvalOwnT.specT env p i need) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
      OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat) (fun _ _ _ _ => True) (Stop := AbortStop) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, preT_of_ownSlice hP.1 hP.2, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

end Rv64mc.Proof.Multilinear.EqEvalSafeT

/-- info: 'Rv64mc.Proof.Multilinear.EqEvalSafeT.eqSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.EqEvalSafeT.eqSafe
