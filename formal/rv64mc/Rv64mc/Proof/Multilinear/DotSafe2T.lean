/-
  Rv64mc.Proof.Multilinear.DotSafe2T

  `dot`'s safety for slices whose lengths may differ (`dot` then aborts), beside `DotSafeT.dotSafe` (one length):
  `DotOwnT.specT` at the elements each slice holds (`DotSafeT.elemsAt`). `table_sumcheck` passes the constraint
  powers' window and the constraints' values, and the form powers and the forms' values, unchecked for equal length.

  ## Main definitions

  * `PreS2`

  ## Main results

  * `preT_of_preS2`, `dotSafe2`
-/

import Rv64mc.Proof.Multilinear.DotSafeT

namespace Rv64mc.Proof.Multilinear.DotSafe2T

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.Dot Rv64mc.Proof.Multilinear.DotSafeT
open Rv64mc.Proof.Runtime.MemsetT (InWin)

/-- `DotOwnT.PreT` without the elements: slices `(a0, a1)` and `(a2, a3)` each owned by the caller, and each none
    or in a window and aligned. -/
def PreS2 (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) (16 * (regs .x11).toNat) ∧
    env.Owned m (regs .x2) (regs .x12) (16 * (regs .x13).toNat) ∧
    ((regs .x11).toNat = 0 ∨ InWin env (regs .x10) (16 * (regs .x11).toNat) ∧ (regs .x10).toNat % 8 = 0) ∧
    ((regs .x13).toNat = 0 ∨ InWin env (regs .x12) (16 * (regs .x13).toNat) ∧ (regs .x12).toNat % 8 = 0)

theorem preT_of_preS2 {env : Env} {regs : Reg → Word} {m : MachineState} (h : PreS2 env regs m) :
    DotOwnT.PreT env (elemsAt m (regs .x10) (regs .x11).toNat) (elemsAt m (regs .x12) (regs .x13).toNat) regs m := by
  obtain ⟨hox, hoy, hwx, hwy⟩ := h
  refine ⟨sliceArgs_elemsAt hox.2, sliceArgs_elemsAt hoy.2, ?_, ?_, ?_, ?_⟩
  · simpa [elemsAt_length, Layouts.E.byteSize] using hox
  · simpa [elemsAt_length, Layouts.E.byteSize] using hoy
  · rw [elemsAt_length]; exact hwx
  · rw [elemsAt_length]; exact hwy

/-- **`dot`'s safety on two lengths**: from `PreS2` it returns, writing nothing outside its stack, or ends the run
    with `a0 = 2`. -/
theorem dotSafe2 {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : DotOwnT.specT env p i need) :
    HoldsT env p i need (PreS2 env) (fun _ _ _ _ => True) (Stop := AbortStop) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, preT_of_preS2 hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

end Rv64mc.Proof.Multilinear.DotSafe2T

/-- info: 'Rv64mc.Proof.Multilinear.DotSafe2T.dotSafe2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.DotSafe2T.dotSafe2
