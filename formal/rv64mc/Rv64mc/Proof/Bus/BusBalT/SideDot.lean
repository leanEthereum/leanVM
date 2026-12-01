/-
  Rv64mc.Proof.Bus.BusBalT.SideDot

  `dot`'s safety over two `OwnSlice` slices of any lengths (`dotAny`), for the side loop's `dot` (template label
  653): its first table (the framework's selectors) is empty for the third side, and an empty table's pointer is not
  tracked (`TabOk`), so `DotOwnT.specT`, which asks every slice `Owned`, does not apply there. Lengths equal,
  `DotSliceSafeT.safe` applies; different, `dot_ne` steps the template to its length assertion, which never returns.

  ## Main definitions

  * `DotAnyPre`

  ## Main results

  * `dot_ne`, `dotAny`
-/

import Rv64mc.Proof.Multilinear.DotSliceSafeT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

/-- Two slices, each `OwnSlice` (empty, or the caller's, in a window and 8-byte aligned), of any lengths. -/
def DotAnyPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧ OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat

set_option rv_sym.heap true in
/-- **Slices of different lengths**: `dot` ends the run in its assertion. -/
theorem dot_ne (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.Multilinear.Dot.Link)
    (hp : p[i]? = some (Gen.Verifier.Multilinear.Dot.tmpl L)) (hL : L.WF p) {need needF : Nat}
    (hnF : 64 + needF ≤ need) (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    HoldsT env p i need (fun regs _ => regs .x11 ≠ regs .x13) (fun _ _ _ _ => True) (Stop := AbortStop) := by
  rv_autoT hp with [hL] using [hfail]
  exact absurd hc_1 hpre_6

/-- **`dot` is safe over two `OwnSlice` slices**: it returns, writing nothing outside its stack, or ends the run
    with `a0 = 2`. -/
theorem dotAny (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.Multilinear.Dot.Link)
    (hp : p[i]? = some (Gen.Verifier.Multilinear.Dot.tmpl L)) (hL : L.WF p) {need needM needF : Nat}
    (hnM : 64 + needM ≤ need) (hnF : 64 + needF ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    HoldsT env p i need (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hx, hy⟩, hal⟩, hW⟩ hstop hk => by
    by_cases h : regs .x11 = regs .x13
    · exact DotSliceSafeT.safe env p i L hp hL hnM hnF hmul hfail Q ret top rest regs m
        ⟨⟨he, hs, hst, hn, ⟨h.symm, hx, by rw [h]; exact hy⟩, hal⟩, hW⟩ hstop hk
    · exact dot_ne env p i L hp hL hnF hfail Q ret top rest regs m ⟨⟨he, hs, hst, hn, h, hal⟩, hW⟩ hstop hk

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.dotAny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.dotAny
