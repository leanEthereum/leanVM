/-
  Rv64mc.Proof.Multilinear.DotSliceSafeT

  `dot`'s safety over two slices of one length, each `OwnSlice` (`safe`): beside `DotSafeT.dotSafe`, whose `PreS`
  asks each slice `Owned` even when empty. An empty vector's pointer is not tracked by the vectors' contracts (a
  `VecT` with no capacity says nothing of it), so a caller passing a vector that may be empty states `OwnSlice`.
  Nonempty, `PreS` follows and `DotSafeT.dotSafe` applies; empty, `zero` steps the template: the lengths agree, the
  loop is skipped and `dot` returns.

  ## Main definitions

  * `PreO`

  ## Main results

  * `zero`, `safe`
-/

import Rv64mc.Proof.Multilinear.DotSafeT
import Rv64mc.Proof.Multilinear.OwnSliceT

namespace Rv64mc.Proof.Multilinear.DotSliceSafeT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Multilinear.Dot (Link tmpl)

/-- Slices of one length `a1 = a3`, each `OwnSlice` (empty, or the caller's, in a window and 8-byte aligned). -/
def PreO (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  regs .x13 = regs .x11 ∧ OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
    OwnSlice env m (regs .x2) (regs .x12) (regs .x11).toNat

set_option rv_sym.heap true in
/-- **Two empty slices**: `dot` returns. -/
theorem zero (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 64 ≤ need) :
    HoldsT env p i need (fun regs _ => regs .x11 = 0#64 ∧ regs .x13 = 0#64) (fun _ _ _ _ => True)
      (Stop := AbortStop) := by
  rv_autoT hp

/-- **`dot` is safe over two `OwnSlice` slices of one length**: it returns, writing nothing outside its stack, or
    ends the run with `a0 = 2`. -/
theorem safe (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needF : Nat} (hnM : 64 + needM ≤ need) (hnF : 64 + needF ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hfail : Aborts env p L.assertFailedUsizeUsize.idx needF) :
    HoldsT env p i need (PreO env) (fun _ _ _ _ => True) (Stop := AbortStop) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨h13, hx, hy⟩, hal⟩, hW⟩ hstop hk => by
    by_cases h0 : (regs .x11).toNat = 0
    · have e0 : regs .x11 = 0#64 := BitVec.eq_of_toNat_eq h0
      exact zero env p i L hp (by omega) Q ret top rest regs m
        ⟨⟨he, hs, hst, hn, ⟨e0, h13.trans e0⟩, hal⟩, hW⟩ hstop hk
    · obtain ⟨hox, hwx, hax⟩ := hx.resolve_left h0
      obtain ⟨hoy, hwy, hay⟩ := hy.resolve_left h0
      exact DotSafeT.dotSafe (DotOwnT.total env p i L hp hL hnM hnF hmul hfail) Q ret top rest regs m
        ⟨⟨he, hs, hst, hn, ⟨h13, hox, hoy, .inr ⟨hwx, hax, hwy, hay⟩⟩, hal⟩, hW⟩ hstop hk

end Rv64mc.Proof.Multilinear.DotSliceSafeT

/-- info: 'Rv64mc.Proof.Multilinear.DotSliceSafeT.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.DotSliceSafeT.safe
