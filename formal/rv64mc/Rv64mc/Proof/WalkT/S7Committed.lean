/-
  Rv64mc.Proof.WalkT.S7Committed

  A second total contract of `Layout::committed` (57), for `walk`'s call at template step 609: `CommittedT.specT`
  asks a model list of placements, each `OptPlacementAt` (tag `0` or `1`), which `walk` cannot give (it knows the
  `Layout`'s placements only as a `VecT`). This one asks only the placements' slice, unless empty, and the result's
  slot in windows and 8-byte aligned, and states nothing of the result; its frame is `Committed.Out`, the slot.

  ## Main definitions

  * `CmPre`

  ## Main results

  * `cmSafe`
-/

import Rv64mc.Proof.Layout.CommittedT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Layout Rv64mc.Spec.Layout.Committed
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinT
open Rv64mc.Gen.Verifier.Layout.Layout.Committed (Link tmpl)

/-- `committed`'s safety precondition: the placements (`a1`, `a2` elements of 24 bytes) none or in a window and
    aligned, the result's slot (`a0`, 24 bytes) in a window and aligned. -/
def CmPre (env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  ((regs .x12).toNat = 0 ∨ (InWin env (regs .x11) (24 * (regs .x12).toNat) ∧ (regs .x11).toNat % 8 = 0)) ∧
    InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0

set_option rv_sym.heap true in
/-- **`Layout::committed` returns from `CmPre`**, writing at most its slot. -/
theorem cmSafe (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (need : Nat) :
    HoldsT env p i need (CmPre env) (fun _ _ _ _ => True) Committed.Out := by
  rv_autoT hp
  all_goals
    have hlt : (regs .x13).toNat < (regs .x12).toNat := by
      first
        | exact BitVec.lt_def.1 hc
        | exact BitVec.lt_def.1 hc_1
    obtain ⟨hS, hSa⟩ := hpre_6.resolve_left (by omega)
    have hx := Rv64mc.Proof.Layout.CommittedT.elem_toNat24 (q := regs .x11) (x := regs .x13) (by have := hS.lt; omega)
    have hd0 := hS.dword hpre_10 hSa hx (by omega) (by omega)
    have hd8 := hS.dword_add hpre_10 hSa hx (k := 8) (by omega) (by omega)
    have hd16 := hS.dword_add hpre_10 hSa hx (k := 16) (by omega) (by omega)
  · exact hd0.1
  · exact hd0.2
  · exact hd8.1
  · exact hd8.2
  · exact hd16.1
  · exact hd16.2

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.cmSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.cmSafe
