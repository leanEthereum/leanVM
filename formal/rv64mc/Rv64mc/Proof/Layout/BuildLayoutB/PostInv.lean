/-
  Rv64mc.Proof.Layout.BuildLayoutB.PostInv

  The states of `build_layout` (45) with no abort after its outer loop: at label 338 (`P338B`: `P338`, `NEXT` at most
  `N2`, the kappas `nK` long, `column_kappas`' Model length) and at the placements loop's head (`PRB`: `PR` over the
  `8 (nK - d)` bytes of kappas left after `d` placements, the placements `d` long, `NEXT` at most `N3 + d plG`, each
  growth of the placements' buffer charged at most `plG`, `GrowAmortizedB.gaBudget` at a capacity and a length below
  `nK`).

  ## Main definitions

  * `plG`, `P338B`, `PRB`

  ## Main results

  * `plB_eq`, `kapsOf_len`
-/

import Rv64mc.Proof.Layout.BuildLayoutInvB
import Rv64mc.Proof.Layout.ColumnKappasVals
import Rv64mc.Proof.Layout.BuildLayoutT.Loop

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB

/-- One growth of the placements' buffer at a capacity and a length below `nK`. -/
def plG : Nat := (2 * nK + nK + 1 + 8) * 24 + 7

theorem plB_eq : plB = 103 + nK * plG := rfl

theorem kapsOf_aux (ops acc hs : List Nat) :
    (ops.foldl (fun acc o => acc ++ List.replicate (Model.tableWidthsRust.getD o 0) (hs.getD o 0)) acc).length =
      acc.length + (ops.map fun o => Model.tableWidthsRust.getD o 0).sum := by
  induction ops generalizing acc with
  | nil => simp
  | cons o os ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_replicate, List.map_cons, List.sum_cons]
    omega

/-- **The six tables' kappas** are `nK`, whatever the heights. -/
theorem kapsOf_len (lm lb ks : Nat) (hs : List Nat) :
    (ColumnKappasVals.kapsOf lm lb ks hs [0, 1, 2, 3, 4, 5]).length = nK := by
  unfold ColumnKappasVals.kapsOf
  rw [kapsOf_aux]
  simp only [List.length_cons, List.length_nil]
  decide +kernel

/-- **At label 338 with no abort**: `P338`, `NEXT` at most `N2`, the kappas (`sp + 0xa0`) `nK` long. -/
def P338B (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N2 : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  P338 env top ret regs m R M ∧ (env.next M).toNat ≤ N2 ∧
    (vecLen M (top + 18446744073709551232#64)).toNat = nK

/-- **The placements loop's head with no abort** after `d` placements: `PR` over the `8 (nK - d)` bytes of kappas
    left, the placements (`sp + 0x170`) `d` long, `NEXT` at most `N3 + d plG`. -/
def PRB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (N3 d : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  d ≤ nK ∧ PR env top ret regs m (8 * (nK - d)) R M ∧ (vecLen M (hPl top)).toNat = d ∧
    (env.next M).toNat ≤ N3 + d * plG

end Rv64mc.Proof.Layout.BuildLayoutB
