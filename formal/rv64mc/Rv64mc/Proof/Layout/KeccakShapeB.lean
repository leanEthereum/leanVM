/-
  Rv64mc.Proof.Layout.KeccakShapeB

  `keccak_shape` (180) never aborts on a slice of at least six heights: `KeccakShapeT.specT` with no stopping set,
  under `PreB`: the total precondition, at least six heights (`6 ≤ a1`), and the slice `Placed` (for
  `HoldsT.within`). The length check passes, so `panic_bounds_check` is not reached. The proof is the total one,
  whose closer refutes the abort path. It does not allocate.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Layout.KeccakShapeT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Layout.KeccakShapeB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Layout.KeccakShape Rv64mc.Proof.Layout.KeccakShape
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Layout.KeccakShapeT (SliceWin)
open Rv64mc.Gen.Verifier.Layout.KeccakShape (Link tmpl)

/-- The precondition with no abort: the total one, at least six heights, the slice `Placed`. -/
def PreB (env : Env) (hs : List Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  (Pre hs regs m ∧ SliceWin env regs m) ∧ 6 ≤ (regs .x11).toNat ∧ Placed env m (regs .x10) (8 * (regs .x11).toNat)

/-- **`keccak_shape` with no abort**, for every slice of at least six heights. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ hs, HoldsT env p i need (PreB env hs) (Post hs)

set_option rv_sym.heap true in
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) : specB env p i need := by
  intro hs
  rv_autoT hp with [hL] using [hpanic]
  exact load_heights hpre_7 hc

/-- `PreB` at a heap end no lower than `NEXT`: the slice `Placed`. -/
theorem preB_lower {env : Env} {hs : List Nat} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : PreB env hs regs m) (hn : (env.next m).toNat ≤ env.heapEnd.toNat) (hle : (env.next m).toNat ≤ hE.toNat) :
    PreB (env.lowerHeap hE) hs regs m := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨h1, ?_⟩, h3, h4⟩
  rcases h2 with h0 | ⟨hw, ha⟩
  · exact .inl h0
  · exact .inr ⟨Runtime.WinB.InWin.lower hw h4 hn hle, ha⟩

end Rv64mc.Proof.Layout.KeccakShapeB

/-- info: 'Rv64mc.Proof.Layout.KeccakShapeB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.KeccakShapeB.total
