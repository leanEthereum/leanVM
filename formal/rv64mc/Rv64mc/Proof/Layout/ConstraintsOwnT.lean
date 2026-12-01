/-
  Rv64mc.Proof.Layout.ConstraintsOwnT

  A second total contract of `Table::constraints`, beside `ConstraintsT.SpecT`: its postcondition adds that the empty
  result's pointer is the dangling `8` (below `NEXT`), so that a caller can pass the result as a slice owned by it
  (`table_sumcheck` passes it to `dot`, whose precondition asks every slice owned, empty or not).

  ## Main definitions

  * `PostT`, `SpecT`

  ## Main results

  * `total`, `specT_of`
-/

import Rv64mc.Proof.Layout.ConstraintsT

namespace Rv64mc.Proof.Layout.ConstraintsOwnT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Layout.Table.Constraints (Link tmpl)

/-- The postcondition: `ConstraintsT.PostT`, and the result's pointer `8` when it is empty. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ConstraintsT.PostT env regs m r' m' ∧ ((vecLen m' (regs .x10)).toNat = 0 → vecPtr m' (regs .x10) = 8#64)

/-- **The second total contract of `Table::constraints`**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ConstraintsT.PreT env) (PostT env) SretVecOut AbortStop

set_option rv_sym.heap true in
/-- **`Table::constraints` is total**, with the empty result's pointer. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hjc : JumpConstraintsT.SpecT env p L.jumpConstraints.idx need) : SpecT env p i need := by
  rv_autoT hp with [hL] using [hjc]
  all_goals try
    have h0 : ((((m.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64)
        0#64).getMem (rvCapAt (regs .x10))) = 0#64 := by
      simp only [rvCapAt, Layouts.RawVecInner.cap, BitVec.add_zero]
      rw [MachineState.getMem_setMem_ne (Ne.symm (Tactic.add_ne (by decide))),
        MachineState.getMem_setMem_ne (Ne.symm (Tactic.add_ne (by decide))), MachineState.getMem_setMem_eq]
    rw [h0]
  · exact .inl rfl
  · decide
  · rwa [Runtime.ReserveT.vecLen_eq, Runtime.ReserveT.vecCap_eq] at hret1_21
  · exact .inr ⟨hret1_22, hret1_23⟩

/-- The second contract gives the first. -/
theorem specT_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecT env p i need) :
    ConstraintsT.SpecT env p i need :=
  fun Q ret top rest regs m hpre hstop hk =>
    h Q ret top rest regs m hpre hstop fun r' m' ⟨⟨h1, h2, h3, h4⟩, h5⟩ =>
      hk r' m' ⟨⟨h1, h2, h3, h4.1⟩, h5⟩

end Rv64mc.Proof.Layout.ConstraintsOwnT

/-- info: 'Rv64mc.Proof.Layout.ConstraintsOwnT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ConstraintsOwnT.total
