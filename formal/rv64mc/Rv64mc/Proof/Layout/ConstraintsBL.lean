/-
  Rv64mc.Proof.Layout.ConstraintsBL

  `Table::constraints` (145) with no abort and its result's length stated (`SpecBL`): `ConstraintsB.SpecB`'s
  precondition, and besides `ConstraintsOwnT.PostT` (`ConstraintsT.PostT`, an empty result's pointer `8`, which
  `dot`'s ownership of the empty slice reads) the result has `N_CONSTRAINTS[opcode]` elements (`LenNc`), two for
  the jump table (opcode `4`, `jump_constraints`' two) and none for any other. `table_sumcheck` (54) needs it: its
  `dot` of the constraint powers' range of `n_constraints()` elements with the constraints asserts equal lengths.
  The proof is `ConstraintsB.total`'s.

  ## Main definitions

  * `LenNc`, `SpecBL`

  ## Main results

  * `nc_ne4`, `totalL`, `withinL`
-/

import Rv64mc.Proof.Layout.ConstraintsB
import Rv64mc.Proof.Layout.ConstraintsOwnT
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.ConstraintsBL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.JumpConstraintsB (jcBudget)
open Rv64mc.Proof.Layout.ConstraintsT (PreT PostT)
open Rv64mc.Proof.Layout.ConstraintsB (PreB)
open Rv64mc.Gen.Verifier.Layout.Table.Constraints (Link tmpl)

/-- The result (at `sret`) has `N_CONSTRAINTS[opcode]` elements, the opcode in `a1`. -/
def LenNc (regs : Reg → Word) (m' : MachineState) : Prop :=
  (vecLen m' (regs .x10)).toNat = Model.nConstraintsRust.getD (regs .x11).toNat 0

/-- **`Table::constraints` with no abort and its length**: `PreB` to `ConstraintsOwnT.PostT` (`PostT`, the empty
    result's pointer `8`) and `LenNc`. -/
def SpecBL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun regs m r' m' => ConstraintsOwnT.PostT env regs m r' m' ∧ LenNc regs m')
    SretVecOut

/-- Every opcode but the jump table's has no constraint. -/
theorem nc_ne4 {k : Nat} (h : k ≠ 4) : Model.nConstraintsRust.getD k 0 = 0 := by
  rcases Nat.lt_or_ge k 6 with hk | hk
  · interval_cases k <;> first | rfl | omega
  · simp [Model.nConstraintsRust, List.getD, hk]

set_option rv_sym.heap true in
/-- **`Table::constraints` with no abort and its length**, with no stack beyond `jump_constraints`'. -/
theorem totalL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hjc : JumpConstraintsB.SpecB env p L.jumpConstraints.idx need) : SpecBL env p i need := by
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
  · rw [nc_ne4 fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))]; rfl
  · exact hpre_11 (by rw [hc]; rfl)
  · rwa [Runtime.ReserveT.vecLen_eq, Runtime.ReserveT.vecCap_eq] at hret1_21
  · exact .inr ⟨hret1_22, hret1_23⟩
  · rw [hret1_22, hc]; rfl

/-- **`Table::constraints`' heap use** with its length: `NEXT` at most `39` bytes higher (`HoldsT.within`). -/
theorem withinL {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecBL env p i need)
    (hl : ∀ hE, SpecBL (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => (ConstraintsOwnT.PostT env regs m r' m' ∧ LenNc regs m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + jcBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => ConstraintsB.preB_lower h hE

end Rv64mc.Proof.Layout.ConstraintsBL

/-- info: 'Rv64mc.Proof.Layout.ConstraintsBL.totalL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ConstraintsBL.totalL
