/-
  Rv64mc.Proof.Bytecode.BlockMembersCalleesB

  What `block_members`' proof with no abort (`BlockMembersB`) reads of its two callees beyond their merged second
  contracts, stated once here so that the callees' proofs and `block_members`' are written against one statement:

  * `CountingSortUsizeB.PostE`: `counting_sort::<usize>`'s result, every element below the members' count `x15`
    (`ElemsBelow`), which passes `block_members`' bounds check `members[index]`;
  * `GroupByWordB.PostF`: `group_by_word`'s `PostB` restated, with the groups' count at most the block's length `N`
    (`block_members`' heap budget) and every group's positions nonempty and in a buffer fresh since the entry, apart
    from the groups' buffer (`GroupByWordT.InnerT`), which `Bytecode::evaluate`'s `PosOwned` needs.

  ## Main definitions

  * `CountingSortUsizeB.ElemsBelow`, `CountingSortUsizeB.PostE`, `CountingSortUsizeB.SpecE`
  * `GroupByWordB.PostF`, `GroupByWordB.SpecF`
-/

import Rv64mc.Proof.Bytecode.CountingSortUsizeB
import Rv64mc.Proof.Bytecode.GroupByWordPartsB
import Rv64mc.Proof.Bytecode.BytecodeOkB

namespace Rv64mc.Proof.Bytecode.CountingSortUsizeB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)

/-- The `n` words from `P`, each below `bound`. -/
def ElemsBelow (M : MachineState) (P : Word) (n bound : Nat) : Prop :=
  ∀ c, c < n → (M.getMem (P + BitVec.ofNat 64 (8 * c))).toNat < bound

/-- `SpecB`'s postcondition and every sorted element below the members' count. -/
def PostE (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ClonePostT env 8 regs m r' m' ∧ ElemsBelow m' (vecPtr m' (regs .x10)) (regs .x12).toNat (regs .x15).toNat

/-- **This `counting_sort` with no abort**, its elements below the members' count. -/
def SpecE (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostE env) SretVecOut

end Rv64mc.Proof.Bytecode.CountingSortUsizeB

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT InnerT)

/-- `PostB` (the total postcondition, every group's count at most `N`, every position below `N`), the groups'
    count at most `N`, and every group's positions nonempty, in a buffer fresh since the entry and apart from the
    groups' buffer. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    (∀ e, e < (vecLen m' (regs .x10)).toNat →
      (m'.getMem (vecPtr m' (regs .x10) + BitVec.ofNat 64 (32 * e) + 24#64)).toNat ≤ (regs .x12).toNat) ∧
    BytecodeOkB.PositionsOk m' (vecPtr m' (regs .x10)) (vecLen m' (regs .x10)).toNat (regs .x12).toNat ∧
    (vecLen m' (regs .x10)).toNat ≤ (regs .x12).toNat ∧
    ∀ e, e < (vecLen m' (regs .x10)).toNat →
      0 < (m'.getMem (vecPtr m' (regs .x10) + BitVec.ofNat 64 (32 * e) + 24#64)).toNat ∧
      InnerT env m m' (vecPtr m' (regs .x10)) (vecCap m' (regs .x10)) (vecPtr m' (regs .x10) + BitVec.ofNat 64 (32 * e))

/-- **`group_by_word` with no abort**, its groups fresh and nonempty. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostF env) SretVecOut

end Rv64mc.Proof.Bytecode.GroupByWordB
