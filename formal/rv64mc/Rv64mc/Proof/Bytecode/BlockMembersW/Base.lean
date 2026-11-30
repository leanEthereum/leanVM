/-
  Rv64mc.Proof.Bytecode.BlockMembersW.Base

  `block_members`'s functional contract (function 217): from `group_by_word`'s precondition (`GroupByWordW.PreF`: the
  block's words, the result's slot a caller's at or above the stack pointer), the result holds
  `Model.blockMembersRust block` (`GroupByWordW.MembersF`, its length the members'), each member's positions none or
  fresh since the entry (`BlockMembersB.PosFresh`); total (`FnT`) and windowed (`specW`, by `ofT`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`

  ## Main results

  * `ofT`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.Base
import Rv64mc.Proof.Bytecode.BlockMembersPartsB

namespace Rv64mc.Proof.Bytecode.BlockMembersW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- The functional precondition: `group_by_word`'s. -/
def PreF (env : Env) (block : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  GroupByWordW.PreF env block regs m

/-- The functional postcondition: `PostT`, the result holding `Model.blockMembersRust block` (`MembersF`, its length
    the members'), each member's positions none or fresh since the entry (`PosFresh`). -/
def PostF (env : Env) (block : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  GroupByWordT.PostT env regs m r' m' ∧ (vecLen m' (regs .x10)).toNat = (Model.blockMembersRust block).length ∧
    GroupByWordW.MembersF m' (vecPtr m' (regs .x10)) (Model.blockMembersRust block) ∧
    BlockMembersB.PosFresh env m m' (vecPtr m' (regs .x10)) (vecLen m' (regs .x10)).toNat

/-- **`block_members`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block, HoldsT env p i need (PreF env block) (PostF env block) SretVecOut (Stop := AbortStop)

/-- **`block_members`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block, HoldsW env p i need (PreF env block) (PostF env block) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun block => (h block).holds_abort_code

end Rv64mc.Proof.Bytecode.BlockMembersW
