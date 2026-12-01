/-
  Rv64mc.Proof.Bus.BusBalW.Defs

  The statement of `verify_bus_balance`'s (index 48) functional total contract, as a corrected second contract
  beside `VerifyBusBalance.specR` (proved: `Total.totalF`). `specR` is false of the binary in two ways, each a
  `usize` the code reads as a word where the mirror reads a natural:

  * the bytecode's length (`BytecodeAt.len` is `BitVec.ofNat 64 bc.len`, unbounded): a ghost `bc'` with
    `bc'.len = bc.len + 2^64` has the same memory and run, the code writes `Ok` and the mirror's
    `evaluateRust bc' _` fails (review of `Bytecode::evaluate` 161, whose `EvalData.len` asks `bc.len < 2^64`);
  * the blocks' coordinates' monomial indices (`BusBlockAt`'s `FormsAt`, `TermIn`'s `UsizesAt`): the code evaluates
    each block's form on its table's padding (`Model.sideStepRust`'s `formEvaluateRust blockForm padding`), reading
    the column `k mod 2^64` where the mirror reads `k` (as `table_sumcheck`'s `TableSumcheckW.Bounds`).

  `PreB` adds both bounds (`BcBound`); `walk` owes them (`bc.len` from `Bytecode::new`, the indices below a table's
  width from `LayoutOkI.idx`). `Post` is two-sided (the match on `Model.verifyBusBalanceRust`).

  ## Main definitions

  * `IdxBound`, `BcBound`, `PreB`, `PostF`, `FnTB`, `specWB`

  ## Main results

  * `ofTB`
-/

import Rv64mc.Proof.Bus.BusBalT.Base
import Rv64mc.Spec.Bus.BusR
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bus.BusBalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Bus

/-- The coordinates' monomial indices of the blocks `bs` below `2^64`. -/
def IdxBound (bs : List BusBlock) : Prop :=
  ∀ b ∈ bs, ∀ f ∈ b.coordinates, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < 2 ^ 64

/-- **The words the code reads as `usize`s are the mirror's naturals**: the bytecode's length, every side's blocks'
    coordinates' indices. -/
def BcBound (l : Model.LayoutRust) (bc : Model.BytecodeRust) : Prop :=
  bc.len < 2 ^ 64 ∧ IdxBound l.push ∧ IdxBound l.pull ∧ IdxBound l.count

/-- **The corrected functional precondition**: the total `PreT`, `specR`'s `PreR` and `BcBound`. -/
def PreB (env : Env) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  BusBalT.PreT env regs m ∧ VerifyBusBalance.PreR env l bc t regs m ∧ BcBound l bc

/-- The functional postcondition: the total `PostT` and the spec's two-sided `Post`. -/
def PostF (env : Env) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  BusBalT.PostT env regs m r' m' ∧ VerifyBusBalance.Post env l bc t regs m r' m'

/-- **The corrected functional total contract of `verify_bus_balance`** (proved by `Total.totalF`). -/
def FnTB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l bc t, HoldsT env p i need (PreB env l bc t) (PostF env l bc t) BusBalT.Out AbortStop

/-- **Its windowed partial contract.** -/
def specWB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l bc t, HoldsW env p i need (PreB env l bc t) (PostF env l bc t) BusBalT.Out

theorem ofTB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnTB env p i need) : specWB env p i need :=
  fun l bc t => (h l bc t).holds_abort_code

end Rv64mc.Proof.Bus.BusBalW

/-- info: 'Rv64mc.Proof.Bus.BusBalW.ofTB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.ofTB
