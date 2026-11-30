/-
  Rv64mc.Proof.Bytecode.EvaluateW.Base

  The functional contract of `<Bytecode>::evaluate(&self, point) -> Result<E, VerifierError>` (function 161):
  under `EvaluateT`'s safety precondition and `Spec.Bytecode.Evaluate`'s (the slot in the caller's frame, the bytecode
  `Spec.Walk.BytecodeAt bc`, the point a slice of `pt`, live) with the bytecode's length below `2^64`
  (`EvalData`), it writes `Model.evaluateRust bc pt` at the slot (`Spec.Bytecode.Evaluate.Post`: `Ok` with the value,
  or `Err` where the Model fails), or the run ends with `a0 = 2` (`FnT`); the windowed partial contract follows
  (`specW`).

  ## Main definitions

  * `EvalData`, `PreF`, `FnT`, `specW`

  ## Main results

  * `ofT`
-/

import Rv64mc.Proof.Bytecode.EvaluateT
import Rv64mc.Proof.Multilinear.EqKernelW
import Rv64mc.Proof.Bytecode.EvaluateW.Mem
import Rv64mc.Spec.Bytecode.Evaluate
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Bytecode.EvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- `Spec.Bytecode.Evaluate`'s precondition and the bytecode's length below `2^64` (the length word is the Model's
    `len`). A structure, so that the executor keeps it whole. -/
structure EvalData (env : Env) (bc : Model.BytecodeRust) (pt : List E) (regs : Reg → Word) (m : MachineState) :
    Prop where
  pre : Spec.Bytecode.Evaluate.Pre env bc pt regs m
  len : bc.len < 2 ^ 64

/-- The functional precondition: the safety one (`EvaluateT.PreT`) and `EvalData`. -/
def PreF (env : Env) (bc : Model.BytecodeRust) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  EvaluateT.PreT env regs m ∧ EvalData env bc pt regs m

/-- **The functional total contract of `Bytecode::evaluate`**: `Model.evaluateRust bc pt` at the slot, both of its
    cases (`Spec.Bytecode.Evaluate.Post`). -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc pt, HoldsT env p i need (PreF env bc pt) (Spec.Bytecode.Evaluate.Post bc pt) (Spec.Whir.SretOut 24)
    (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc pt, HoldsW env p i need (PreF env bc pt) (Spec.Bytecode.Evaluate.Post bc pt) (Spec.Whir.SretOut 24)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun bc pt => (h bc pt).holds_abort_code

end Rv64mc.Proof.Bytecode.EvaluateW
