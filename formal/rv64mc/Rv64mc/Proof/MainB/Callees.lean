/-
  Rv64mc.Proof.MainB.Callees

  The no-abort contracts `main`'s parts call, as `Prop`s over a function index: each is the statement of a `Table`
  theorem (named at each definition), so a part takes it as a hypothesis and `Table/BoolB3h.lean` instantiates it.

  ## Main definitions

  * `TaW`, `DigW`, `CpW`, `NewB`, `NewF`
-/

import Rv64mc.Proof.MainB.Cuts
import Rv64mc.Proof.Runtime.TryAllocateInB
import Rv64mc.Proof.Runtime.InputDigestB
import Rv64mc.Proof.Bytecode.BytecodeNewB
import Rv64mc.Proof.Bytecode.BytecodeNewW
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

variable (env : Env) (p : Lprog (Op Reg) Reg) (j need : Nat)

/-- The guest crate's `try_allocate_in` with no abort and its heap use: `Table.BoolB1a2.tryAllocateInRv64W`. -/
def TaW : Prop :=
  HoldsT env p j need (Runtime.TryAllocateInB.TryAllocRv64PreB env)
    (fun regs m r' m' => ((TryAllocRv64Post env regs m r' m' ∧
      Runtime.TryAllocateInT.OkBuf env (regs .x13).toNat regs m') ∧
      m'.getMem (taTagAt (regs .x10)) = 0#64) ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.TryAllocateInB.taBudgetRv64 regs m) TryAllocOut

/-- `Input::digest` with four words left, `NEXT` kept: `Table.BoolB3a.inputDigestW`. -/
def DigW : Prop :=
  HoldsT env p j need (Runtime.InputDigestB.DigestPreB env) (Runtime.InputDigestB.PostW env) DigestOut

/-- `memcpy` with its destination `Placed`, `NEXT` kept: `Table.BoolB0.memcpyW`. -/
def CpW : Prop :=
  HoldsT env p j need
    (fun regs m => CopyPreT false env regs m ∧
      ((regs .x12).toNat = 0 ∨ Runtime.WinB.Placed env m (regs .x10) (regs .x12).toNat))
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

/-- `Bytecode::new` with no abort under `Fits nbBudget`, its heap use: `Table.BoolB1d4.bytecodeNewW`. -/
def NewB : Prop :=
  ∀ ws, HoldsT env p j need (Bytecode.BytecodeNewB.PreB env ws)
    (fun r m r' m' => Bytecode.BytecodeNewB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Bytecode.BytecodeNewB.nbBudget r m) (Spec.Whir.SretOut 64)

/-- `Bytecode::new` returns `Model.newRust ws`: `Table.BytecodeP8P3o2.bytecodeNewF`. -/
def NewF : Prop := Bytecode.BytecodeNewW.FnT env p j need

end Rv64mc.Proof.MainB
