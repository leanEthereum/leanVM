/-
  Rv64mc.Spec.Bus.BusR

  `verify_bus_balance`'s and `table_sumcheck`'s contracts with what keeps the transcript's proof, the result's slot
  and the arguments apart. Each holds a transcript and calls the transcript's methods (`table_sumcheck`: `sumcheck`
  at step 59, `next_scalars` at step 274; `verify_bus_balance`: `table_sumcheck` and the GKR), whose preconditions
  ask its proof safe from the callee's frame (`ProofSafe`) and the slot apart from the proof; neither first `Pre`
  gives them, so neither first contract can be proved: a proof header in the frame below the entry's stack pointer
  is overwritten by the prologue's saves, and `Post`'s `TranscriptAt` then fails. Besides:

  * `verify_bus_balance` reads the layout at `a1` (192 bytes) and the bytecode it points to (at `Layout.bytecode`,
    32 bytes) after writing the slot and the transcript: both apart from both (`BusBalT.Ctx`'s `apSL`, `apLT`,
    `BcApart`);
  * `table_sumcheck` re-reads its stack arguments `[sp, sp + 32)` (steps 166, 272, 314, 484) after the transcript
    and the slot are written: both at or above `sp + 32` (`TableSumcheckT.Ctx`'s `hT`, `hS`).

  The added conjuncts are the total contracts' (`BusBalT.PreTB`, `TableSumcheckT.Ctx`). `walk` meets them at its
  two sites (steps 133 and 284): the slot `sp + 0x2c0`, the layout `sp + 0x200`, the transcript `sp + 0x98` and, for
  `table_sumcheck`, the four stack words at `sp + 0` to `sp + 0x18` of walk's frame, the proof and the bytecode in
  `main`'s frame.

  ## Main definitions

  * `VerifyBusBalance.PreR`, `VerifyBusBalance.specR`, `TableSumcheck.PreR`, `TableSumcheck.specR`
-/

import Rv64mc.Spec.Bus.VerifyBusBalance
import Rv64mc.Spec.Bus.TableSumcheck

namespace Rv64mc.Spec.Bus

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript

namespace VerifyBusBalance

/-- The bytecode's address, held by the layout at `a`. -/
def bytecodeOf (m : MachineState) (a : Word) : Word := m.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)

def PreR (env : Env) (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Pre env l bc t regs m ∧ ProofSafe env m (regs .x2) (regs .x12) ∧
    Apart (regs .x10) Layouts.ResultBusResult.byteSize (proofAddr m (regs .x12)) Layouts.Proof.byteSize ∧
    Apart (regs .x10) Layouts.ResultBusResult.byteSize (regs .x11) Layouts.Layout.byteSize ∧
    Apart (regs .x11) Layouts.Layout.byteSize (regs .x12) Layouts.Transcript.byteSize ∧
    Apart (bytecodeOf m (regs .x11)) Layouts.Bytecode.byteSize (regs .x10) Layouts.ResultBusResult.byteSize ∧
    Apart (bytecodeOf m (regs .x11)) Layouts.Bytecode.byteSize (regs .x12) Layouts.Transcript.byteSize

/-- **`verify_bus_balance`'s contract, the proof safe and the reads apart from the writes.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ l bc t, Holds env p i need (PreR env l bc t) (Post env l bc t) Out

end VerifyBusBalance

namespace TableSumcheck

def PreR (env : Env) (tables : List Model.TableRust) (heights : List Nat) (forms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env tables heights forms cps fps eqp target t regs m ∧ ProofSafe env m (regs .x2) (transcript regs m) ∧
    Apart (regs .x10) Layouts.ResultTableEvaluations.byteSize (proofAddr m (transcript regs m))
      Layouts.Proof.byteSize ∧
    (regs .x2).toNat + 32 ≤ (transcript regs m).toNat ∧ (regs .x2).toNat + 32 ≤ (regs .x10).toNat

/-- **`table_sumcheck`'s contract, the proof safe and the stack arguments apart from the writes.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights forms cps fps eqp target t,
    Holds env p i need (PreR env tables heights forms cps fps eqp target t)
      (Post env tables heights forms cps fps eqp target t) Out

end TableSumcheck

end Rv64mc.Spec.Bus
