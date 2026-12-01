/-
  Rv64mc.Spec.Walk.ExecutionAl

  `walk`'s and `verify_execution`'s contract with the proof's leaves aligned (statement only). `walk` builds the
  transcript over the `Proof` at `a3` and reaches `Transcript::merkle` through `verify_stacked_opening` (template step
  697), whose result in checked mode (`walk`'s `checked` is folded to `true`) depends on the roots of the paths'
  leaves, hashed from their bytes. `Pre`'s `ProofBodyAt` reads each leaf by `WordsAt` with no alignment of its
  buffer, so `spec` does not follow from the aligned callee contracts (`Spec.Transcript.MerkleAl`). `PreAl` adds
  `ProofAl` of the proof at `a3`, which the decoder in `main` gives (`Spec.Transcript.LeafAligned`). It is implied by
  `spec`.

  **`spec` and `specAl` are false** (argued, review W8 P11b R1-3, `notes/status.md` row 42), assuming some input is
  accepted: `Pre` and `PreAl` fix `bc.len` only modulo `2^64` (`BytecodeAt.len`), so on an accepted input a ghost
  `bc'` with `bc'.len = bc.len + 2^64` has the same memory, the same run and the result `Ok`, while
  `Model.verifyExecutionRust bc'` fails at `evaluateRust`'s size check (`bc.len = 2 ^ point.length`, the point shorter
  than `64`) inside `verifyBusBalanceRust`. The proved contract adds `bc.len < 2^64` (`Proof/WalkC`'s `specAlCWB`).

  ## Main definitions

  * `PreAl`, `specAl`

  ## Main results

  * `specAl_of_spec`
-/

import Rv64mc.Spec.Walk.Execution
import Rv64mc.Spec.Transcript.LeafAligned

namespace Rv64mc.Spec.Walk.Execution

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.Spec.Transcript

/-- `Pre`, the leaves of the proof aligned. -/
def PreAl (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Pre env bc pi pf regs m ∧ ProofAl m (regs .x13) pf

/-- **The contract of `walk` (and of `verify_execution`), the proof's leaves aligned.** -/
def specAl (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc pi pf, Holds env p i need (PreAl env bc pi pf) (Post bc pi pf) Out

theorem specAl_of_spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : spec env p i need) :
    specAl env p i need :=
  fun bc pi pf G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk =>
    h bc pi pf G n Q ret top rest regs m ⟨he, hs, hst, hn, hP.1, hal⟩ hk

end Rv64mc.Spec.Walk.Execution
