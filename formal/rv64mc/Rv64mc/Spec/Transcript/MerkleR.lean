/-
  Rv64mc.Spec.Transcript.MerkleR

  `Transcript::merkle`'s contract with the root apart from the transcript (`specR`). The template writes the
  transcript's opening offset (`Transcript.opening_offset`, step 36) and then compares the computed root with the
  given one (`memcmp` at step 91, reading the root at `a2`); `Pre` asks the root only `Safe` (in the heap or at or
  above the stack pointer), which admits it over the transcript. Its two sites (`verify_whir` 351 and 710) pass
  `verify_whir`'s root, which `StackedOpening.WhirPreR` keeps apart from the transcript, and `verify_stacked_opening`'s call passes
  the root at `sp + 0x380` and the transcript at `sp + 0x98` to `sp + 0x200`.

  ## Main definitions

  * `PreR`, `specR`
-/

import Rv64mc.Spec.Transcript.Merkle

namespace Rv64mc.Spec.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

def PreR (env : Env) (t : Model.TState) (root : List (BitVec 8)) (qs : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Pre env t root qs regs m ∧ Apart (regs .x12) Layouts.Digest.byteSize (regs .x11) Layouts.Transcript.byteSize

/-- **`Transcript::merkle`'s contract, the root apart from the transcript.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t root qs, Holds env p i need (PreR env t root qs) (Post env t root qs) Out

end Rv64mc.Spec.Transcript.Merkle
