/-
  Rv64mc.Spec.Whir.FoldRowR

  `fold_row`'s contract with its row's header in the caller's frame and its buffer apart from the rounds (`specR`).
  It folds the row in place: each round writes the buffer (steps 63, 64) and the next round reads the rounds again
  (steps 32 to 35), and after the loop the header is reloaded (steps 74, 75). `Pre` asks the buffer and the rounds
  `Live` and the header `Owned`, which admits the buffer over the rounds or the header inside the buffer;
  `FoldRowT.PreT` has the header at or above the stack pointer. Both sites (`verify_whir` 501, 736) pass a header of
  their frame (`sp + 0x228`, `sp + 0x1e8`) and a row buffer allocated after the rounds' vector last grew (step 235),
  so apart from it.

  ## Main definitions

  * `PreR`, `specR`
-/

import Rv64mc.Spec.Whir.FoldRow
import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Spec.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier

def PreR (env : Env) (values : List E) (rs : List FoldRound) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env values rs regs m ∧ Rv64mc.Spec.Transcript.InFrame (regs .x2) (regs .x10) Layouts.Vec.byteSize ∧
    Rv64mc.Spec.Transcript.Apart (vecPtr m (regs .x10)) (Layouts.E.byteSize * values.length) (regs .x12)
      (Layouts.FoldRound.byteSize * rs.length)

/-- **`fold_row`'s contract, its header in the caller's frame and its buffer apart from the rounds.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ values rs, Holds env p i need (PreR env values rs) (Post values rs) Out

end Rv64mc.Spec.Whir.FoldRow
