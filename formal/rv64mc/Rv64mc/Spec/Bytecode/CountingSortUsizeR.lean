/-
  Rv64mc.Spec.Bytecode.CountingSortUsizeR

  `counting_sort::<usize>`'s contract with its result's slot in the caller's frame (`specR`). The template writes
  the result's header (steps 63 to 65, 70) and then reads the items (`memcpy` at step 69, loads at step 71) and the
  blocks' lengths (step 75); `Pre` asks the slot `Owned` and the items and lengths `Live`, which admits the slot
  over them. A slot in the caller's frame is apart from both. The one site (`block_members` step 52) passes
  `sp + 0x18` of its frame (the input vector's header, read before the call) and heap buffers.

  ## Main definitions

  * `PreR`, `specR`
-/

import Rv64mc.Spec.Bytecode.CountingSortUsize
import Rv64mc.Spec.Transcript.Repr

namespace Rv64mc.Spec.Bytecode.CountingSortUsize

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

def PreR (env : Env) (items : List Nat) (keys : Nat) (lens : List Nat) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  Pre env items keys lens regs m ∧ Spec.Transcript.InFrame (regs .x2) (regs .x10) Layouts.Vec.byteSize

/-- **`counting_sort::<usize>`'s contract, its slot in the caller's frame.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ items keys lens, Holds env p i need (PreR env items keys lens) (Post env items keys lens)
    (Whir.SretOut Layouts.Vec.byteSize)

end Rv64mc.Spec.Bytecode.CountingSortUsize
