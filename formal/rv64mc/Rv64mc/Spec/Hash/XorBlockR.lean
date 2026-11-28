/-
  Rv64mc.Spec.Hash.XorBlockR

  `xor_block`'s contract with the block apart from its own stack (`specR`). The template saves `s0` at `sp - 8`
  (step 1) before it reads the block's bytes (from step 2); `XorBlock.Pre` places the block nowhere, so a block over
  that slot would be read after it is overwritten. `specR` asks the block `Owned` (below `NEXT` or at or above the
  stack pointer). Its two sites, in `keccak_hash`, pass the data at an offset (owned by `keccak_hash`'s caller, at or
  above its stack pointer, so above `xor_block`'s) and its buffer at `sp + 0xc8` (step 60).

  ## Main definitions

  * `XorBlock.PreR`, `XorBlock.specR`
-/

import Rv64mc.Spec.Hash.Keccak

namespace Rv64mc.Spec.Hash.XorBlock

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

def PreR (env : Env) (ws : List Word) (bs : List (BitVec 8)) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env ws bs regs m ∧ env.Owned m (regs .x2) (regs .x11) rate

/-- **`xor_block`'s contract, the block apart from its stack.** -/
def specR (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws bs, Holds env p i need (PreR env ws bs) (Post ws bs) Out

end Rv64mc.Spec.Hash.XorBlock
