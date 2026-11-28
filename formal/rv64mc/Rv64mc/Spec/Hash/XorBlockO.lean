/-
  Rv64mc.Spec.Hash.XorBlockO

  A corrected contract of `xor_block(state, block)`, beside `Spec.Hash.XorBlock`: the block also a caller's
  (`Owned`: allocated, or at or above the stack pointer). `XorBlock.Pre` lets the block overlap the 16 bytes below
  the stack pointer, where `xor_block` saves `s0` before it reads the block, and there its lanes are not
  `Model.xorBlockRust`'s (`Table.XorBlockScratch.xorBlock_spec_false`).
-/

import Rv64mc.Spec.Hash.Keccak

namespace Rv64mc.Spec.Hash.XorBlockO

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Hash

/-- `XorBlock.Pre`, the block a caller's. -/
def Pre (env : Env) (ws : List Word) (bs : List (BitVec 8)) (regs : Reg → Word) (m : MachineState) : Prop :=
  XorBlock.Pre env ws bs regs m ∧ env.Owned m (regs .x2) (regs .x11) rate

/-- **The corrected contract of `xor_block`**, function `i` of `p` with `need` bytes of stack. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws bs, Holds env p i need (Pre env ws bs) (XorBlock.Post ws bs) XorBlock.Out

end Rv64mc.Spec.Hash.XorBlockO
