/-
  Rv64mc.Spec.Hash.KeccakF

  What `verifier::hash::keccak_f(state: &mut [u64; 25])` does to the state's `25` lanes at `a0`: it leaves there
  `Model.keccakFRust`'s permutation of them (`Post`), and writes the state besides its stack (`Out`).
-/

import Rv64mc.Core.Repr
import Rv64mc.Model.Hash

namespace Rv64mc.Spec.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- The state's size in bytes: `25` lanes. -/
abbrev stateBytes : Nat := 8 * 25

def Post (ws : List Word) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  WordsAt m' (regs .x10) (Model.keccakFRust ws)

/-- What it writes besides its stack: the state. -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop := InRange (regs .x10) stateBytes b

end Rv64mc.Spec.Hash.KeccakF
