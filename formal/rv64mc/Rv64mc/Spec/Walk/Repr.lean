/-
  Rv64mc.Spec.Walk.Repr

  The `u16`s a bytecode block's member positions are, in memory (`HalvesAt`): half `k` at `a + 2k`, little-endian.
-/

import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Model.Walk

namespace Rv64mc.Spec.Walk

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.Spec.Transcript

/-- **The `u16`s `hs` from `a`**, half `k` at `a + 2k`, little-endian. -/
def HalvesAt (m : MachineState) (a : Word) (hs : List (BitVec 16)) : Prop :=
  a.toNat + 2 * hs.length < 2 ^ 64 ∧ ∀ k (h : k < hs.length),
    m.getByte (a + BitVec.ofNat 64 (2 * k + 1)) ++ m.getByte (a + BitVec.ofNat 64 (2 * k)) = hs[k]

end Rv64mc.Spec.Walk
