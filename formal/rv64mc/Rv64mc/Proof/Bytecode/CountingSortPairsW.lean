/-
  Rv64mc.Proof.Bytecode.CountingSortPairsW

  A `(u64, u16)` pair in memory (`PairAt`: its word, and its `u16` at `+ 8`), the items `counting_sort` sorts in
  `group_by_word`, for the proof of `Bytecode::new` (`Proof/BytecodeNew/`).

  ## Main definitions

  * `PairAt`
-/

import Rv64mc.Proof.Bytecode.CountingSortPairsB
import Rv64mc.Proof.Bytecode.CountingSortW
import Rv64mc.Spec.Transcript.Repr
import Lprog.Contract

namespace Rv64mc.Proof.Bytecode.CountingSortPairsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)

open Rv64mc.Proof.Bytecode.CountingSortPairsB (addrK addrK1 align_self byteOffset_zero half_of_dword dword_of_bytes
  extract_replace0 half_ext)
open Rv64mc.Proof.Bytecode.StartsB
open Rv64mc.Proof.Bytecode.CountingSortW

/-- **A `(u64, u16)` pair at `a`**: its word, and its `u16` at `+ 8`. -/
def PairAt (m : MachineState) (a : Word) (x : Word × BitVec 16) : Prop :=
  m.getMem a = x.1 ∧ m.getHalfword (a + 8#64) = x.2

end Rv64mc.Proof.Bytecode.CountingSortPairsW
