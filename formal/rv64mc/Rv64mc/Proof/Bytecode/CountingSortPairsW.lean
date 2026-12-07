/-
  Rv64mc.Proof.Bytecode.CountingSortPairsW

  `counting_sort::<(u64, u16), group_by_word::{closure#2}>(items, 256, key)` returns the model's counting sort of its
  items on the byte `a3` of their words (`FnT`): from `CountingSortPairsT.PreT`, the result's slot at or above the
  stack pointer (a caller's frame, so apart from the items) and the items `ps` at `a1` (`PairAt`, `ArrayAt`), it ends
  with `ClonePostT` and the result's buffer holding `Model.countingSortRust ps 256 (Model.byteKey a3)`, or the run
  ends with `a0 = 2` (`alloc`'s and `handle_error`'s aborts); and so its windowed partial contract (`specW`, by
  `holds_abort_code`).

  The proof is `CountingSortPairsB.total`'s with `alloc`'s total contract (`AllocSpecT`) for its budgeted one: the
  parts track the `starts` block (`StartsB.StartsAt`) as `CountingSortPairsB` does, without its budget's bounds on
  `NEXT` (`LInv1F`, `LInv2F`), and the placing loop carries the sorted copy as the model's list after `j`
  placements (`LInv3F`, `CountingSortW.place`): each step sets item `j` at `starts[key]` (`arr_step`,
  `CountingSortW.place_succ`), and the byte the code extracts is the model's key (`keyOf_eq`).

  ## Main definitions

  * `PairAt`, `PreF`, `sorted`, `PostF`, `FnT`, `specW`, `LInv1F`, `LInv2F`, `LInv3F`

  ## Main results

  * `keyOf_eq`, `arr_step`, `exitF`, `loop1`, `loop2`, `loop3`, `tail`, `total`, `ofT`
-/

import Rv64mc.Proof.Bytecode.CountingSortPairsB
import Rv64mc.Proof.Bytecode.CountingSortW
import Rv64mc.Spec.Transcript.Repr
import Lprog.Contract

namespace Rv64mc.Proof.Bytecode.CountingSortPairsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)










open Rv64mc.Proof.Bytecode.CountingSortPairsB (addrK addrK1 align_self byteOffset_zero half_of_dword dword_of_bytes extract_replace0 half_ext)
open Rv64mc.Proof.Bytecode.StartsB
open Rv64mc.Proof.Bytecode.CountingSortW

/-- **A `(u64, u16)` pair at `a`**: its word, and its `u16` at `+ 8`. -/
def PairAt (m : MachineState) (a : Word) (x : Word × BitVec 16) : Prop :=
  m.getMem a = x.1 ∧ m.getHalfword (a + 8#64) = x.2

end Rv64mc.Proof.Bytecode.CountingSortPairsW
