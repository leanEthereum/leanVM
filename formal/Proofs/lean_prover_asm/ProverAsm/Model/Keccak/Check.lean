import ProverAsm.Model.Keccak.Lanes
import Fast.FieldCopy

/-!
# The Keccak lanes model on concrete states

Four states permuted lane-interleaved by the AVX2 model are `keccakF1600` of each, the first row
of `permute_first_row` is the permutation's, and the batched form over six states (a group of four
and two one at a time) permutes each.
-/

namespace ProverAsm.Model.Keccak.Check

open LeanVM.Semantics

def state (k : Nat) : KeccakState :=
  Vector.ofFn fun i ↦ ((i.val + 1) * 0x9e3779b97f4a7c15 + k * 0x0123456789abcdef).toUInt64

def states : Vector KeccakState 4 := Vector.ofFn fun l ↦ state l.val

#guard (scatter (permute avx2Ops (gather states))).toList.map (·.toList) ==
  (states.map keccakF1600).toList.map (·.toList)

#guard (List.range 4).all fun l ↦ (List.range 5).all fun i ↦
  (scatter (permuteFirstRow avx2Ops (gather states))).toList[l]!.toList[i]! ==
    (keccakF1600 (state l)).toList[i]!

#guard (keccakFMany 4 ((List.range 6).map state)).map (·.toList) ==
  ((List.range 6).map fun k ↦ keccakF1600 (state k)).map (·.toList)

#guard (permute u64Ops (state 9)).toList == (keccakF1600 (state 9)).toList

end ProverAsm.Model.Keccak.Check
