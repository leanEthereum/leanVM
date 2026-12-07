/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Base

  What `Bytecode::new`'s functional proof (`BytecodeNewW`) shares: the contract (`PreF`, `PostF`, `FnT`, `specW`,
  `ofT`), the contract of `block_members` it uses (`BmT`: `BlockMembersW.FnT` with the result's pointer at most
  `NEXT` when it has no capacity, `EmptyPtr`, which `BlockMembersW.PostF` does not state and `Spec.Walk.BlockAt` asks
  of an empty block), the slice's chunks (`chunk`, `chunksW_eq`), and a block in memory as the result reads it
  (`Spec.Walk.BlockAt`) with its buffers from `lo` on (`BlockLo`): built from `block_members`' postcondition
  (`blockW_of`), moved to another header and kept by a memory that keeps everything from `lo` up to `NEXT`
  (`block_move`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `EmptyPtr`, `BmT`, `chunk`, `BlockLo`, `BlockW`

  ## Main results

  * `ofT`, `bmT_of`, `chunksW_eq`, `chunksW_length`, `chunksW_getElem`, `halves_keep`, `member_keep`, `block_move`,
    `blockW_of`, `bytes_keep`, `tag_eq`
-/

import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Model.Extra.Field
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow
import Rv64mc.Spec.Field.KInv
import Rv64mc.Proof.Runtime.SavedT
import Lprog.Contract
import Rv64mc.Spec.Field.EMul
import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Proof.Runtime.DropSliceT
import Rv64mc.Proof.Transcript.Bytes
import Rv64mc.Proof.Bytecode.IsValidEncoding
import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Bytecode.GroupByWordB
import Rv64mc.Proof.Bytecode.CountingSortPairsW
import Rv64mc.Spec.Walk.Repr

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt LiveVecAt)
open Rv64mc.Spec.Walk (HalvesAt)


/-! ## The slice's chunks -/

/-- Chunk `j` of the words: at most `2^14` words from word `2^14 j`. -/
def chunk (ws : List Word) (j : Nat) : List Word := (ws.drop (16384 * j)).take 16384

theorem chunksW_eq {α : Type} (S : Nat) (hS : 0 < S) :
    ∀ (n : Nat) (l : List α), l.length ≤ n →
      Model.chunksW S l = (List.range ((l.length + S - 1) / S)).map fun j => (l.drop (S * j)).take S
  | 0, l, h => by
    have h0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst h0
    rw [Model.chunksW, dite_eq_left (Or.inl rfl)]
    simp only [List.length_nil, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hS Nat.one_pos), List.range_zero,
      List.map_nil]
  | n + 1, l, h => by
    by_cases hl : l = []
    · subst hl
      rw [Model.chunksW, dite_eq_left (Or.inl rfl)]
      simp only [List.length_nil, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hS Nat.one_pos), List.range_zero,
        List.map_nil]
    · have hL : 0 < l.length := List.length_pos_iff.mpr hl
      rw [Model.chunksW, dite_eq_right (fun h' => h'.elim hl (by omega)),
        chunksW_eq S hS n (l.drop S) (by simp only [List.length_drop]; omega)]
      have e : (l.length + S - 1) / S = ((l.drop S).length + S - 1) / S + 1 := by
        simp only [List.length_drop]
        rw [Nat.div_eq_sub_div hS (by omega), show l.length + S - 1 - S = l.length - 1 by omega]
        rcases Nat.lt_or_ge l.length S with h1 | h1
        · rw [Nat.div_eq_of_lt (show l.length - 1 < S by omega),
            Nat.div_eq_of_lt (show l.length - S + S - 1 < S by omega)]
        · rw [show l.length - S + S - 1 = l.length - 1 by omega]
      rw [e, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, List.drop_drop]
      congr 2
      rw [Nat.mul_succ, Nat.add_comm]

theorem chunksW_getElem (ws : List Word) {j : Nat} (h : j < (Model.chunksW 16384 ws).length) :
    (Model.chunksW 16384 ws)[j] = chunk ws j := by
  simp only [chunksW_eq 16384 (by decide) ws.length ws le_rfl, List.getElem_map, List.getElem_range, chunk]

theorem chunk_length (ws : List Word) (j : Nat) : (chunk ws j).length = min 16384 (ws.length - 16384 * j) := by
  simp only [chunk, List.length_take, List.length_drop]

end Rv64mc.Proof.Bytecode.BytecodeNewW
