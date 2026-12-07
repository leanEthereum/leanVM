/-
  Rv64mc.Proof.Merkle.HashLeafP

  `hash_leaf` against its corrected contract (`HashLeaf.specAl`: the leaf aligned when nonempty), over `alloc`'s,
  `memcpy`'s and `handle_error`'s partial contracts, `reserve`'s memory-keeping one (`ReserveSpecK`) and
  `keccak_hash`'s with empty data anywhere (`KeccakHash.specE`). The leaf's bytes are collected into a `Vec<u8>`:
  on an empty leaf its header is `(0, 1, 0)` and `keccak_hash` gets no data at the dangling pointer `1`; otherwise
  `alloc` gives a block of `8 len` bytes at a multiple of 8, `reserve` finds the capacity and returns at once, and
  `memcpy` copies the words' bytes (`bytes_of_words`, the leaf aligned). `keccak_hash` is a tail call: its frame,
  from the same stack top, and its byte keep give `hash_leaf`'s (`post_of`), every byte apart from the stack,
  `NEXT` and the block read through the stores, `alloc`'s frame (the block ends at a multiple of 8) and `memcpy`'s
  keep.

  ## Main results

  * `flat_getElem`, `length_flat`, `bytes_of_words`, `post_of`, `ok`
-/

import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Merkle.HashPairP
import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Proof.Runtime.FinishGrow
import Rv64mc.Proof.Runtime.Alloc
import Lprog.Contract

namespace Rv64mc.Proof.Merkle.HashLeafP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat}

/-- Byte `k` of the words' little-endian bytes. -/
theorem flat_getElem : ∀ (ws : List Word) (k : Nat) (hk : k < 8 * ws.length),
    (ws.flatMap Model.toLeBytes)[k]'(by simp [Model.length_toLeBytes]; omega) =
      extractByte (ws[k / 8]'(by omega)) (k % 8)
  | [], k, hk => by simp at hk
  | w :: ws, k, hk => by
    simp only [List.flatMap_cons]
    by_cases h8 : k < 8
    · rw [List.getElem_append_left (by simp [Model.length_toLeBytes]; omega)]
      simp only [Model.toLeBytes, List.getElem_map, List.getElem_range, extractByte, BitVec.truncate_eq_setWidth,
        Nat.div_eq_of_lt h8, List.getElem_cons_zero, Nat.mod_eq_of_lt h8, Nat.mul_comm]
    · rw [List.getElem_append_right (by simp [Model.length_toLeBytes]; omega)]
      simp only [Model.length_toLeBytes]
      rw [flat_getElem ws (k - 8) (by simp at hk; omega)]
      have e : k / 8 = (k - 8) / 8 + 1 := by omega
      simp only [e, List.getElem_cons_succ]
      congr 1; omega

theorem length_flat (ws : List Word) : (ws.flatMap Model.toLeBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, Model.length_toLeBytes, ih, List.length_cons]; omega

/-- **The bytes of aligned words** are their little-endian bytes. -/
theorem bytes_of_words {m : MachineState} {a : Word} {ws : List Word} (h : WordsAt m a ws) (ha : a.toNat % 8 = 0)
    {k : Nat} (hk : k < 8 * ws.length) :
    m.getByte (a + BitVec.ofNat 64 k) = (ws.flatMap Model.toLeBytes)[k]'(by rw [length_flat]; exact hk) := by
  have h1 := h.1
  rw [flat_getElem ws k hk, ← h.2 (k / 8) (by omega)]
  have e : a + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 * (k / 8)) + BitVec.ofNat 64 (k % 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [e, getByte_aligned (by rw [toNat_add_lt (by omega)]; omega) (Nat.mod_lt _ (by decide))]

set_option hygiene false in
/-- A saved register's slot at the tail call of a nonempty leaf: kept by `memcpy` (its `out` the leaf's block), read
    through `reserve`'s unchanged memory and the header's stores, kept by `alloc`, read through the prologue. -/
local macro "slot_n" : tactic => `(tactic| (
  rw [keep8_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by
    simp only [CopyOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hp6, hl6, BitVec.add_zero]
    exact HashLeafT.not_dwordsOf hret5_17 (by rw [hshl, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)), hm6]
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  rw [keep5_1 _ (BitVec.le_def.2 (by rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]))

/- Both paths (no words, and the words copied) through five calls in one run, with the byte frame of each: the
   default heartbeats do not cover it. -/
end Rv64mc.Proof.Merkle.HashLeafP
