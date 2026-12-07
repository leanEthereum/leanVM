/-
  Rv64mc.Proof.Merkle.HashLeafP

  For `hash_leaf`'s proof: the leaf's words as their little-endian bytes (`flat_getElem`, `length_flat`), and the
  bytes of aligned words in memory (`bytes_of_words`), what `memcpy` copies into the leaf's `Vec<u8>`.

  ## Main results

  * `flat_getElem`, `length_flat`, `bytes_of_words`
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

end Rv64mc.Proof.Merkle.HashLeafP
