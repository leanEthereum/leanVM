/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Model

  `Model.subspaceRootsRust` as `subspace_roots`' loops compute it: the fill loop's words one more (`fill_succ`, each
  `1 << (i & 63)` the word of `kShl i`: `kShl_bits`), one pass of the loop once the layer is rewritten (`loop_succ`),
  the layer rewritten one word at a time (`inner_set`), the last root's word (`last_word`), and a buffer's first word
  and its rest (`words_head`, `words_tail`).

  ## Main results

  * `kShl_bits`, `fill_succ`, `loop_succ`, `inner_set`, `last_word`, `words_head`, `words_tail`
-/

import Rv64mc.Proof.Whir.SubspaceAtW.Model
import Rv64mc.Proof.Whir.NovelBasisW.Model

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceAtW (step)

/-- **The word the fill loop stores**: `1 << (i & 63)` is `kShl i`'s. -/
theorem kShl_bits (x : Word) : 1#64 <<< (x &&& 63#64).toNat = (Model.kShl x.toNat).toBitVec := by
  have h : (x &&& 63#64).toNat = x.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [h, Model.kShl, BF64.toBitVec_ofBitVec]

/-- The fill loop's words, one more. -/
theorem fill_succ (i : Nat) :
    kWords ((List.range' 1 i).map Model.kShl) ++ [(Model.kShl (i + 1)).toBitVec] =
      kWords ((List.range' 1 (i + 1)).map Model.kShl) := by
  rw [List.range'_concat]
  simp [kWords, Nat.add_comm]

/-- **One pass of the loop**: the layer rewritten by the last root, its first word pushed on the roots. -/
theorem loop_succ (k : Nat) (rs ly : List K) (f : K) (rest : List K)
    (h : ly.map (step (rs.getLastD 0)) = f :: rest) :
    Model.subspaceRootsLoop (k + 1) rs ly = Model.subspaceRootsLoop k (rs ++ [f]) rest := by
  have h' : (ly.map fun value => Model.kSquareK value + rs.getLastD 0 * value) = f :: rest := h
  simp only [Model.subspaceRootsLoop, h']

/-- **The layer rewritten one word further**: word `t` replaced by its image. -/
theorem inner_set (f : K → K) (ly : List K) (t : Nat) (ht : t < ly.length) :
    (kWords ((ly.take t).map f ++ ly.drop t)).set t (f ly[t]).toBitVec =
      kWords ((ly.take (t + 1)).map f ++ ly.drop (t + 1)) := by
  rw [List.drop_eq_getElem_cons ht, List.take_add_one, List.getElem?_eq_getElem ht]
  have hl : ((ly.take t).map f).length = t := by simp; omega
  simp only [kWords, List.map_append, List.map_cons, Option.toList_some, List.map_nil, List.append_assoc,
    List.singleton_append]
  rw [List.set_append_right _ _ (by simp), List.length_map, hl, Nat.sub_self, List.set_cons_zero]

/-- The words of the layer rewritten, word `t` read. -/
theorem inner_get (f : K → K) (ly : List K) (t : Nat) (ht : t < ly.length) :
    (kWords ((ly.take t).map f ++ ly.drop t))[t]'(by simp [kWords]; omega) = ly[t].toBitVec := by
  have hm : min t ly.length = t := by omega
  simp only [kWords, List.map_append]
  rw [List.getElem_append_right (by simp)]
  simp [hm]

/-- The words of the layer rewritten in full. -/
theorem inner_all (f : K → K) (ly : List K) :
    kWords ((ly.take ly.length).map f ++ ly.drop ly.length) = kWords (ly.map f) := by
  simp

/-- **The last root's word**, at index `length - 1`. -/
theorem last_word (rs : List K) (h : 0 < rs.length) :
    (kWords rs)[rs.length - 1]'(by simp [kWords]; omega) = (rs.getLastD 0).toBitVec := by
  have hne : rs ≠ [] := List.ne_nil_of_length_pos h
  simp [kWords, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]

/-- A buffer's first word. -/
theorem words_head {m : MachineState} {a x : Word} {ws : List Word} (h : WordsAt m a (x :: ws)) : m.getMem a = x := by
  have := h.2 0 (by simp)
  simpa using this

/-- **A buffer's rest**, one word on. -/
theorem words_tail {m : MachineState} {a x : Word} {ws : List Word} (h : WordsAt m a (x :: ws)) :
    WordsAt m (a + 8#64) ws := by
  have h1 := h.1
  simp only [List.length_cons] at h1
  refine ⟨by rw [toNat_add_ofNat (by omega)]; omega, fun k hk => ?_⟩
  have := h.2 (k + 1) (by simp; omega)
  rw [List.getElem_cons_succ] at this
  rw [← this, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Rv64mc.Proof.Whir.SubspaceRootsW
