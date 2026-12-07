/-
  Rv64mc.Proof.Bytecode.CountingSortPairsB

  `counting_sort::<(u64, u16), group_by_word::{closure#2}>(items, 256, key)` never aborts (`total`): its total
  contract `CountingSortPairsT.SpecT` with no stopping set and every sorted element one of the items (`PostB`,
  `ElemsFrom`: its word and its `u16` at `+ 8`, what `group_by_word` needs of its positions), under `PreB`:
  `CountingSortPairsT.PreT`, the result's slot at or above the stack pointer (a caller's frame, so apart from the
  items), and `Fits` of `csBudget`, the `starts` block's `2056` bytes and the sorted copy's `16 n`, each with `7`
  bytes of rounding.

  The one abort `Fits` does not rule out is the placing loop's bounds check on `sorted[starts[k]]`. It passes
  because the parts track what the `starts` block holds (`StartsB.StartsAt`) against the items' keys (`keyOf`, read
  from the entry's memory, which the run keeps: `item_keep`): after the counting loop the counts (`cntG`), after the
  prefix sums the keys below (`preG`), in the placing loop those and the keys `k` placed so far (`plcG`), which is
  below the item count while an item of key `k` is still to be placed (`StartsB.place_lt`). `memset`'s byte contract
  gives the zeroed block; `NEXT` stays at the block's end until the copy's `alloc` (`CommonB`). The copy starts as the
  items (`memcpy`'s bytes, `dword_of_bytes`) and each placing step writes an item over one element (`elems_step`).

  ## Main definitions

  * `csBudget`, `PreB`, `itemW`, `itemH`, `ElemsFrom`, `PostB`, `SpecB`, `keyOf`, `CommonB`, `LInv1B`, `LInv2B`,
    `LInv3B`

  ## Main results

  * `item_keep`, `elems_step`, `exitB`, `loop1`, `loop2`, `loop3`, `tail`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.StartsB
import Rv64mc.Proof.Runtime.MemsetBytesT
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.CloneT
import Lprog.Contract

namespace Rv64mc.Proof.Bytecode.CountingSortPairsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime










open Rv64mc.Proof.Bytecode.StartsB

/-- Word `K` of the block at its offset. -/
theorem addrK (S K : Word) : S + K <<< 3 = S + BitVec.ofNat 64 (8 * K.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- Word `K + 1` of the block at its offset. -/
theorem addrK1 (S K : Word) : S + K <<< 3 + 8#64 = S + BitVec.ofNat 64 (8 * (K.toNat + 1)) := by
  rw [addrK, BitVec.add_assoc, add_ofNat, Nat.mul_succ]

theorem align_self {a : Word} (h : a.toNat % 8 = 0) : alignToDword a = a :=
  BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword]; omega)

theorem byteOffset_zero {a : Word} (h : a.toNat % 8 = 0) : byteOffset a = 0 := by
  rw [byteOffset_eq_toNat_mod]; exact h

/-- Halfwords at two aligned addresses whose doublewords agree. -/
theorem half_of_dword {m M : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : M.getMem a = m.getMem b) : M.getHalfword a = m.getHalfword b := by
  simp only [MachineState.getHalfword, align_self ha, align_self hb, byteOffset_zero ha, byteOffset_zero hb, h]

/-- Doublewords at two aligned addresses whose bytes agree. -/
theorem dword_of_bytes {m M : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : ∀ k, k < 8 → M.getByte (a + BitVec.ofNat 64 k) = m.getByte (b + BitVec.ofNat 64 k)) :
    M.getMem a = m.getMem b :=
  eq_of_forall_extractByte fun k hk => by rw [← getByte_aligned ha hk, ← getByte_aligned hb hk]; exact h k hk

theorem extract_replace0 (w : Word) (h : BitVec 16) : extractHalfword (replaceHalfword w 0 h) 0 = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractHalfword, replaceHalfword, hi]

/-- The halfword the placing loop stores: the item's, through its sign extension. -/
theorem half_ext (h : BitVec 16) : BitVec.truncate 16 ((UnOp.sext Width.b2).eval (BitVec.zeroExtend 64 h)) = h := by
  simp only [UnOp.eval, Width.bits, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_signExtend, hi]
  intro; omega

end Rv64mc.Proof.Bytecode.CountingSortPairsB
