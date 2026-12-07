/-
  Rv64mc.Proof.Runtime.CopyT

  What the total proofs of `compiler_builtins`' `memcpy` and `memmove` share: memory as bytes (`bat`), a store or load
  of any width as the bytes it writes or reads (`bat_storeMem`, `extractByte_loadVal`), the reassembly of a doubleword
  from two (`extractByte_shr_or_shl`), and the copy's invariant (`Inv`): the bytes copied so far, every other byte
  apart from the stack below `top` kept, and the memory frame, with its lemmas for a byte, a doubleword and a store
  into the stack slot (`Inv.byte`, `Inv.word`, `Inv.slot`, `slot_copy`).

  ## Main definitions

  * `bat`, `Inv`

  ## Main results

  * `bat_storeMem`, `extractByte_loadVal`, `extractByte_load`, `extractByte_shr_or_shl`, `shamt`, `or_eq_add`
  * `Inv.start`, `Inv.byte`, `Inv.word`, `Inv.slot`, `Inv.src`, `slot_copy`, `slot_copy_from`
-/

import Rv64mc.Tactic.StepsT
import RiscvZkvm.Rv64.Logic.MemRegionWriteWide
import Rv64mc.Spec.Runtime.Mem
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Core.ReprBytes

namespace Rv64mc.Proof.Runtime.CopyT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.Spec.Runtime


/-- The byte at address `x`, a number. -/
abbrev bat (M : MachineState) (x : Nat) : BitVec 8 := M.getByte (BitVec.ofNat 64 x)

theorem toNat_align_ofNat {b : Nat} (hb : b < 2 ^ 64) : (alignToDword (BitVec.ofNat 64 b)).toNat = b - b % 8 := by
  rw [toNat_alignToDword, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem byteOffset_ofNat {b : Nat} (hb : b < 2 ^ 64) : byteOffset (BitVec.ofNat 64 b) = b % 8 := by
  rw [byteOffset_eq_toNat_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem getByte_setMem' (M : MachineState) (a v y : Word) :
    (M.setMem a v).getByte y = if alignToDword y = a then extractByte v (byteOffset y) else M.getByte y := by
  unfold MachineState.getByte
  split
  · subst_vars; rw [MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne ‹_›]

theorem align_eq_iff {b : Nat} (hb : b < 2 ^ 64) (x : Word) :
    alignToDword (BitVec.ofNat 64 b) = alignToDword x ↔ b / 8 = x.toNat / 8 := by
  rw [← BitVec.toNat_inj, toNat_align_ofNat hb, toNat_alignToDword]; omega

theorem extractByte_trunc8 (v : Word) : v.truncate 8 = extractByte v 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [extractByte]
theorem extractByte_trunc16_0 (v : Word) : (v.truncate 16).truncate 8 = extractByte v 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [extractByte]
theorem extractByte_trunc16_1 (v : Word) : ((v.truncate 16) >>> 8).truncate 8 = extractByte v 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [extractByte, show 8 + i < 16 by omega]
theorem extractByte_trunc32 (v : Word) (k : Nat) (hk : k < 4) :
    ((v.truncate 32) >>> (8 * k)).truncate 8 = extractByte v k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : k * 8 + i < 32 := by omega
  simp [extractByte, this, Nat.mul_comm]

/-- A byte in the doubleword at `x`'s aligned address. -/
theorem getByte_same_dword {M : MachineState} {x : Word} {b : Nat} (hb : b < 2 ^ 64) (hA : b / 8 = x.toNat / 8) :
    M.getByte (BitVec.ofNat 64 b) = extractByte (M.getMem (alignToDword x)) (b % 8) := by
  rw [MachineState.getByte, (align_eq_iff hb x).2 hA, byteOffset_ofNat hb]

/-- **A store's bytes**: a store of width `w` at `x`, aligned for its width, writes `v`'s low bytes at
    `[x, x + w)` and keeps every other byte. -/
theorem bat_storeMem {w : Width} {M : MachineState} {x v : Word} {b : Nat} (hx : x.toNat % w.bytes = 0)
    (hb : b < 2 ^ 64) : bat (storeMem w M x v) b =
      if x.toNat ≤ b ∧ b < x.toNat + w.bytes then extractByte v (b - x.toNat) else bat M b := by
  have hxl := x.isLt
  have hal := align_eq_iff hb x
  have hbo := byteOffset_ofNat hb
  have hw1 : Width.b1.bytes = 1 := rfl
  have hw2 : Width.b2.bytes = 2 := rfl
  have hw4 : Width.b4.bytes = 4 := rfl
  have hw8 : Width.b8.bytes = 8 := rfl
  cases w <;> simp only [hw1, hw2, hw4, hw8] at hx <;> unfold bat storeMem <;> dsimp only
  · rw [MachineState.setByte, getByte_setMem', hbo, byteOffset_eq_toNat_mod]
    by_cases hA : b / 8 = x.toNat / 8
    · rw [ite_eq_left (hal.2 hA)]
      by_cases hE : b % 8 = x.toNat % 8
      · have := extractByte_replaceByte_same (M.getMem (alignToDword x)) ⟨x.toNat % 8, by omega⟩ (v.truncate 8)
        simp only at this
        rw [hE, this, ite_eq_left (by omega), extractByte_trunc8, show b - x.toNat = 0 by omega]
      · rw [extractByte_replaceByte_diff _ _ (by omega) (by omega) hE, ite_eq_right (by omega),
          getByte_same_dword hb hA]
    · rw [ite_eq_right (mt hal.1 hA), ite_eq_right (by omega)]
  · rw [MachineState.setHalfword, getByte_setMem', hbo, byteOffset_eq_toNat_mod]
    by_cases hA : b / 8 = x.toNat / 8
    · rw [ite_eq_left (hal.2 hA), extractByte_replaceHalfword _ _ (by omega) (by omega)]
      by_cases h0 : b % 8 = 2 * (x.toNat % 8 / 2)
      · rw [ite_eq_left h0, ite_eq_left (by omega), extractByte_trunc16_0, show b - x.toNat = 0 by omega]
      by_cases h1 : b % 8 = 2 * (x.toNat % 8 / 2) + 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left (by omega), extractByte_trunc16_1,
          show b - x.toNat = 1 by omega]
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega), getByte_same_dword hb hA]
    · rw [ite_eq_right (mt hal.1 hA), ite_eq_right (by omega)]
  · rw [MachineState.setWord32, getByte_setMem', hbo, byteOffset_eq_toNat_mod]
    by_cases hA : b / 8 = x.toNat / 8
    · rw [ite_eq_left (hal.2 hA), extractByte_replaceWord32 _ _ (by omega) (by omega)]
      have e := fun k (hk : k < 4) => extractByte_trunc32 v k hk
      by_cases h0 : b % 8 = 4 * (x.toNat % 8 / 4)
      · rw [ite_eq_left h0, ite_eq_left (by omega), show b - x.toNat = 0 by omega]; simpa using e 0 (by omega)
      by_cases h1 : b % 8 = 4 * (x.toNat % 8 / 4) + 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left (by omega), show b - x.toNat = 1 by omega]
        exact e 1 (by omega)
      by_cases h2 : b % 8 = 4 * (x.toNat % 8 / 4) + 2
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega), show b - x.toNat = 2 by omega]
        exact e 2 (by omega)
      by_cases h3 : b % 8 = 4 * (x.toNat % 8 / 4) + 3
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left (by omega),
          show b - x.toNat = 3 by omega]
        exact e 3 (by omega)
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (by omega),
        getByte_same_dword hb hA]
    · rw [ite_eq_right (mt hal.1 hA), ite_eq_right (by omega)]
  · have hx' : alignToDword x = x := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword]; omega
    rw [getByte_setMem', hbo]
    by_cases hA : b / 8 = x.toNat / 8
    · rw [ite_eq_left ((hal.2 hA).trans hx'), ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (fun h => hA (hal.1 (h.trans hx'.symm))), ite_eq_right (by omega)]

theorem ofNat_toNat' (x : Word) : BitVec.ofNat 64 x.toNat = x := by simp

/-- **A load's bytes**: a load of width `w` at `x`, aligned for its width, reads byte `t` from `x + t`. -/
theorem extractByte_loadVal {w : Width} {M : MachineState} {x : Word} {t : Nat} (hx : x.toNat % w.bytes = 0)
    (ht : t < w.bytes) : extractByte (loadVal w M x) t = bat M (x.toNat + t) := by
  have hxl := x.isLt
  have hw1 : Width.b1.bytes = 1 := rfl
  have hw2 : Width.b2.bytes = 2 := rfl
  have hw4 : Width.b4.bytes = 4 := rfl
  have hw8 : Width.b8.bytes = 8 := rfl
  have hb : x.toNat + t < 2 ^ 64 := by cases w <;> simp only [hw1, hw2, hw4, hw8] at hx ht <;> omega
  have hA : (x.toNat + t) / 8 = x.toNat / 8 := by cases w <;> simp only [hw1, hw2, hw4, hw8] at hx ht <;> omega
  unfold bat
  rw [getByte_same_dword hb hA]
  have hx' : alignToDword x = x ∨ x.toNat % 8 ≠ 0 := by
    by_cases h : x.toNat % 8 = 0
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword]; omega))
    · exact .inr h
  cases w <;> simp only [hw1, hw2, hw4, hw8] at hx ht <;> unfold loadVal <;> dsimp only <;>
    rw [show (x.toNat + t) % 8 = x.toNat % 8 + t by omega] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [show t = 0 by omega]
    simp [MachineState.getByte, extractByte, byteOffset_eq_toNat_mod, hi]
  · simp [MachineState.getHalfword, extractByte, extractHalfword, byteOffset_eq_toNat_mod, hi,
      show t * 8 + i < 64 by omega, show t * 8 + i < 16 by omega]
    congr 1; omega
  · simp [MachineState.getWord32, extractByte, extractWord32, byteOffset_eq_toNat_mod, hi,
      show t * 8 + i < 64 by omega, show t * 8 + i < 32 by omega]
    congr 1; omega
  · rw [hx'.resolve_right (by omega), show x.toNat % 8 + t = t by omega]

/-- `extractByte_loadVal` of an aligned doubleword. -/
theorem extractByte_getMem {M : MachineState} {x : Word} {t : Nat} (hx : x.toNat % 8 = 0) (ht : t < 8) :
    extractByte (M.getMem x) t = bat M (x.toNat + t) :=
  extractByte_loadVal (w := .b8) hx ht

/-- A sign extension keeps the bytes of the width it extends from. -/
theorem extractByte_sext {w : Width} {v : Word} {t : Nat} (ht : t < w.bytes) :
    extractByte ((UnOp.sext w).eval v) t = extractByte v t := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  cases w <;> simp [Width.bytes] at ht <;>
    simp [UnOp.eval, Width.bits, extractByte, hi, show t * 8 + i < 64 by omega, BitVec.getElem_signExtend] <;>
    omega

/-- **Two doublewords reassembled**: the bytes from `o` on of `p`, then the first `o` of `c`. -/
theorem extractByte_shr_or_shl (p c : Word) (o t : Nat) (ho : 0 < o) (ho8 : o < 8) (ht : t < 8) :
    extractByte ((p >>> (8 * o)) ||| (c <<< (64 - 8 * o))) t =
      if t + o < 8 then extractByte p (t + o) else extractByte c (t + o - 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  · have h1 : t * 8 + i < 64 - 8 * o := by omega
    simp [extractByte, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hi, h1]
    congr 1; omega
  · have h1 : 64 ≤ 8 * o + (t * 8 + i) := by omega
    have h2 : ¬ t * 8 + i < 64 - 8 * o := by omega
    have h3 : t * 8 + i < 64 := by omega
    simp [extractByte, BitVec.getLsbD_ushiftRight, hi, h2, h3, BitVec.getLsbD_of_ge p _ h1]
    congr 1; omega

/-! ## Stores as doubleword stores -/

/-- A store of any width, aligned for it, is a doubleword store at its aligned address. -/
theorem storeMem_eq_setMem (w : Width) (M : MachineState) {x : Word} (v : Word) (hx : x.toNat % w.bytes = 0) :
    ∃ v', storeMem w M x v = M.setMem (alignToDword x) v' := by
  cases w
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · refine ⟨v, ?_⟩
    have : alignToDword x = x := BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword]; simp [Width.bytes] at hx; omega)
    simp only [storeMem, this]

variable {env : Env}

/-! ## The copy's invariant -/

/-- The shift amounts of a reassembly by `o` bytes, as the code masks them. -/
theorem shamt {x : Word} {o : Nat} (hx : x.toNat = 8 * o) (h1 : 0 < o) (h8 : o < 8) :
    (x &&& 63#64).toNat = 8 * o ∧ (0#64 - x &&& 56#64 &&& 63#64).toNat = 64 - 8 * o := by
  have : x = BitVec.ofNat 64 (8 * o) := by
    apply BitVec.eq_of_toNat_eq; rw [hx, BitVec.toNat_ofNat]; omega
  subst this
  rcases (by omega : o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6 ∨ o = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- An or into the low bits of an 8-byte aligned address is an addition. -/
theorem or_eq_add {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat < 8) : a ||| b = a + b := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_imp]
  intro h1
  by_cases hi3 : i < 3
  · have := Nat.testBit_mod_two_pow a.toNat 3 i
    rw [show 2 ^ 3 = 8 from rfl, ha] at this
    simp [BitVec.getLsbD, hi3] at this h1
    exact absurd h1 (by simp [← this])
  · simp only [BitVec.getLsbD]
    exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hb
      ((Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 3 ≤ i)).trans_eq' rfl))

/-- An and with a mask of the low three bits reads only `x`'s low three bits. -/
theorem and_low {x c : Word} {o : Nat} (h : x.toNat % 8 = o) (hc : c &&& 7#64 = c) :
    x &&& c = BitVec.ofNat 64 o &&& c := by
  have h7 : x &&& 7#64 = BitVec.ofNat 64 o := by
    apply BitVec.eq_of_toNat_eq
    rw [Proof.Runtime.Alloc.and7, BitVec.toNat_ofNat]; omega
  calc x &&& c = x &&& (7#64 &&& c) := by rw [BitVec.and_comm 7#64, hc]
    _ = BitVec.ofNat 64 o &&& c := by rw [← BitVec.and_assoc, h7]

/-- A load of width `w`, sign-extended or not, reads byte `u` of it from `x + u`. -/
theorem extractByte_load {w : Width} {M : MachineState} {x : Word} {u : Nat} (sg : Bool)
    (hx : x.toNat % w.bytes = 0) (hu : u < w.bytes) :
    extractByte (if sg then (UnOp.sext w).eval (loadVal w M x) else loadVal w M x) u = bat M (x.toNat + u) := by
  cases sg
  · exact extractByte_loadVal hx hu
  · simp only [↓reduceIte]; rw [extractByte_sext hu]; exact extractByte_loadVal hx hu

theorem and1_zero (x : Word) : x &&& 1#64 = 0#64 ↔ x.toNat % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem and2_zero (x : Word) : x &&& 2#64 = 0#64 ↔ x.toNat % 4 < 2 := by
  rw [and_low rfl (by decide), show x.toNat % 4 = x.toNat % 8 % 4 by omega]
  have hl : x.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x.toNat % 8 = k at hl ⊢
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem toNat_shl3 {x : Word} (h : x.toNat < 8) : (x <<< 3).toNat = 8 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem and4_zero (x : Word) : x &&& 4#64 = 0#64 ↔ x.toNat % 8 < 4 := by
  rw [and_low rfl (by decide)]
  have hl : x.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x.toNat % 8 = k at hl ⊢
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `y` rounded down to a multiple of 8, as the code computes it. -/
theorem toNat_and_not7 (y : Word) : (y &&& 18446744073709551608#64).toNat = y.toNat - y.toNat % 8 := by
  rw [show (18446744073709551608#64 : Word) = ~~~7#64 by decide]
  exact toNat_alignToDword y

/-- The bytes from `x` to the next multiple of 8, as the code computes them. -/
theorem toNat_neg_and7 (x : Word) : (0#64 - x &&& 7#64).toNat = (8 - x.toNat % 8) % 8 := by
  rw [Proof.Runtime.Alloc.and7, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod, Nat.add_zero]
  omega
