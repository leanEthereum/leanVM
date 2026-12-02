/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

  **Pure Model lemmas of the field and multilinear proofs, on the faithful side** (review of F1, R1-7): copies of the
  legacy `Proof.Field.U128`, `Reverse`, `ClmulLow`, `EPow` and `Proof.Multilinear.PolyEval` lemmas the faithful
  proofs use, so that no legacy template (`Gen.Tmpl`) or executor (`Tactic.Sym`) enters the faithful cone. The legacy
  files are unchanged; this is the faithful copy.

  ## Main definitions

  * `bswap`, `swapBits`: `u64::reverse_bits` as the compiler lowers it; `hor`: Horner over the coefficients from `i`

  ## Main results

  * `lo128_xor`, `hi128_xor`, `lo128_shl1`, `hi128_shl1`, `lo128_join`, `hi128_join`
  * `reverse_net`, `classMask_0` to `classMask_3`
  * `ePowLoop_zero`, `ePowLoop_step`, `bit_ne`, `bit_eq`, `half_lt`, `half_zero`
  * `hor_step`, `hor_len`, `hor_zero`, `step_limbs`, `back_ptr`, `exit_iff`, `start_ptr`
-/

import Rv64mc.Spec.Field.Basic
import Rv64mc.Model.Multilinear
import Mathlib.Tactic.IntervalCases

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog LeanVM.Parameters Rv64mc.Spec.Field
open Rv64mc.Model (ePowLoop eSquare eMul)

/-! ## `u128` words -/

theorem lo128_xor (x y : BitVec 128) : lo128 (x ^^^ y) = lo128 x ^^^ lo128 y := by
  unfold lo128; ext i hi; simp

theorem hi128_xor (x y : BitVec 128) : hi128 (x ^^^ y) = hi128 x ^^^ hi128 y := by
  unfold hi128; ext i hi; simp

theorem lo128_shl1 (x : BitVec 128) : lo128 (x <<< 1) = lo128 x <<< 1 := by
  unfold lo128; ext i hi; simp [BitVec.getElem_shiftLeft]

theorem hi128_shl1 (x : BitVec 128) : hi128 (x <<< 1) = (hi128 x <<< 1) ||| (lo128 x >>> 63) := by
  unfold hi128 lo128; ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : i = 0
  · subst h; simp
  · simp [h, show ¬ i < 1 by omega, show 64 + i - 1 = 64 + (i - 1) by omega, show 64 + i < 128 by omega,
      show ¬ 63 + i < 64 by omega]

/-- The low word of `(h as u128) << 64 | l as u128`, as `Model.clmul` builds it. -/
theorem lo128_join (h l : BitVec 64) : lo128 (h.setWidth 128 <<< 64 ||| l.setWidth 128) = l := by
  unfold lo128; ext i hi; simp

/-- The high word of `(h as u128) << 64 | l as u128`. -/
theorem hi128_join (h l : BitVec 64) : hi128 (h.setWidth 128 <<< 64 ||| l.setWidth 128) = h := by
  unfold hi128; ext i hi
  simp [show 64 + i < 128 by omega, show i < 128 by omega, BitVec.getLsbD_eq_getElem hi]

/-! ## Bit reversal and `clmul_low`'s masks -/

/-- The byte swap, as the code computes it (the middle bytes through a 32-bit shift). -/
def bswap (x : BitVec 64) : BitVec 64 :=
  x <<< 56 ||| (x &&& 0xff00#64) <<< 40 ||| ((x &&& 0xff0000#64) <<< 24 |||
    (UnOp.sext .b4).eval ((UnOp.zext .b4).eval x >>> 24) <<< 32) |||
    (x >>> 8 &&& 0xff000000#64 ||| x >>> 24 &&& 0xff0000#64 ||| (x >>> 40 &&& 0xff00#64 ||| x >>> 56))

/-- A swap of the `k`-bit groups `m` selects. -/
def swapBits (k : Nat) (m x : BitVec 64) : BitVec 64 := x >>> k &&& m ||| (x &&& m) <<< k

/-- **The lowered `reverse_bits` reverses the bits.** -/
theorem reverse_net (x : BitVec 64) :
    swapBits 1 0x5555555555555555#64 (swapBits 2 0x3333333333333333#64
      (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap x))) = x.reverse := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  interval_cases i <;> simp [swapBits, bswap, UnOp.eval, Width.bits,
    BitVec.getElem_signExtend, BitVec.getElem_setWidth]

theorem classMask_0 : Model.classMask 0 = 0x1111111111111111#64 := by decide +kernel

theorem classMask_1 : Model.classMask 1 = 0x2222222222222222#64 := by decide +kernel

theorem classMask_2 : Model.classMask 2 = 0x4444444444444444#64 := by decide +kernel

theorem classMask_3 : Model.classMask 3 = 0x8888888888888888#64 := by decide +kernel

/-! ## `E::pow`'s loop -/

theorem ePowLoop_zero (b o : Model.Limbs) : ePowLoop b o 0#64 = o := by
  rw [ePowLoop]; exact ite_eq_left rfl

theorem ePowLoop_step (b o : Model.Limbs) {n : Word} (h : ¬ n = 0#64) :
    ePowLoop b o n = ePowLoop (eSquare b) (if n &&& 1#64 = 1#64 then eMul o b else o) (n >>> 1) := by
  rw [ePowLoop]; exact ite_eq_right h

theorem bit_ne {n : Word} (h : ¬ n &&& 1#64 = 0#64) : n &&& 1#64 = 1#64 := by
  have hl : (n &&& 1#64).toNat ≤ 1 := by rw [BitVec.toNat_and]; exact Nat.and_le_right
  have h' : (n &&& 1#64).toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]; omega

theorem bit_eq {n : Word} (h : n &&& 1#64 = 0#64) : ¬ n &&& 1#64 = 1#64 := by
  rw [h]; decide

theorem half_lt {N : Word} {k : Nat} (h : (N >>> 1).toNat < 2 ^ (k + 1)) : (N >>> 1 >>> 1).toNat < 2 ^ k := by
  have e : (N >>> 1 >>> 1).toNat = (N >>> 1).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
  rw [e]; rw [pow_succ] at h; omega

theorem half_zero {N : Word} (h : (N >>> 1).toNat < 2 ^ 0) : N >>> 1 = 0#64 :=
  BitVec.eq_of_toNat_eq (by simp only [pow_zero] at h; simp only [BitVec.toNat_ofNat]; omega)

/-! ## `poly_eval`'s Horner value and pointer -/

/-- Horner's value over the coefficients from `i` on: `acc` once the loop has passed them. -/
def hor (cs : List E) (pt : E) (i : Nat) : E := (cs.drop i).reverse.foldl (fun a c => a * pt + c) 0

theorem hor_step {cs : List E} {pt : E} {i : Nat} (hi : i < cs.length) :
    hor cs pt i = hor cs pt (i + 1) * pt + cs[i] := by
  rw [hor, List.drop_eq_getElem_cons hi, List.reverse_cons, List.foldl_append]; rfl

theorem hor_len (cs : List E) (pt : E) : hor cs pt cs.length = 0 := by simp [hor]

theorem hor_zero (cs : List E) (pt : E) : hor cs pt 0 = Model.polyEvalRust cs pt := by
  simp [hor, Model.polyEvalRust]

theorem step_limbs (a pt c : E) :
    Model.limbs (a * pt + c) = ((Model.eMul (Model.limbs a) (Model.limbs pt)).1 ^^^ (Model.limbs c).1,
      (Model.eMul (Model.limbs a) (Model.limbs pt)).2 ^^^ (Model.limbs c).2) := by
  rw [Model.eMul_eq, ← Model.eAdd_eq, Model.eAdd]

theorem back_ptr (q : Word) (i : Nat) :
    q + BitVec.ofNat 64 (16 * (i + 1)) + 0xfffffffffffffff8#64 = q + BitVec.ofNat 64 (16 * i) + 8#64 := by
  rw [show 16 * (i + 1) = 16 * i + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_assoc, show (BitVec.ofNat 64 16) + 0xfffffffffffffff8#64 = 8#64 by decide]

theorem exit_iff {q : Word} {i : Nat} (hi : 16 * i < 2 ^ 64) :
    q + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff8#64 = q + 0xfffffffffffffff8#64 ↔ i = 0 := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), ← BitVec.add_assoc]
  conv => lhs; rhs; rw [← BitVec.add_zero (q + 0xfffffffffffffff8#64)]
  rw [BitVec.add_right_inj, ← BitVec.toNat_inj]; simp; omega

theorem start_ptr {q : Word} {len : Nat} (h : 0 < len) (hl : 16 * len < 2 ^ 64) :
    q + 0xfffffffffffffff8#64 + BitVec.ofNat 64 len <<< 4 = q + BitVec.ofNat 64 (16 * (len - 1)) + 8#64 := by
  have h1 : BitVec.ofNat 64 len <<< 4 = BitVec.ofNat 64 (16 * (len - 1)) + 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add]; omega
  rw [h1, BitVec.add_comm _ 16#64, ← BitVec.add_assoc, BitVec.add_assoc q,
    show (0xfffffffffffffff8#64 : BitVec 64) + 16#64 = 8#64 by decide, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm 8#64]

end Rv64mc.ProofF.Shared

/-- info: 'Rv64mc.ProofF.Shared.reverse_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.reverse_net

/-- info: 'Rv64mc.ProofF.Shared.hi128_shl1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.hi128_shl1
