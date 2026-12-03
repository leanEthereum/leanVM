/-
  Rv64mcFaithful.ProofF.Field.ScaledMul.Blocks

  **`Model.scaledMul` unrolled, and the indices the image forms.** The image's `Scaled::mul` is one straight line: for
  table `t` (window `w` of limb `t / 11`) it forms the index `64 t + (limb >>> 6 w) % 64` (as `limb &&& 63`,
  `limb <<< s >>> 58 + 64 t` or `limb >>> 60 + 64 t`, sign-extended from 32 bits), checks it against the length, and
  adds the entry's limbs. `scaledMul_unfold` writes the Model's fold as the sum of the 22 lookups (`look`); the `tn_*`
  lemmas give the code's index words as numbers, the `bnd_*` lemmas bound them below `1408`; `ld0`, `ld8`, `win0`,
  `win8`, `al0`, `al8` read an entry of a slice (`ESliceH`) at an index word `v`, through a frame that writes only the
  callee's stack.

  ## Main definitions

  * `look`

  ## Main results

  * `scaledMul_unfold`
  * `tn_low`, `tn_mid`, `tn_top`, `tn_low11`, `bnd_low`, `bnd_mid`, `bnd_top`, `bnd_low11`, `dead`
  * `ld0`, `ld8`, `win0`, `win8`, `al0`, `al8`
-/

import Rv64mcFaithful.ProofF.Field.ScaledMul.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice

namespace Rv64mc.ProofF.Field.ScaledMul

open RiscvZkvm.Rv64 Lprog LeanVM.Parameters Rv64mc.ProofF.Shared.Contracts

/-! ## The Model -/

/-- The lookup of table `t`, window `w` of `limb`. -/
def look (T : List Model.Limbs) (t : Nat) (limb : Word) (w : Nat) : Model.Limbs :=
  T.getD (t <<< 6 ||| (limb >>> (6 * w)).toNat % (1 <<< 6)) Model.eZero

/-- **`Scaled::mul`'s Model, unrolled**: the 22 lookups summed, the first limb's windows then the second's. -/
theorem scaledMul_unfold (T : List Model.Limbs) (x y : Word) :
    Model.scaledMul T (x, y) =
      Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd
      (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd
      (Model.eAdd (Model.eAdd (Model.eAdd (Model.eAdd Model.eZero
        (look T 0 x 0)) (look T 1 x 1)) (look T 2 x 2)) (look T 3 x 3)) (look T 4 x 4)) (look T 5 x 5))
        (look T 6 x 6)) (look T 7 x 7)) (look T 8 x 8)) (look T 9 x 9)) (look T 10 x 10))
        (look T 11 y 0)) (look T 12 y 1)) (look T 13 y 2)) (look T 14 y 3)) (look T 15 y 4)) (look T 16 y 5))
        (look T 17 y 6)) (look T 18 y 7)) (look T 19 y 8)) (look T 20 y 9)) (look T 21 y 10) := rfl

/-- A lookup's index as a sum. -/
theorem look_eq (T : List Model.Limbs) (t : Nat) (limb : Word) (w : Nat) :
    look T t limb w = T.getD (64 * t + (limb >>> (6 * w)).toNat % 64) Model.eZero := by
  have hn : (limb >>> (6 * w)).toNat % 64 < 2 ^ 6 := Nat.mod_lt _ (by omega)
  rw [look, show (1 <<< 6 : Nat) = 64 from rfl, ← Nat.shiftLeft_add_eq_or_of_lt hn, Nat.shiftLeft_eq]
  congr 1
  omega

/-! ## The index words -/

theorem shr_mask (x : Word) {s : Nat} (hs : s ≤ 58) : x <<< s >>> 58 = x >>> (58 - s) &&& 63#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h63 : (63#64).getLsbD i = decide (i < 6) := by
    interval_cases i <;> rfl
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, h63]
  by_cases h : i < 6
  · have e : 58 + i - s = 58 - s + i := by omega
    simp [e, h, show 58 + i < 64 by omega, show ¬ 58 + i < s by omega]
  · simp [h]
    omega

theorem toNat_and63 (x : Word) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem sext_small {v : Word} (h : v.toNat < 2 ^ 31) : (UnOp.sext Width.b4).eval v = v := by
  simp only [UnOp.eval, Width.bits]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp
    omega
  · simp [BitVec.msb_eq_decide]
    omega

theorem tn_add {u : Word} {c : Nat} (hu : u.toNat < 64) (hc : c ≤ 1344) :
    ((UnOp.sext Width.b4).eval (u + BitVec.ofNat 64 c)).toNat = c + u.toNat := by
  have h : (u + BitVec.ofNat 64 c).toNat = c + u.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [sext_small (by omega), h]

theorem tn_low (x : Word) : (x &&& 63#64).toNat = x.toNat % 64 := toNat_and63 x

theorem tn_mid (x : Word) (s c : Nat) (hs : s ≤ 58) (hc : c ≤ 1344) :
    ((UnOp.sext Width.b4).eval (x <<< s >>> 58 + BitVec.ofNat 64 c)).toNat = c + (x >>> (58 - s)).toNat % 64 := by
  have h := toNat_and63 (x >>> (58 - s))
  rw [tn_add (by rw [shr_mask x hs, h]; omega) hc, shr_mask x hs, h]

theorem tn_top (x : Word) (c : Nat) (hc : c ≤ 1344) :
    ((UnOp.sext Width.b4).eval (x >>> 60 + BitVec.ofNat 64 c)).toNat = c + (x >>> 60).toNat % 64 := by
  have h : (x >>> 60).toNat < 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := x.isLt
    omega
  rw [tn_add (by omega) hc]
  omega

theorem tn_low11 (x : Word) (c : Nat) (hc : c ≤ 1344) :
    ((UnOp.sext Width.b4).eval ((x &&& 63#64) + BitVec.ofNat 64 c)).toNat = c + x.toNat % 64 := by
  rw [tn_add (by rw [toNat_and63]; omega) hc, toNat_and63]

theorem bnd_low (x : Word) : (x &&& 63#64).toNat < 1408 := by
  rw [toNat_and63]; omega

theorem bnd_mid (x : Word) (s c : Nat) (hs : s ≤ 58) (hc : c ≤ 1344) :
    ((UnOp.sext Width.b4).eval (x <<< s >>> 58 + BitVec.ofNat 64 c)).toNat < 1408 := by
  rw [tn_mid x s c hs hc]; omega

theorem bnd_top (x : Word) (c : Nat) (hc : c ≤ 1344) :
    ((UnOp.sext Width.b4).eval (x >>> 60 + BitVec.ofNat 64 c)).toNat < 1408 := by
  rw [tn_top x c hc]; omega

theorem bnd_low11 (x : Word) (c : Nat) (hc : c ≤ 1344) :
    ((UnOp.sext Width.b4).eval ((x &&& 63#64) + BitVec.ofNat 64 c)).toNat < 1408 := by
  rw [tn_low11 x c hc]; omega

/-- **A bounds check that fails is dead**: the length is at least `1408`, the index below. -/
theorem dead {n : Nat} {v : Word} (hn : 1408 ≤ n) (hn' : n < 2 ^ 64) (h : BitVec.ofNat 64 n ≤ v)
    (hv : v.toNat < 1408) : False := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn'] at h
  omega

/-! ## An entry of the slice -/

variable {env : EnvH} {top ptr len : Word} {xs : List E} {m M : MachineState} {v : Word}

theorem shl4 (v : Word) :
    v <<< 4 = BitVec.ofNat 64 (16 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem win0 (h : ESliceH env top ptr len xs m) (hv : v.toNat < xs.length) : inWindow (ptr + v <<< 4) 8 = true := by
  simpa [shl4 v] using h.win hv 0 (by omega)

theorem win8 (h : ESliceH env top ptr len xs m) (hv : v.toNat < xs.length) :
    inWindow (ptr + v <<< 4 + 8#64) 8 = true := by
  rw [shl4 v]
  exact h.win hv 8 le_rfl

theorem al0 (h : ESliceH env top ptr len xs m) (hv : v.toNat < xs.length) : (ptr + v <<< 4).toNat % 8 = 0 := by
  simpa [shl4 v] using h.al hv 0 (by omega)

theorem al8 (h : ESliceH env top ptr len xs m) (hv : v.toNat < xs.length) :
    (ptr + v <<< 4 + 8#64).toNat % 8 = 0 := by
  rw [shl4 v]
  exact h.al hv 8 (by omega)

theorem ld0 (h : ESliceH env top ptr len xs m) (hv : v.toNat < xs.length)
    (hF : FrameW (fun a => StackW env top (fun _ => False) a) m M) :
    M.getMem (ptr + v <<< 4) = ((xs.map Model.limbs).getD v.toNat Model.eZero).1 := by
  rw [shl4 v, (h.load hF hv).1]
  simp [List.getD_eq_getElem?_getD, hv]

theorem ld8 (h : ESliceH env top ptr len xs m) (hv : v.toNat < xs.length)
    (hF : FrameW (fun a => StackW env top (fun _ => False) a) m M) :
    M.getMem (ptr + v <<< 4 + 8#64) = ((xs.map Model.limbs).getD v.toNat Model.eZero).2 := by
  rw [shl4 v, (h.load hF hv).2]
  simp [List.getD_eq_getElem?_getD, hv]

end Rv64mc.ProofF.Field.ScaledMul
