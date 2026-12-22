module

public import ProverAsm.Mle.Loop
public import ProverAsm.Field.Reduce
public import ProverAsm.FieldE.Equiv
public import Common.FieldLaws
import Mathlib.Tactic.Ring

/-!
# The powers of `g`

Rust-shaped models of `F64::mul_by_g`, `F64::square`, `F64::pow`, `g_pow` and `g_powers`
(`crates/prover/primitives/src/field/gf2_64.rs` and `field/mod.rs`), each proved equal to `K`'s
arithmetic of the specification (`Spec/Field.lean`): `mul_by_g` is the product by `g = x`
(`mulByG_eq`), `F64 * F64` the product (`mulK_eq`, `x86_64::mul` with `reduceClmul`), `pow` the
power (`powF64_eq`), and `g_powers(n)` the table of `g^i`, the
specification's `addressOfIndex` (`gPowers_eq`).

`g_powers` fills its chunks of `2^12` by the pool, modeled as a sequential loop over the chunks:
the chunks write disjoint ranges, and each seeds its first power by `g_pow` and steps by `mul_by_g`.

`square` is `reduce(square_wide(a))`; on the pinned tier `square_wide` is `x86_64::spread` (`pdep`),
the field library's model `FieldE.spread`, the carry-less square (`FieldE.spread_eq_clmul`).
-/

namespace ProverAsm.Mle

open LeanVM.Parameters Polynomial BinaryField ProverAsm.Field

@[expose] public section

/-! ## `mul_by_g` -/

/-- `F64::mul_by_g`: `(self << 1) ^ (R64 * (self >> 63))`, `R64 = 0x1B`. -/
def mulByG (a : K) : K := ⟨(a.lane <<< 1) ^^^ ((0x1B : UInt64) * (a.lane >>> 63))⟩

/-- The product by `x` of a 64-bit word is its shift into the wide word. -/
theorem clmul_two (a : BitVec 64) : BitVec.clmul a 2#64 = a.setWidth 128 <<< 1 := by
  apply eq_of_toPoly_eq
  have h2 : (2#64 : BitVec 64) = 1 <<< 1 := by decide
  rw [toPoly_clmul, h2, toPoly_one_shiftLeft 1 (by norm_num),
    toPoly_shiftLeft_no_overflow (d := 64) _ (by simp [BitVec.toNat_setWidth]; omega) (by norm_num),
    toPoly_setWidth _ _ (by norm_num)]

private theorem reduceHalves_zero (lo : BitVec 64) : reduceHalves lo 0#64 = lo := by
  simp [reduceHalves]

private theorem reduceHalves_one (lo : BitVec 64) : reduceHalves lo 1#64 = lo ^^^ 0x1B#64 := by
  simp only [reduceHalves]
  rw [show (1#64 >>> 63 ^^^ 1#64 >>> 61 ^^^ 1#64 >>> 60) = 0#64 by decide, BitVec.xor_zero,
    BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_assoc]
  congr 1

/-- The low word of the shifted wide word. -/
private theorem low_shift (a : BitVec 64) : (a.setWidth 128 <<< 1).setWidth 64 = a <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases h0 : k = 0
  · subst h0; simp
  · simp [hk, h0]

/-- The high word of the shifted wide word. -/
private theorem high_shift (a : BitVec 64) :
    ((a.setWidth 128 <<< 1) >>> 64).setWidth 64 = a >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases h0 : k = 0
  · subst h0; simp
  · have h63 : a.getLsbD (63 + k) = false := BitVec.getLsbD_of_ge a _ (by omega)
    simp [h63]

/-- **`mul_by_g` is the product by `g`.** -/
theorem mulByG_eq (a : K) : mulByG a = a * g := by
  apply K.ext
  simp only [K.toBitVec]
  rw [← reduce_clmul, show g.lane.toBitVec = 2#64 from rfl, clmul_two, reduce, low_shift,
    high_shift]
  have hc : a.lane.toBitVec >>> 63 = 0#64 ∨ a.lane.toBitVec >>> 63 = 1#64 := by
    have h : (a.lane.toBitVec >>> 63).toNat < 2 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := a.lane.toBitVec.isLt
      omega
    rcases (show (a.lane.toBitVec >>> 63).toNat = 0 ∨ (a.lane.toBitVec >>> 63).toNat = 1 by
      omega) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by simp [h]))
  have hm : (mulByG a).lane.toBitVec =
      a.lane.toBitVec <<< 1 ^^^ 0x1B#64 * (a.lane.toBitVec >>> 63) := rfl
  rw [hm]
  rcases hc with h | h <;> rw [h]
  · rw [reduceHalves_zero, BitVec.mul_zero, BitVec.xor_zero]
  · rw [reduceHalves_one, BitVec.mul_one]

/-! ## `square` and `pow` -/

/-- `F64::square`: `reduce(square_wide(self))`, `square_wide` being `x86_64::spread`. -/
def squareF64 (a : K) : K := ⟨UInt64.ofBitVec (reduce (FieldE.spread a.lane.toBitVec))⟩

theorem squareF64_eq (a : K) : squareF64 a = a * a := by
  apply K.ext
  simp only [K.toBitVec, squareF64, FieldE.spread_eq_clmul, reduce_clmul]

/-- `F64 * F64` (`impl Mul`) on the pinned tier: `x86_64::mul`, one carry-less product and the
reduction `reduceClmul`. -/
def mulK (a b : K) : K := ⟨UInt64.ofBitVec (reduceClmul (BitVec.clmul a.lane.toBitVec b.lane.toBitVec))⟩

/-- **`F64`'s product is `K`'s.** -/
theorem mulK_eq (a b : K) : mulK a b = a * b := by
  apply K.ext
  simp only [K.toBitVec, mulK, reduceClmul_clmul]

/-- `F64::pow`'s loop: while `e > 0`, multiply `result` by `base` if `e` is odd, square `base`
and halve `e`. `fuel` bounds the steps: `128` cover a `u128` exponent. -/
def powLoop : Nat → K → K → Nat → K
  | 0, result, _, _ => result
  | fuel + 1, result, base, e =>
    if e = 0 then result
    else powLoop fuel (if e % 2 = 1 then mulK result base else result) (squareF64 base) (e / 2)

/-- `F64::pow(self, e)`, `e` a `u128`. -/
def powF64 (a : K) (e : Nat) : K := powLoop 128 1 a e

theorem powLoop_eq : ∀ (fuel : Nat) (result base : K) (e : Nat), e < 2 ^ fuel →
    powLoop fuel result base e = result * base ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro result base e he
    rw [pow_zero] at he
    obtain rfl : e = 0 := by omega
    rw [powLoop, pow_zero, mul_one]
  | succ fuel ih =>
    intro result base e he
    rw [powLoop]
    by_cases h0 : e = 0
    · rw [ite_eq_left h0, h0, pow_zero, mul_one]
    rw [ite_eq_right h0, ih _ _ _ (by rw [pow_succ] at he; omega), squareF64_eq, mulK_eq]
    obtain ⟨k, rfl | rfl⟩ : ∃ k, e = 2 * k ∨ e = 2 * k + 1 := ⟨e / 2, by omega⟩
    · rw [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ite_eq_right (by omega)]
      ring
    · rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, ite_eq_left rfl]
      ring

/-- **`F64::pow` is the power**, for a `u128` exponent. -/
theorem powF64_eq (a : K) {e : Nat} (he : e < 2 ^ 128) : powF64 a e = a ^ e := by
  rw [powF64, powLoop_eq 128 1 a e he, one_mul]

/-! ## `g_pow` and `g_powers` -/

/-- `g_pow(i)`: `F64::G.pow(i as u128)`. -/
def gPow (i : Nat) : K := powF64 g i

theorem gPow_eq {i : Nat} (hi : i < 2 ^ 128) : gPow i = g ^ i := powF64_eq g hi

/-- `mul_by_g` steps one power of `g` to the next: the hypothesis of the pool's determinism schema
on `g_powers` (`ProverAsm.Runtime.GPowers`). -/
theorem mulByG_gPow {k : Nat} (hk : k + 1 < 2 ^ 128) : mulByG (gPow k) = gPow (k + 1) := by
  rw [mulByG_eq, gPow_eq (by omega), gPow_eq hk, pow_succ]

/-- `CHUNK` of `g_powers`. -/
def gPowersChunk : Nat := 2 ^ 12

/-- The slots of one chunk of `g_powers`, from `base`: `slot.write(acc); acc = acc.mul_by_g()`. -/
def gPowersSlots (base len : Nat) (acc : K) (out : Buf K) : Buf K × K :=
  forRange len (fun k st ↦ (Function.update st.1 (base + k) st.2, mulByG st.2)) (out, acc)

/-- `g_powers(n)`'s fill, its chunks as a sequential loop: chunk `ci` seeds `acc = g_pow(ci·CHUNK)`
and fills its slots. -/
def gPowersFill (n : Nat) (out : Buf K) : Buf K :=
  forRange ((n + gPowersChunk - 1) / gPowersChunk)
    (fun ci out ↦ (gPowersSlots (ci * gPowersChunk) (min gPowersChunk (n - ci * gPowersChunk))
      (gPow (ci * gPowersChunk)) out).1) out

/-- `g_powers(n)`: `filled_vec(n, ..)` of the fill. -/
def gPowers (n : Nat) : Array K := Array.ofFn (n := n) fun i ↦ gPowersFill n (fun _ ↦ 0) i

private theorem gPowersSlots_eq (base : Nat) (acc : K) (out : Buf K) : ∀ len,
    gPowersSlots base len acc out =
      (fun x ↦ if base ≤ x ∧ x < base + len then acc * g ^ (x - base) else out x, acc * g ^ len) := by
  intro len
  induction len with
  | zero =>
    refine Prod.ext ?_ (by simp [gPowersSlots])
    funext x
    simp only [gPowersSlots, forRange_zero]
    split_ifs <;> first | omega | rfl
  | succ len ih =>
    have hs : gPowersSlots base (len + 1) acc out =
        (Function.update (gPowersSlots base len acc out).1 (base + len)
          (gPowersSlots base len acc out).2, mulByG (gPowersSlots base len acc out).2) :=
      forRange_succ _ _ _
    rw [hs, ih, mulByG_eq]
    refine Prod.ext ?_ (by simp only [pow_succ, mul_assoc])
    funext x
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl | (subst_vars; simp)

/-- **`g_powers(n)` is the table of `g^i`**, the specification's `addressOfIndex i`. -/
theorem gPowers_eq {n : Nat} (hn : n ≤ 2 ^ 64) {i : Nat} (hi : i < n) :
    (gPowers n)[i]'(by simp [gPowers, hi]) = addressOfIndex i := by
  simp only [gPowers, Array.getElem_ofFn]
  show gPowersFill n (fun _ ↦ 0) i = g ^ i
  have hval := forRange_value_div
    (fun ci out ↦ (gPowersSlots (ci * gPowersChunk) (min gPowersChunk (n - ci * gPowersChunk))
      (gPow (ci * gPowersChunk)) out).1) 0 gPowersChunk
    (fun ci ↦ min gPowersChunk (n - ci * gPowersChunk)) (fun ci o ↦ g ^ (ci * gPowersChunk + o))
    (fun _ ↦ min_le_left _ _)
    (fun ci b x hx ↦ by
      rw [gPowersSlots_eq]
      dsimp only
      split_ifs <;> first | omega | rfl)
    (fun ci b o ho ↦ by
      rw [gPowersSlots_eq]
      dsimp only
      rw [gPow_eq (by simp only [gPowersChunk] at ho ⊢; omega)]
      split_ifs
      · rw [← pow_add]; congr 1; omega
      · omega)
    (fun _ ↦ 0) ((n + gPowersChunk - 1) / gPowersChunk) i (Nat.zero_le _)
    (by simp only [gPowersChunk]; omega) (by simp only [gPowersChunk]; omega)
  rw [gPowersFill, hval, Nat.sub_zero, Nat.div_add_mod']

end

end ProverAsm.Mle
