/-
  LeanVM.Parameters.MulN

  The product of `K` on its words in `ℕ`, for the kernel.
-/

module

public import LeanVM.Parameters.Field

/-!
# Products of `K` on words in `ℕ`

The kernel evaluates a product of `K` bit by bit, through `BitVec` and a well-founded fold.
`mulN` is the product on the words of `K` as `ℕ`, by the loop of `BF64.mulShift`
(`Functional.Fast.FieldWords`) on `ℕ` operations the kernel evaluates natively (`ofBits_mulN`): `mulShiftN`,
and for the kernel `mulShiftK`, the same loop by the recursor on the native operations themselves
(`mulShiftK_eq`). -/

namespace LeanVM.Parameters

@[expose] public section

/-- `2^64`. -/
def w64 : ℕ := 18446744073709551616

/-- `BF64.tailLow` on a word in `ℕ`. -/
def tailLowN (h : ℕ) : ℕ := h ^^^ (h <<< 1) % w64 ^^^ (h <<< 3) % w64 ^^^ (h <<< 4) % w64

/-- `BF64.tailHigh` on a word in `ℕ`. -/
def tailHighN (h : ℕ) : ℕ := (h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60)

/-- `BF64.reduceWords` on words in `ℕ`. -/
def reduceN (hi lo : ℕ) : ℕ := lo ^^^ tailLowN hi ^^^ tailLowN (tailHighN hi)

/-- `BF64.mulShift` on words in `ℕ`, at most `n` steps. -/
def mulShiftN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, hi, lo => reduceN hi lo
  | n + 1, a, bhi, blo, hi, lo =>
    bif Nat.beq a 0 then reduceN hi lo
    else mulShiftN n (a >>> 1) ((bhi <<< 1) % w64 ||| blo >>> 63) ((blo <<< 1) % w64)
      (bif Nat.beq (a % 2) 1 then hi ^^^ bhi else hi) (bif Nat.beq (a % 2) 1 then lo ^^^ blo else lo)

/-- A step of `mulShiftK`, the rest `r`: `mulShiftN`'s, on the kernel's native operations, branched by
`Bool.rec`. -/
noncomputable def mulStepK (a bhi blo hi lo : ℕ) (r : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  Bool.rec (motive := fun _ ↦ ℕ)
    (r (Nat.shiftRight a 1) (Nat.lor (Nat.mod (Nat.shiftLeft bhi 1) w64) (Nat.shiftRight blo 63))
      (Nat.mod (Nat.shiftLeft blo 1) w64)
      (Bool.rec (motive := fun _ ↦ ℕ) hi (Nat.xor hi bhi) (Nat.beq (Nat.mod a 2) 1))
      (Bool.rec (motive := fun _ ↦ ℕ) lo (Nat.xor lo blo) (Nat.beq (Nat.mod a 2) 1)))
    (reduceN hi lo) (Nat.beq a 0)

/-- `mulShiftN` for the kernel, by the recursor (`mulShiftK_eq`); compiled code runs `mulShiftN`. -/
noncomputable def mulShiftK (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ hi lo ↦ reduceN hi lo)
    (fun _ r a bhi blo hi lo ↦ mulStepK a bhi blo hi lo r) n

theorem mulStepK_eq (a bhi blo hi lo : ℕ) (r : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : mulStepK a bhi blo hi lo r =
    bif Nat.beq a 0 then reduceN hi lo
    else r (a >>> 1) ((bhi <<< 1) % w64 ||| blo >>> 63) ((blo <<< 1) % w64)
      (bif Nat.beq (a % 2) 1 then hi ^^^ bhi else hi) (bif Nat.beq (a % 2) 1 then lo ^^^ blo else lo) := by
  unfold mulStepK
  cases Nat.beq a 0
  · show r _ _ _ _ _ = r _ _ _ _ _
    congr 1 <;> cases Nat.beq (a % 2) 1 <;> rfl
  · rfl

theorem mulShiftK_eq : ∀ (n a bhi blo hi lo : ℕ), mulShiftK n a bhi blo hi lo = mulShiftN n a bhi blo hi lo
  | 0, _, _, _, _, _ => rfl
  | n + 1, a, bhi, blo, hi, lo => by
    rw [show mulShiftK (n + 1) a bhi blo hi lo = mulStepK a bhi blo hi lo (mulShiftK n) from rfl, mulStepK_eq,
      mulShiftN]
    cases Nat.beq a 0
    · exact mulShiftK_eq n _ _ _ _ _
    · rfl

@[csimp] theorem mulShiftK_csimp : @mulShiftK = @mulShiftN := by
  funext n a bhi blo hi lo
  exact mulShiftK_eq n a bhi blo hi lo

/-- The product of `K.ofBits a` and `K.ofBits b`, on words in `ℕ`. -/
def mulN (a b : ℕ) : ℕ := mulShiftK 64 (a % w64) 0 (b % w64) 0 0

theorem reduceWords_toNat (hi lo : UInt64) :
    (BF64.reduceWords hi lo).toNat = reduceN hi.toNat lo.toNat := by
  simp [BF64.reduceWords, BF64.tailLow, BF64.tailHigh, reduceN, tailLowN, tailHighN, w64]

theorem mulShift_toNat : ∀ (n : ℕ) (a bhi blo hi lo : UInt64), a.toNat < 2 ^ n →
    (BF64.mulShift a bhi blo hi lo).toNat = mulShiftN n a.toNat bhi.toNat blo.toNat hi.toNat lo.toNat
  | n, a, bhi, blo, hi, lo, ha => by
    rw [BF64.mulShift]
    by_cases h0 : a = 0
    · subst h0
      cases n <;> simp [mulShiftN, reduceWords_toNat]
    · rw [ite_eq_right h0]
      have ha0 : a.toNat ≠ 0 := fun h ↦ h0 (UInt64.toNat_inj.mp (by simpa using h))
      obtain _ | n := n
      · simp at ha; omega
      have hbit : a.toBitVec.getLsbD 0 = decide (a.toNat % 2 = 1) := by
        simp [BitVec.getLsbD, Nat.testBit_zero]
      rw [mulShiftN, show Nat.beq a.toNat 0 = false from
          Bool.eq_false_iff.mpr fun h ↦ ha0 (Nat.eq_of_beq_eq_true h),
        Bool.cond_false]
      dsimp only
      rw [BF64.and_mask, BF64.and_mask, hbit,
        mulShift_toNat n _ _ _ _ _ (by simp [Nat.shiftRight_eq_div_pow]; rw [pow_succ] at ha; omega)]
      by_cases hb : a.toNat % 2 = 1
      · simp [hb, w64]
      · simp [hb, w64, show Nat.beq (a.toNat % 2) 1 = false from
          Bool.eq_false_iff.mpr fun h ↦ hb (Nat.eq_of_beq_eq_true h)]

/-- **`mulN` is the product of `K`.** -/
theorem ofBits_mulN (a b : ℕ) : K.ofBits (mulN a b) = K.ofBits a * K.ofBits b := by
  have h := mulShift_toNat 64 (UInt64.ofBitVec (BitVec.ofNat 64 a)) 0
    (UInt64.ofBitVec (BitVec.ofNat 64 b)) 0 0 (UInt64.toNat_lt _)
  have ha : (UInt64.ofBitVec (BitVec.ofNat 64 a)).toNat = a % w64 := by
    show (BitVec.ofNat 64 a).toNat = _
    rw [BitVec.toNat_ofNat]
    rfl
  have hb : (UInt64.ofBitVec (BitVec.ofNat 64 b)).toNat = b % w64 := by
    show (BitVec.ofNat 64 b).toNat = _
    rw [BitVec.toNat_ofNat]
    rfl
  rw [ha, hb, UInt64.toNat_zero] at h
  rw [BF64.mul_def, BF64.mul_eq_mulShift]
  unfold K.ofBits mulN
  rw [mulShiftK_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  rfl

/-- **A product of `K` on its words**: the form a kernel decision multiplies by native operations on
`ℕ`, rather than bit by bit through `BitVec`. -/
theorem K.mul_eq_ofBits_mulN (a b : K) :
    a * b = K.ofBits (mulN a.toBitVec.toNat b.toBitVec.toNat) := by
  rw [ofBits_mulN, K.ofBits_toNat, K.ofBits_toNat]

end

end LeanVM.Parameters
