/-
  LeanVM.Core.Pow

  Powers of `g` for the kernel: products of `K` on words in `ℕ`, and `g^e` as the product of five
  table entries, one per hexadecimal digit of `e`.
-/

module

public import LeanVM.Core.Word
public import LeanVM.Core.Compiled

/-!
# Powers of `g` on words

The kernel evaluates `gpow e` by square-and-multiply, some thirty products of `K` for an
exponent of a program's code size. `gpowW e` takes five, one per hexadecimal digit of `e < 2^20`,
from the table `gtab` of the words `g^(d·16^w)` (`gw_eq`, decided once), and `gpowN e` is it on words
in `ℕ` (`ofBits_gpowN`).
-/

namespace LeanVM.Core.Pow

open LeanVM.Parameters LeanVM.Core LeanVM.Guest

@[expose] public section

/-- `g^(d·16^w)` at row `w`, column `d`, as bits. -/
def gtab : List (List Nat) := [[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768],
  [1, 65536, 4294967296, 281474976710656, 27, 1769472, 115964116992, 7599824371187712, 325, 21299200, 1395864371200, 91479367430963200, 7607, 498532352, 32671816220672, 2141180147837960192],
  [1, 69649, 4311744769, 300171238899985, 281474976776218, 1157706583775027617, 72058805673394458, 1156204715243055626, 111669150020, 7777644629218564, 1873527540962903066, 11595395657381178945, 98517633419844840, 17721195178546253661, 1965051239618583364, 13302112368027285652],
  [1, 69052, 4300293456, 296795116402880, 18696262193435, 1285603378200698084, 6148844361094023964, 1599104603538818275, 72058698282434910, 13622451040716083975, 1948140847929922252, 12278025298851535155, 13523939124283682135, 16446658727474387284, 1985021245116858025, 6205059133350569810],
  [1, 98799108396552527, 7508852687479269, 16377646705614971421, 313291816297574, 12363572321019852651, 2051309156788280272, 5085194955728506420, 6076785667380547347, 18121698581730034875, 13538066639024870836, 4836112332347386018, 875272367584978439, 6432764574967583026, 17711403033813346583, 12917757563138364753]]

/-- `g^(d·16^w)`, from the table. -/
def gw (w d : ℕ) : K := K.ofBits (listElementOrDefault (listElementOrDefault gtab w []) d 0)

/-- `g^e` for `e < 2^20`, by the hexadecimal digits of `e`. -/
def gpowW (e : ℕ) : K :=
  gw 0 (e % 16) * gw 1 (e / 16 % 16) * gw 2 (e / 256 % 16) * gw 3 (e / 4096 % 16) *
    gw 4 (e / 65536 % 16)

theorem gw_eq : ∀ w < 5, ∀ d < 16, gw w d = addressOfIndex (d * 16 ^ w) := by decide +kernel

theorem gpowW_eq {e : ℕ} (h : e < 2 ^ 20) : gpowW e = addressOfIndex e := by
  unfold gpowW
  rw [gw_eq 0 (by decide) _ (Nat.mod_lt _ (by decide)), gw_eq 1 (by decide) _ (Nat.mod_lt _ (by decide)),
    gw_eq 2 (by decide) _ (Nat.mod_lt _ (by decide)), gw_eq 3 (by decide) _ (Nat.mod_lt _ (by decide)),
    gw_eq 4 (by decide) _ (Nat.mod_lt _ (by decide)), addressOfIndex, addressOfIndex, addressOfIndex, addressOfIndex, addressOfIndex, addressOfIndex,
    ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

/-! ## Products on words in `ℕ`, for the kernel

The kernel evaluates a product of `K` bit by bit, through `BitVec` and a well-founded fold.
`mulN` is the product on the words of `K` as `ℕ`, by the loop of `BF64.mulShift`
(`FastFields.FieldWords`) on `ℕ` operations the kernel evaluates natively (`ofBits_mulN`): `mulShiftN`,
and for the kernel `mulShiftK`, the same loop by the recursor on the native operations themselves
(`mulShiftK_eq`). -/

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

/-- `gw` as a word in `ℕ`. -/
def gwN (w d : ℕ) : ℕ := elemR (elemR gtab w []) d 0

theorem ofBits_gwN (w d : ℕ) : K.ofBits (gwN w d) = gw w d := by
  rw [gwN, elemR_eq, elemR_eq]
  rfl

/-- `gpowW` on words in `ℕ`. -/
def gpowN (e : ℕ) : ℕ :=
  mulN (mulN (mulN (mulN (gwN 0 (e % 16)) (gwN 1 (e / 16 % 16))) (gwN 2 (e / 256 % 16))) (gwN 3 (e / 4096 % 16)))
    (gwN 4 (e / 65536 % 16))

/-- **`gpowN` is `gpowW`.** -/
theorem ofBits_gpowN (e : ℕ) : K.ofBits (gpowN e) = gpowW e := by
  simp only [gpowN, ofBits_mulN, ofBits_gwN]
  rfl

end
end LeanVM.Core.Pow
