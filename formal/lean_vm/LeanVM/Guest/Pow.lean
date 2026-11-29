/-
  LeanVM.Guest.Pow

  Powers of `g` for the kernel: `g^e` as the product of five table entries, one per hexadecimal
  digit of `e`, and the check of a search tree of powers by it.
-/

module

public import LeanVM.Guest.ExecCore
public import LeanVM.Guest.Data.GTab

/-!
# Powers of `g` by digits

The kernel evaluates `gpow e` by square-and-multiply, some thirty products of `K` for an
exponent of the guest's code size. `gpowW e` takes five, one per hexadecimal digit of `e < 2^20`,
from the table `Data.gtab` of the words `g^(d·16^w)` (`gw_eq`, decided once), so that
`PowTree.OkW`, the check of every pair of a search tree by `gpowW`, costs a fraction of
`PowTree.Ok`, which it implies (`PowTree.ok_of_okW`).
-/

namespace LeanVM.Guest.Pow

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Exec

@[expose] public section

/-- `g^(d·16^w)`, from the table. -/
def gw (w d : ℕ) : K := K.ofBits (listElementOrDefault (listElementOrDefault Data.gtab w []) d 0)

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
(`FastFields.FieldWords`) on `ℕ` operations the kernel evaluates natively (`ofBits_mulN`), and
`gpowN` is `gpowW` by it (`ofBits_gpowN`). -/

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
def gwN (w d : ℕ) : ℕ := elemR (elemR Data.gtab w []) d 0

theorem ofBits_gwN (w d : ℕ) : K.ofBits (gwN w d) = gw w d := by
  rw [gwN, elemR_eq, elemR_eq]
  rfl

/-- `gpowW` on words in `ℕ`. -/
def gpowN (e : ℕ) : ℕ :=
  mulN (mulN (mulN (mulN (gwN 0 (e % 16)) (gwN 1 (e / 16 % 16))) (gwN 2 (e / 256 % 16)))
    (gwN 3 (e / 4096 % 16))) (gwN 4 (e / 65536 % 16))

/-- **`gpowN` is `gpowW`.** -/
theorem ofBits_gpowN (e : ℕ) : K.ofBits (gpowN e) = gpowW e := by
  simp only [gpowN, ofBits_mulN, ofBits_gwN]
  rfl

/-! ## Powers by one product

`gpowM e` is `g^e` for `e < 2^20` by one product, of `g^(e % 1024)` and `g^(1024·(e / 1024))` from
the tables `Data.gtabLo` and `Data.gtabHi`, each checked once as a chain of products (`tabs_ok`). -/

/-- Entry `d` of a table in rows of 32, read by the recursors. -/
def tabN (t : List (List ℕ)) (d : ℕ) : ℕ := elemR (elemR t (d / 32) []) (d % 32) 0

/-- Entries `1` to `n` of a table are each the one before times `s` (`s` first: `mulN` loops over its first
factor's bits). -/
def chainN (t : List (List ℕ)) (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => Nat.beq (tabN t (n + 1)) (mulN s (tabN t n)) && chainN t s n

theorem chainN_pow {t : List (List ℕ)} {s : ℕ} : ∀ {n : ℕ}, chainN t s n = true → ∀ d ≤ n,
    K.ofBits (tabN t d) = K.ofBits (tabN t 0) * K.ofBits s ^ d
  | 0, _, d, hd => by rw [Nat.le_zero.mp hd, pow_zero, mul_one]
  | n + 1, h, d, hd => by
    simp only [chainN, Bool.and_eq_true, Nat.beq_eq] at h
    rcases Nat.lt_or_ge d (n + 1) with hlt | hge
    · exact chainN_pow h.2 d (by omega)
    · rw [show d = n + 1 by omega, h.1, ofBits_mulN, chainN_pow h.2 n le_rfl, pow_succ]
      ring

/-- The tables start at `g^0` and `g^1024 = g^1023 · g`, and each is a chain. -/
theorem tabs_ok : (Nat.beq (tabN Data.gtabLo 0) (gwN 0 0) && Nat.beq (tabN Data.gtabHi 0) (gwN 0 0) &&
    Nat.beq (tabN Data.gtabHi 1) (mulN (tabN Data.gtabLo 1023) (gwN 0 1)) &&
    chainN Data.gtabLo (gwN 0 1) 1023 && chainN Data.gtabHi (tabN Data.gtabHi 1) 1023) = true := by
  decide +kernel

theorem gwN_eq {w d : ℕ} (hw : w < 5) (hd : d < 16) : K.ofBits (gwN w d) = addressOfIndex (d * 16 ^ w) := by
  rw [ofBits_gwN]
  exact gw_eq w hw d hd

theorem gLoN_eq {d : ℕ} (hd : d < 1024) : K.ofBits (tabN Data.gtabLo d) = addressOfIndex d := by
  have h := tabs_ok
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rw [chainN_pow h.1.2 d (by omega), h.1.1.1.1, gwN_eq (w := 0) (d := 0) (by decide) (by decide),
    gwN_eq (w := 0) (d := 1) (by decide) (by decide)]
  simp only [addressOfIndex, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem gHiN_eq {d : ℕ} (hd : d < 1024) : K.ofBits (tabN Data.gtabHi d) = addressOfIndex (1024 * d) := by
  have h := tabs_ok
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  have h1 : K.ofBits (tabN Data.gtabHi 1) = addressOfIndex 1024 := by
    rw [h.1.1.2, ofBits_mulN, gLoN_eq (by decide), gwN_eq (w := 0) (d := 1) (by decide) (by decide)]
    simp only [addressOfIndex, ← pow_add]
    norm_num
  rw [chainN_pow h.2 d (by omega), h.1.1.1.2, gwN_eq (w := 0) (d := 0) (by decide) (by decide), h1]
  simp only [addressOfIndex, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- `g^e` for `e < 2^20`, one product, the high entry first: `mulN` loops over its first factor's bits, and the
high entry of `e < 1024` is `1`. -/
def gpowM (e : ℕ) : ℕ := mulN (tabN Data.gtabHi (e / 1024)) (tabN Data.gtabLo (e % 1024))

/-- **`gpowM` is `g^e`.** -/
theorem ofBits_gpowM {e : ℕ} (he : e < 2 ^ 20) : K.ofBits (gpowM e) = addressOfIndex e := by
  rw [gpowM, ofBits_mulN, gHiN_eq (by omega), gLoN_eq (Nat.mod_lt _ (by decide))]
  simp only [addressOfIndex, ← pow_add]
  congr 1
  omega

end
end LeanVM.Guest.Pow

namespace LeanVM.Guest.Exec

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Pow

@[expose] public section

/-- Every pair of the tree is a power of `g` below `2^20`, by digits. -/
def PowTree.OkW : PowTree → Prop
  | .leaf => True
  | .node k e l r => e < 2 ^ 20 ∧ K.ofBits k = gpowW e ∧ l.OkW ∧ r.OkW

/-- `PowTree.OkW` is decided pair by pair. -/
def PowTree.decOkW : (t : PowTree) → Decidable t.OkW
  | .leaf => isTrue trivial
  | .node k e l r =>
    haveI := PowTree.decOkW l
    haveI := PowTree.decOkW r
    inferInstanceAs (Decidable (e < 2 ^ 20 ∧ K.ofBits k = gpowW e ∧ l.OkW ∧ r.OkW))

instance (t : PowTree) : Decidable t.OkW := PowTree.decOkW t

/-- `PowTree.OkW` as a `Bool`, on words in `ℕ` (`gpowN`). -/
def PowTree.okWB : PowTree → Bool
  | .leaf => true
  | .node k e l r => Nat.blt e 1048576 && Nat.beq k (gpowN e) && l.okWB && r.okWB

/-- A pair checked on words is a power of `g` by digits. -/
theorem gpowW_of_beq {k e : ℕ} (h : Nat.beq k (gpowN e) = true) : K.ofBits k = gpowW e := by
  rw [Nat.eq_of_beq_eq_true h, ofBits_gpowN]

/-- **`PowTree.OkW`, decided on words.** -/
theorem PowTree.okW_of_okWB : ∀ {t : PowTree}, t.okWB = true → t.OkW
  | .leaf, _ => trivial
  | .node _ _ _ _, h => by
    simp only [okWB, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨he, hk⟩, hl⟩, hr⟩ := h
    exact ⟨he, gpowW_of_beq hk, okW_of_okWB hl, okW_of_okWB hr⟩

/-- `PowTree.OkW` as a `Bool`, one product a pair (`gpowM`). -/
def PowTree.okMB : PowTree → Bool
  | .leaf => true
  | .node k e l r => Nat.blt e 1048576 && Nat.beq k (gpowM e) && l.okMB && r.okMB

/-- **`PowTree.OkW`, decided by one product a pair.** -/
theorem PowTree.okW_of_okMB : ∀ {t : PowTree}, t.okMB = true → t.OkW
  | .leaf, _ => trivial
  | .node _ _ _ _, h => by
    simp only [okMB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨he, rfl⟩, hl⟩, hr⟩ := h
    exact ⟨he, (ofBits_gpowM he).trans (gpowW_eq he).symm, okW_of_okMB hl, okW_of_okMB hr⟩

theorem PowTree.ok_of_okW : ∀ {t : PowTree}, t.OkW → t.Ok
  | .leaf, _ => trivial
  | .node _ _ _ _, ⟨he, hk, hl, hr⟩ => ⟨hk.trans (gpowW_eq he), ok_of_okW hl, ok_of_okW hr⟩

end
end LeanVM.Guest.Exec
