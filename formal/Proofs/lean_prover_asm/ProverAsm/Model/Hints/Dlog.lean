module

public import ProverAsm.Model.Hints.ByG
public import Common.Log2Ceil
public import Mathlib.GroupTheory.OrderOfElement
public import Common.Generator.Generator
import Mathlib.Tactic.Ring

/-!
# The statement's discrete logarithms

What `Spec/Prover/Execute.lean`'s discrete logarithms compute, for the executor's model to cite:
the baby steps (`baby_spec`), baby-step giant-step (`boundedDlog_spec`: the `k < 2^max nbits 17`
with `g^k = x`), and the run's table `Dlog` (`DlogInv`, kept by `Dlog.empty`, `Dlog.grow`,
`Dlog.note` and `Dlog.log`; `Dlog.log_spec`: the `k < bound` with `g^k = x`).

The logarithms are unique because `g` has order `2^64 - 1` (`gOrder`, from the certificate
`LeanVM.Parameters.orderOf_g` of `Common.Generator`).
-/

namespace ProverAsm.Model.Hints

open LeanVM LeanVM.Parameters LeanVM.Prover.Exec

@[expose] public section

/-! ## Uniqueness -/

/-- `g` has order `2^64 - 1`. -/
def GOrder : Prop := orderOf g = 2 ^ 64 - 1

/-- `g`'s order, by the certificate `LeanVM.Parameters.orderOf_g` (`Common.Generator`). -/
theorem gOrder : GOrder := orderOf_g

/-- Exponents below the order are their powers' only ones. -/
theorem gpow_inj {a b : Nat} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1)
    (h : g ^ a = g ^ b) : a = b :=
  pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (gOrder ▸ ha)) (Set.mem_Iio.mpr (gOrder ▸ hb)) h

/-- A `K` word is its lane. -/
theorem K.eq_of_lane_eq {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; cases h; rfl

theorem gpow_ne_zero (k : Nat) : g ^ k ≠ 0 := pow_ne_zero k g_ne_zero

/-! ## Indices -/

/-- Every exponent `I` holds is below `b`, at its power's lane. -/
def IdxSound (I : Idx) (b : Nat) : Prop := ∀ l k, I[l]? = some k → (g ^ k).lane = l ∧ k < b

theorem IdxSound.mono {I : Idx} {b b' : Nat} (h : IdxSound I b) (hb : b ≤ b') : IdxSound I b' :=
  fun l k hk ↦ ⟨(h l k hk).1, Nat.lt_of_lt_of_le (h l k hk).2 hb⟩

theorem IdxSound.empty (b : Nat) : IdxSound ∅ b := fun l k h ↦ by
  rw [Std.HashMap.getElem?_empty] at h; cases h

theorem IdxSound.insert {I : Idx} {b k : Nat} (h : IdxSound I b) (hk : k < b) :
    IdxSound (I.insert (g ^ k).lane k) b := fun l k' hl ↦ by
  rw [Std.HashMap.getElem?_insert] at hl
  split at hl
  · cases hl; exact ⟨beq_iff_eq.mp ‹_›, hk⟩
  · exact h l k' hl

/-- The entries `fill` adds are powers at their lanes. -/
theorem fill_sound {b step : Nat} {gs : K} (hgs : gs = g ^ step) :
    ∀ (n k0 : Nat) (y : K) (I : Idx), IdxSound I b → y = g ^ k0 →
      (∀ i < n, k0 + step * i < b) → IdxSound (fill gs step n k0 y I) b
  | 0, _, _, _, hI, _, _ => by rw [fill]; exact hI
  | n + 1, k0, y, I, hI, hy, hb => by
    rw [fill]
    refine fill_sound hgs n (k0 + step) (y * gs) _ (hy ▸ hI.insert (by simpa using hb 0 (by omega)))
      (by rw [hy, hgs, ← pow_add]) fun i hi ↦ ?_
    have := hb (i + 1) (by omega)
    rw [Nat.mul_succ] at this; omega

/-- `fill` keeps the lanes present. -/
theorem fill_isSome_of {gs : K} {step : Nat} {l : UInt64} :
    ∀ (n k0 : Nat) (y : K) (I : Idx), I[l]?.isSome → (fill gs step n k0 y I)[l]?.isSome
  | 0, _, _, _, h => by rw [fill]; exact h
  | n + 1, k0, y, I, h => by
    rw [fill]
    refine fill_isSome_of n _ _ _ ?_
    rw [Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h

/-- `fill` adds the lane of each power it steps through. -/
theorem fill_isSome {gs : K} {step : Nat} :
    ∀ (n k0 : Nat) (y : K) (I : Idx) (i : Nat), i < n →
      (fill gs step n k0 y I)[(y * gs ^ i).lane]?.isSome
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, k0, y, I, 0, _ => by
    rw [fill, pow_zero, mul_one]
    refine fill_isSome_of n _ _ _ ?_
    simp
  | n + 1, k0, y, I, i + 1, hi => by
    rw [fill, pow_succ', ← mul_assoc]
    exact fill_isSome n _ _ _ i (by omega)

/-! ## Baby-step giant-step -/

/-- **The baby steps**: the `j < 2^17` with `g^j = y`. -/
theorem baby_spec (y : K) (j : Nat) :
    baby[y.lane]? = some j ↔ j < 2 ^ 17 ∧ g ^ j = y := by
  have hs : IdxSound baby (2 ^ 17) := by
    rw [baby]
    exact fill_sound (pow_one g).symm _ _ _ _ (IdxSound.empty _) (pow_zero g).symm
      fun i hi ↦ by omega
  constructor
  · intro h
    obtain ⟨hl, hj⟩ := hs _ _ h
    exact ⟨hj, K.eq_of_lane_eq hl⟩
  · rintro ⟨hj, rfl⟩
    have hsome : (baby[(1 * g ^ j).lane]?).isSome := by
      rw [baby]; exact fill_isSome _ _ _ _ _ hj
    rw [one_mul] at hsome
    obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hl, hlt⟩ := hs _ _ hj'
    rw [hj', gpow_inj (by omega) (by omega) (K.eq_of_lane_eq hl)]

/-- The giant steps undo their powers: `giant^a · g^(2^17·a) = 1`. -/
theorem giant_pow_mul (a : Nat) : giant ^ a * g ^ (2 ^ 17 * a) = 1 := by
  rw [giant, gInv_eq, ← pow_mul, inv_pow, inv_mul_cancel₀ (gpow_ne_zero _)]

/-- **Baby-step giant-step** from giant step `a`, with `n` steps left: the `k` in
`[2^17·a, 2^17·(a + n))` with `g^k = x`. -/
theorem bsgs_spec (x : K) (k : Nat) :
    ∀ (n a : Nat) (y : K), y = x * giant ^ a → 2 ^ 17 * (a + n) ≤ 2 ^ 64 - 1 →
      (bsgs n a y = some k ↔ 2 ^ 17 * a ≤ k ∧ k < 2 ^ 17 * (a + n) ∧ g ^ k = x)
  | 0, a, y, _, _ => by
    rw [bsgs]
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, -⟩; omega
  | n + 1, a, y, hy, hb => by
    -- `x` is `g^j · g^(2^17·a)` exactly when `y = g^j`.
    have hx : ∀ j, g ^ j = y ↔ g ^ (2 ^ 17 * a + j) = x := by
      intro j
      have hP := giant_pow_mul a
      constructor
      · intro h
        rw [pow_add, h, hy]
        calc g ^ (2 ^ 17 * a) * (x * giant ^ a) = x * (giant ^ a * g ^ (2 ^ 17 * a)) := by ring
          _ = x := by rw [hP, mul_one]
      · intro h
        rw [hy, ← h, pow_add]
        calc g ^ j = g ^ j * (giant ^ a * g ^ (2 ^ 17 * a)) := by rw [hP, mul_one]
          _ = g ^ (2 ^ 17 * a) * g ^ j * giant ^ a := by ring
    rw [bsgs]
    cases hj : baby[y.lane]? with
    | some j =>
      obtain ⟨hj17, hjy⟩ := (baby_spec y j).mp hj
      simp only [Option.some.injEq]
      have hxj := (hx j).mp hjy
      constructor
      · rintro rfl
        exact ⟨by omega, by rw [Nat.mul_add]; omega, hxj⟩
      · rintro ⟨-, h2, h3⟩
        exact gpow_inj (by omega) (by rw [Nat.mul_add] at hb; omega) (hxj.trans h3.symm)
    | none =>
      have hy' : y * giant = x * giant ^ (a + 1) := by rw [hy, pow_succ, mul_assoc]
      rw [bsgs_spec x k n (a + 1) _ hy' (by omega)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, by omega, h3⟩
        by_contra hlt
        have hj' := (baby_spec y (k - 2 ^ 17 * a)).mpr ⟨by omega, (hx _).mpr (by
          rw [show 2 ^ 17 * a + (k - 2 ^ 17 * a) = k by omega]; exact h3)⟩
        rw [hj] at hj'; cases hj'

/-- **The statement's bounded discrete logarithm**: the `k < 2^max nbits 17` with `g^k = x`. -/
theorem boundedDlog_spec (x : K) {nbits : Nat} (hn : nbits ≤ 63) (k : Nat) :
    boundedDlog x nbits = some k ↔ k < 2 ^ max nbits 17 ∧ g ^ k = x := by
  have hN : 2 ^ 17 * (if 17 < nbits then 2 ^ (nbits - 17) else 1) = 2 ^ max nbits 17 := by
    split_ifs with h
    · rw [← pow_add, Nat.max_def, ite_eq_right (by omega : ¬ nbits ≤ 17)]; congr 1; omega
    · rw [Nat.max_def, ite_eq_left (by omega : nbits ≤ 17), Nat.mul_one]
  have hle : 2 ^ max nbits 17 ≤ 2 ^ 64 - 1 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : max nbits 17 ≤ 63)) (by decide)
  rw [boundedDlog, bsgs_spec x k _ 0 x (by rw [pow_zero, mul_one]) (by rw [Nat.zero_add, hN]; exact hle),
    Nat.zero_add, hN]
  simp

/-! ## The coarse index -/

/-- `resolve` from `y` with `y · g^j = x` finds an exponent of `x`, below the coarse bound plus
`j` and the divisions left. -/
theorem resolve_sound {coarse : Idx} {b : Nat} (hc : IdxSound coarse b) (x : K) :
    ∀ (n j : Nat) (y : K) (r : Nat), y * g ^ j = x → resolve coarse n j y = some r →
      g ^ r = x ∧ r < b + j + n
  | 0, _, _, _, _, h => by rw [resolve] at h; cases h
  | n + 1, j, y, r, hy, h => by
    rw [resolve] at h
    cases hk : coarse[y.lane]? with
    | some k =>
      rw [hk] at h
      cases h
      obtain ⟨hl, hkb⟩ := hc _ _ hk
      rw [pow_add, K.eq_of_lane_eq hl]
      exact ⟨hy, by omega⟩
    | none =>
      rw [hk] at h
      have hy' : y * gInv * g ^ (j + 1) = x := by
        rw [pow_succ', ← mul_assoc, mul_assoc y, gInv_eq, inv_mul_cancel₀ g_ne_zero, mul_one, hy]
      have := resolve_sound hc x n (j + 1) _ r hy' h
      exact ⟨this.1, by omega⟩

/-! ## The run's table -/

/-- The run's table is sound: announced exponents below `2^31`, the coarse ones below `cover`,
which is at most `2^31`, and `top = g^cover`. -/
structure DlogInv (D : Dlog) : Prop where
  noted : IdxSound D.noted (2 ^ 31)
  coarse : IdxSound D.coarse D.cover
  cover : D.cover ≤ 2 ^ 31
  top : D.top = g ^ D.cover

theorem DlogInv.empty : DlogInv Dlog.empty :=
  ⟨IdxSound.empty _, IdxSound.empty _, Nat.zero_le _, (pow_zero g).symm⟩

theorem DlogInv.note {D : Dlog} (hD : DlogInv D) {k : Nat} (hk : k < 2 ^ 31) :
    DlogInv (D.note k) := by
  cases D
  exact ⟨hD.noted.insert hk, hD.coarse, hD.cover, hD.top⟩

theorem DlogInv.grow {D : Dlog} (hD : DlogInv D) {n : Nat} (hn : n + 64 ≤ 2 ^ 31) :
    DlogInv (D.grow n) := by
  obtain ⟨noted, coarse, cover, top⟩ := D
  obtain ⟨h1, h2, h3, h4⟩ := hD
  rw [Dlog.grow]
  dsimp only at h3 h4 ⊢
  split_ifs with h
  · have hm := Nat.div_mul_le_self (n - cover) 64
    refine ⟨h1, fill_sound rfl _ _ _ _ (h2.mono (by dsimp only; omega)) h4 fun i hi ↦ ?_, ?_, rfl⟩
    · have := Nat.mul_lt_mul_of_pos_left hi (by decide : 0 < 64); dsimp only; omega
    · dsimp only; omega
  · exact ⟨h1, h2, h3, h4⟩

/-- `log2Ceil bound` bits cover `bound`. -/
theorem le_pow_log2Ceil (bound : Nat) : bound ≤ 2 ^ log2Ceil bound := by
  rw [log2Ceil_eq_clog]; exact Nat.le_pow_clog (by decide) bound

theorem log2Ceil_le {bound m : Nat} (h : bound ≤ 2 ^ m) : log2Ceil bound ≤ m := by
  rw [log2Ceil_eq_clog]; exact Nat.clog_le_of_le_pow h

/-- **The run's logarithm**: the `k < bound` with `g^k = x`; the table stays sound. -/
theorem Dlog.log_spec {D : Dlog} (hD : DlogInv D) (x : K) {bound : Nat}
    (hb : bound ≤ 2 ^ 30) :
    (∀ k, (D.log x bound).1 = some k ↔ k < bound ∧ g ^ k = x) ∧ DlogInv (D.log x bound).2 := by
  have hord : (2 : Nat) ^ 31 + 64 < 2 ^ 64 - 1 := by decide
  have hlog : log2Ceil bound ≤ 30 := log2Ceil_le hb
  -- What the fallback finds is an exponent of `x` below `2^31 + 64`.
  have hfound : ∀ r, ((resolve D.coarse 64 0 x).orElse fun _ ↦
      boundedDlog x (log2Ceil bound)) = some r → g ^ r = x ∧ r < 2 ^ 31 + 64 := by
    intro r hr
    cases hres : resolve D.coarse 64 0 x with
    | some r' =>
      rw [hres] at hr; cases hr
      have := resolve_sound hD.coarse x 64 0 x _ (by rw [pow_zero, mul_one]) hres
      exact ⟨this.1, by have := hD.cover; omega⟩
    | none =>
      rw [hres] at hr
      obtain ⟨h1, h2⟩ := (boundedDlog_spec x (nbits := log2Ceil bound) (by omega) r).mp hr
      refine ⟨h2, Nat.lt_of_lt_of_le h1 ?_⟩
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : max (log2Ceil bound) 17 ≤ 31))
        (by decide)
  unfold Dlog.log
  cases hn : D.noted[x.lane]? with
  | some k' =>
    obtain ⟨hl, hk'⟩ := hD.noted _ _ hn
    have hx := K.eq_of_lane_eq hl
    refine ⟨fun k ↦ ?_, hD⟩
    dsimp only
    constructor
    · intro h
      split_ifs at h with hlt
      cases h; exact ⟨hlt, hx⟩
    · rintro ⟨hlt, hk⟩
      obtain rfl := gpow_inj (by omega) (by omega) (hk.trans hx.symm)
      simp [hlt]
  | none =>
    dsimp only
    cases hr : (resolve D.coarse 64 0 x).orElse fun _ ↦ boundedDlog x (log2Ceil bound) with
    | some r =>
      obtain ⟨hrx, hr31⟩ := hfound r hr
      dsimp only
      split_ifs with hlt
      · refine ⟨fun k ↦ ⟨fun h ↦ ?_, fun ⟨hk, hkx⟩ ↦ ?_⟩, hD.note (by omega)⟩
        · cases h; exact ⟨hlt, hrx⟩
        · rw [gpow_inj (by omega) (by omega) (hkx.trans hrx.symm)]
      · refine ⟨fun k ↦ ⟨fun h ↦ (by cases h), fun ⟨hk, hkx⟩ ↦ ?_⟩, hD⟩
        exact absurd (gpow_inj (by omega) (by omega) (hkx.trans hrx.symm) ▸ hk) hlt
    | none =>
      refine ⟨fun k ↦ ⟨fun h ↦ (by cases h), fun ⟨hk, hkx⟩ ↦ ?_⟩, hD⟩
      cases hres : resolve D.coarse 64 0 x with
      | some r' => rw [hres] at hr; cases hr
      | none =>
        rw [hres] at hr
        have := (boundedDlog_spec x (nbits := log2Ceil bound) (by omega) k).mpr ⟨Nat.lt_of_lt_of_le hk
          (Nat.le_trans (le_pow_log2Ceil bound) (Nat.pow_le_pow_right (by decide) (by omega))), hkx⟩
        change boundedDlog x (log2Ceil bound) = none at hr
        rw [hr] at this; cases this

end

end ProverAsm.Model.Hints
