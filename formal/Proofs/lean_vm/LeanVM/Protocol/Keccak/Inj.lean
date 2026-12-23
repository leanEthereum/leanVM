/-
  LeanVM.Protocol.Keccak.Inj

  Keccak-f[1600] is injective: each round is, on the state's bits.
-/

module

public import LeanVM.Protocol.Keccak.Bits
import Mathlib.Data.Nat.Notation

/-!
# Keccak-f[1600] is injective

`keccakF1600_injective`: two states with the same image under `keccakF1600` are equal. The
rounds are injective one by one (`round_injective`), on the state's `1600` bits (`sbit`,
`state_eq_of_sbit`, `sbit_round`): a round is `ι ∘ χ ∘ L` (`roundB`), each stage injective.

* ι adds a constant.
* χ acts on each row and slice, the five positions `keccakAlong j k`, as a permutation of five bits
  (`chiB_row`, decided over the `32 × 32` cases).
* `L = θ ∘ ρπ` (`Lb`), and ρπ permutes the positions (`rhoPiSrc_dst`).
* θ is linear (`thetaB_xor`), so it is injective when its kernel is trivial (`thetaB_kernel`). If
  `θ h = 0`, every bit of `h` is `D x z = C (x - 1) z + C (x + 1) (z - 1)`, `C = colB h` the
  column parities, `x` its column and `z` its slice; a column is five such bits, so
  `C x z = C (x - 1) z + C (x + 1) (z - 1)`, and these `320` equations force `C = 0`
  (`col_eq_zero`), hence `D = 0` and `h = 0`.

`col_eq_zero` is a certificate: the sum of the equations at the positions `(a, b)` the bits of
`thetaCert` select (bit `64a + b`) is the single parity `C 0 0` (`certSum_eq`, decided by the
kernel on masks of the `320` parities, `eqMask`); evaluating that sum at a solution gives
`C 0 0 = 0` (`col_origin`), and translating the solution gives every `C x z = 0`.
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

public section

/-! ## A state is its bits -/

/-- Two states with the same `1600` bits are equal. -/
theorem state_eq_of_sbit {a b : KeccakState} (h : ∀ j < 1600, sbit a j = sbit b j) : a = b := by
  apply Vector.ext
  intro l hl
  rw [← lane_eq a hl, ← lane_eq b hl]
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [← sbit_lane a l hz, ← sbit_lane b l hz]
  exact h _ (by omega)

/-! ## θ -/

private theorem xor10 : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
    ((a0 ^^ b0) ^^ (a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3) ^^ (a4 ^^ b4)) =
      ((a0 ^^ a1 ^^ a2 ^^ a3 ^^ a4) ^^ (b0 ^^ b1 ^^ b2 ^^ b3 ^^ b4)) := by
  native_decide

private theorem xor6 : ∀ a0 a1 a2 b0 b1 b2 : Bool,
    ((a0 ^^ b0) ^^ (a1 ^^ b1) ^^ (a2 ^^ b2)) = ((a0 ^^ a1 ^^ a2) ^^ (b0 ^^ b1 ^^ b2)) := by
  native_decide

theorem colB_xor (f g : ℕ → Bool) (x z : ℕ) :
    colB (fun i ↦ f i ^^ g i) x z = (colB f x z ^^ colB g x z) := by
  unfold colB
  exact xor10 _ _ _ _ _ _ _ _ _ _

/-- θ is linear. -/
theorem thetaB_xor (f g : ℕ → Bool) (p : ℕ) :
    thetaB (fun i ↦ f i ^^ g i) p = (thetaB f p ^^ thetaB g p) := by
  unfold thetaB
  rw [colB_xor, colB_xor]
  exact xor6 _ _ _ _ _ _

/-- The equation at `(a, b)`, `C a b + C (a - 1) b + C (a + 1) (b - 1)`, as a mask over the `320`
parities, parity `(x, z)` at bit `64x + z`. -/
def eqMask (a b : ℕ) : ℕ :=
  2 ^ (64 * a + b) ^^^ 2 ^ (64 * ((a + 4) % 5) + b) ^^^ 2 ^ (64 * ((a + 1) % 5) + (b + 63) % 64)

/-- The positions whose equations sum to `C 0 0`, position `(a, b)` at bit `64a + b`: the
coefficients of the inverse of `1 + X⁴ + X Z⁶³` in `GF(2)[X, Z] / (X⁵ - 1, Z⁶⁴ - 1)`. -/
def thetaCert : ℕ :=
  0x3d647ac8f591eb20c8f591eb23d647aeeb23d647ac8f591d47ac8f591eb23d66591eb23d647ac8f7

/-- The sum of the equations `thetaCert` selects among the positions below `n`. -/
def certSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => certSum n ^^^ (if thetaCert.testBit n then eqMask (n / 64) (n % 64) else 0)

/-- The selected equations sum to `C 0 0`. -/
theorem certSum_eq : certSum 320 = 1 := by native_decide

/-- `evalM C n m`: the sum of `C i` over the bits `i < n` of `m`. -/
def evalM (C : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, m => evalM C n m ^^ (m.testBit n && C n)

private theorem xor_and : ∀ a b x y c : Bool,
    ((a ^^ b) ^^ ((x ^^ y) && c)) = ((a ^^ (x && c)) ^^ (b ^^ (y && c))) := by
  native_decide

theorem evalM_xor (C : ℕ → Bool) (n m m' : ℕ) :
    evalM C n (m ^^^ m') = (evalM C n m ^^ evalM C n m') := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evalM, evalM, evalM, ih, Nat.testBit_xor, xor_and]

theorem evalM_zero (C : ℕ → Bool) (n : ℕ) : evalM C n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evalM, ih, Nat.zero_testBit]; rfl

theorem evalM_two_pow (C : ℕ → Bool) (n i : ℕ) :
    evalM C n (2 ^ i) = (decide (i < n) && C i) := by
  induction n with
  | zero => simp [evalM]
  | succ n ih =>
    rw [evalM, ih, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy i n with h | rfl | h
    · simp [h, Nat.ne_of_lt h, Nat.lt_succ_of_lt h]
    · simp
    · simp [Nat.not_lt_of_gt h, Nat.ne_of_gt h, show ¬ i < n + 1 by omega]

private theorem xor3_false : ∀ a b c : Bool, a = (b ^^ c) → (a ^^ b ^^ c) = false := by native_decide

/-- The column equations at a solution `C` hold at `(0, 0)`: the certificate sums them to
`C 0 0`. -/
theorem col_origin (C : ℕ → ℕ → Bool)
    (hC : ∀ x < 5, ∀ z < 64, C x z = (C ((x + 4) % 5) z ^^ C ((x + 1) % 5) ((z + 63) % 64))) :
    C 0 0 = false := by
  let Cf : ℕ → Bool := fun i ↦ C (i / 64) (i % 64)
  have hcell : ∀ x < 5, ∀ z < 64, evalM Cf 320 (2 ^ (64 * x + z)) = C x z := by
    intro x hx z hz
    rw [evalM_two_pow]
    have h1 : (64 * x + z) / 64 = x := by omega
    have h2 : (64 * x + z) % 64 = z := by omega
    simp only [Cf, h1, h2, show 64 * x + z < 320 by omega, decide_true, Bool.true_and]
  have heq : ∀ a < 5, ∀ b < 64, evalM Cf 320 (eqMask a b) = false := by
    intro a ha b hb
    rw [eqMask, evalM_xor, evalM_xor, hcell a ha b hb, hcell _ (by omega) b hb,
      hcell _ (by omega) _ (by omega)]
    exact xor3_false _ _ _ (hC a ha b hb)
  have hsum : ∀ n ≤ 320, evalM Cf 320 (certSum n) = false := by
    intro n
    induction n with
    | zero => intro _; exact evalM_zero Cf 320
    | succ n ih =>
      intro hn
      rw [certSum, evalM_xor, ih (by omega)]
      split
      · rw [heq _ (by omega) _ (by omega)]; rfl
      · rw [evalM_zero]; rfl
  have h0 := hsum 320 (Nat.le_refl 320)
  rwa [certSum_eq, show 1 = 2 ^ (64 * 0 + 0) by rfl, hcell 0 (by omega) 0 (by omega)] at h0

/-- **θ's column equations have only the zero solution.** -/
theorem col_eq_zero (C : ℕ → ℕ → Bool)
    (hC : ∀ x < 5, ∀ z < 64, C x z = (C ((x + 4) % 5) z ^^ C ((x + 1) % 5) ((z + 63) % 64))) :
    ∀ x < 5, ∀ z < 64, C x z = false := by
  intro x0 hx0 z0 hz0
  -- the solution translated by `(x0, z0)`
  let C' : ℕ → ℕ → Bool := fun x z ↦ C ((x + x0) % 5) ((z + z0) % 64)
  have hC' : ∀ x < 5, ∀ z < 64,
      C' x z = (C' ((x + 4) % 5) z ^^ C' ((x + 1) % 5) ((z + 63) % 64)) := by
    intro x _ z _
    have e1 : ((x + x0) % 5 + 4) % 5 = ((x + 4) % 5 + x0) % 5 := by omega
    have e2 : ((x + x0) % 5 + 1) % 5 = ((x + 1) % 5 + x0) % 5 := by omega
    have e3 : ((z + z0) % 64 + 63) % 64 = ((z + 63) % 64 + z0) % 64 := by omega
    simp only [C']
    rw [hC _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)), e1, e2, e3]
  have h := col_origin C' hC'
  simp only [C', Nat.zero_add, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hz0] at h
  exact h

private theorem eq_of_xor3 : ∀ a b c : Bool, (a ^^ b ^^ c) = false → a = (b ^^ c) := by native_decide

private theorem xor5_self : ∀ d : Bool, (d ^^ d ^^ d ^^ d ^^ d) = d := by native_decide

/-- **θ has a trivial kernel.** -/
theorem thetaB_kernel {h : ℕ → Bool} (hθ : ∀ p < 1600, thetaB h p = false) :
    ∀ p < 1600, h p = false := by
  -- every bit is the sum of its two neighbouring columns
  have hp : ∀ p < 1600, h p = (colB h ((p / 64 % 5 + 4) % 5) (p % 64) ^^
      colB h ((p / 64 % 5 + 1) % 5) ((p % 64 + 63) % 64)) :=
    fun p hp ↦ eq_of_xor3 _ _ _ (hθ p hp)
  -- so is every column parity
  have hcol : ∀ x < 5, ∀ z < 64,
      colB h x z = (colB h ((x + 4) % 5) z ^^ colB h ((x + 1) % 5) ((z + 63) % 64)) := by
    intro x hx z hz
    generalize hd : (colB h ((x + 4) % 5) z ^^ colB h ((x + 1) % 5) ((z + 63) % 64)) = d
    have e : ∀ p < 1600, p / 64 % 5 = x → p % 64 = z → h p = d := by
      intro p hp1 h1 h2
      rw [hp p hp1, h1, h2, hd]
    unfold colB
    rw [e (64 * x + z) (by omega) (by omega) (by omega),
      e (64 * (x + 5) + z) (by omega) (by omega) (by omega),
      e (64 * (x + 10) + z) (by omega) (by omega) (by omega),
      e (64 * (x + 15) + z) (by omega) (by omega) (by omega),
      e (64 * (x + 20) + z) (by omega) (by omega) (by omega), xor5_self]
  have h0 := col_eq_zero (colB h) hcol
  intro p hp'
  rw [hp p hp', h0 _ (by omega) _ (by omega), h0 _ (by omega) _ (by omega)]
  rfl

private theorem eq_of_xor_false : ∀ a b : Bool, (a ^^ b) = false → a = b := by native_decide

/-- **θ is injective** on the state's bits. -/
theorem thetaB_inj {f g : ℕ → Bool} (h : ∀ p < 1600, thetaB f p = thetaB g p) :
    ∀ p < 1600, f p = g p := by
  have hk := thetaB_kernel (h := fun i ↦ f i ^^ g i) fun p hp ↦ by
    rw [thetaB_xor, h p hp, Bool.xor_self]
  exact fun p hp ↦ eq_of_xor_false _ _ (hk p hp)

/-! ## χ -/

/-- Going `k` columns along, then `m`, is going `(k + m) mod 5`. -/
theorem keccakAlong_add (j k m : ℕ) :
    keccakAlong (keccakAlong j k) m = keccakAlong j ((k + m) % 5) := by
  rw [keccakAlong_def, keccakAlong_def, keccakAlong_def]; omega

/-- χ permutes the five bits of a row. -/
private theorem chiB_row : ∀ a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool,
    (a0 ^^ (!a1 && a2)) = (b0 ^^ (!b1 && b2)) →
    (a1 ^^ (!a2 && a3)) = (b1 ^^ (!b2 && b3)) →
    (a2 ^^ (!a3 && a4)) = (b2 ^^ (!b3 && b4)) →
    (a3 ^^ (!a4 && a0)) = (b3 ^^ (!b4 && b0)) →
    (a4 ^^ (!a0 && a1)) = (b4 ^^ (!b0 && b1)) → a0 = b0 := by
  native_decide

/-- **χ is injective**: bit `j` is determined by χ's bits on its row. -/
theorem chiB_inj {b b' : ℕ → Bool} {j : ℕ} (hj : j < 1600)
    (h : ∀ k < 5, chiB b (keccakAlong j k) = chiB b' (keccakAlong j k)) : b j = b' j := by
  have e : ∀ (c : ℕ → Bool) (k : ℕ), chiB c (keccakAlong j k) = (c (keccakAlong j k) ^^
      (!c (keccakAlong j ((k + 1) % 5)) && c (keccakAlong j ((k + 2) % 5)))) :=
    fun c k ↦ by rw [chiB, keccakAlong_add, keccakAlong_add]
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  simp only [e b, e b', Nat.reduceAdd, Nat.reduceMod, keccakAlong_zero hj] at h0 h1 h2 h3 h4
  exact chiB_row _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4

/-! ## Rounds -/

/-- **A round is injective** on the state's bits. -/
theorem roundB_inj {rc : UInt64} {f g : ℕ → Bool}
    (h : ∀ j < 1600, roundB rc f j = roundB rc g j) :
    ∀ j < 1600, f j = g j := by
  have hchi : ∀ j < 1600, chiB (Lb f) j = chiB (Lb g) j :=
    fun j hj ↦ Bool.xor_left_inj.1 (h j hj)
  have hL : ∀ j < 1600, Lb f j = Lb g j :=
    fun j hj ↦ chiB_inj hj fun k _ ↦ hchi _ (keccakAlong_lt k hj)
  have hθ : ∀ p < 1600, thetaB f p = thetaB g p := fun p hp ↦ by
    have := hL (rhoPiDst p) (rhoPiDst_lt hp)
    rwa [Lb, Lb, rhoPiSrc_dst hp] at this
  exact thetaB_inj hθ

/-- **A round is injective.** -/
theorem round_injective (rc : UInt64) : Function.Injective (Keccak.round · rc) := by
  intro a b (hab : Keccak.round a rc = Keccak.round b rc)
  refine state_eq_of_sbit (roundB_inj (rc := rc) fun j hj ↦ ?_)
  rw [← sbit_round a rc hj, ← sbit_round b rc hj, hab]

/-- Rounds over any list of constants are injective. -/
theorem foldl_round_injective :
    ∀ l : List UInt64, Function.Injective (fun a ↦ l.foldl Keccak.round a)
  | [] => fun _ _ h ↦ h
  | rc :: l => by
    intro a b h
    simp only [List.foldl_cons] at h
    exact round_injective rc (foldl_round_injective l h)

/-- **Keccak-f[1600] is injective.** -/
theorem keccakF1600_injective : Function.Injective keccakF1600 :=
  foldl_round_injective keccakRC

end
end LeanVM.Protocol.KeccakGkr
