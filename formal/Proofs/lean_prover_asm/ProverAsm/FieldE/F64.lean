module

public import ProverAsm.FieldE.Equiv
public import Common.Clmul
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# `gf2_64.rs`'s `F64` operations on the pinned tier

The prover's `F64` (`crates/prover/primitives/src/field/gf2_64.rs`) as the x86 tier with
`pclmulqdq`, `ssse3` and `bmi2` (`x86v3clmul`) compiles it, written as the Rust writes it:

- `mul64`: `impl Mul`, which is `x86_64::mul` (one `pclmulqdq`, then `ProverAsm.Field.reduceClmul`);
- `square64`: `F64::square`, `reduce(square_wide(x))` with `square_wide` the `pdep` spread;
- `pow64`: `F64::pow`, square-and-multiply on a 128-bit exponent, low bit first;
- `inv64`: `F64::inv`, Itoh and Tsujii's chain `1, 2, 3, 6, 12, 24, 48, 60, 63`, its runs of 6, 12
  and 24 squarings one lookup per nibble in `FROBENIUS` (`frobenius64`, `frobeniusTable`);
- `mulByG`, `divByG`: `F64::mul_by_g`, `F64::div_by_g`.

Each is the statement's `K` operation (`kOf_mul64`, `kOf_square64`, `kOf_pow64`, `kOf_inv64`,
`kOf_mulByG`, `kOf_divByG`); `kOf_inv64` discharges the hypothesis of `toE_inv` (`toE_inv64`).

`FROBENIUS` is a static that `frobenius_table` fills at compile time: the model builds it by that
`const fn` (`frobeniusTable`), with `software::clmul`, the verifier's `clmul` by integer
multiplication (`softClmul`, on `Common.Clmul`'s transcription), proved the carry-less product
(`softClmul_eq`). Its entries are proved to be the `2^k`-th powers of their nibbles symbolically,
by the additivity of the Frobenius in characteristic two; no table entry is evaluated.
-/

namespace ProverAsm.FieldE

open LeanVM.Parameters

@[expose] public section

/-! ## The model -/

/-- `impl Mul for F64` on the tier: `x86_64::mul`, the carry-less product of the two words moved to
`xmm` registers, then the fold by `0x1B` and the `SPILL` lookup. -/
def mul64 (a b : BitVec 64) : BitVec 64 :=
  ProverAsm.Field.reduceClmul
    (BitVec.clmulQwords (w := .W128) (a.setWidth 128) (b.setWidth 128) 0x00#8)

/-- `F64::square` on the tier: `reduce(square_wide(self.0))`, `square_wide` the `pdep` spread. -/
def square64 (a : BitVec 64) : BitVec 64 := ProverAsm.Field.reduce (spread a)

/-- `F64::inv`'s closure `sq`: `n` squarings. -/
def sqN (v : BitVec 64) (n : Nat) : BitVec 64 := (List.range n).foldl (fun v _ ↦ square64 v) v

/-- `software::clmul` (`verifier::clmul`, `crates/verifier/src/field.rs:25`): the low word
`clmul_low(a, b)` and the high word by bit reversal, as `(high as u128) << 64 | low as u128`. -/
def softClmul (a b : BitVec 64) : BitVec 128 :=
  let p := NativeRustcVm.Field.clmul a b
  (p.2.setWidth 128 <<< 64) ||| p.1.setWidth 128

/-- `frobenius_table`'s squaring, `reduce(software::clmul(v, v))`. -/
def tableSquare (v : BitVec 64) : BitVec 64 := ProverAsm.Field.reduce (softClmul v v)

/-- `frobenius_table`'s `basis[i]`: `x^i` squared `k` times. -/
def frobeniusBasis (k i : Nat) : BitVec 64 :=
  (List.range k).foldl (fun v _ ↦ tableSquare v) (1#64 <<< i)

/-- `frobenius_table`'s loop over `p` and `n`, on a basis `basis`: `table[p][n]` is the `xor` of
`basis[4p + b]` over the set bits `b` of `n`; `0` at `n = 0`, which the loop over `n` skips. -/
def frobeniusEntryOf (basis : Nat → BitVec 64) (p n : Nat) : BitVec 64 :=
  if n = 0 then 0#64 else
    (List.range 4).foldl
      (fun t b ↦ if (n >>> b) &&& 1 != 0 then t ^^^ basis (4 * p + b) else t) 0#64

/-- `frobenius_table`'s `table[p][n]`, on its basis `frobeniusBasis k`. -/
def frobeniusEntry (k p n : Nat) : BitVec 64 := frobeniusEntryOf (frobeniusBasis k) p n

/-- `FROBENIUS[_]` for `k` squarings, as `frobenius` reads it, flattened (`as_flattened`): entry
`16 p + n` is `table[p][n]`. -/
def frobeniusTable (k : Nat) (idx : Nat) : BitVec 64 := frobeniusEntry k (idx / 16) (idx % 16)

/-- `frobenius(v, table)`: one lookup per nibble `p` of `v`, into accumulator `p & 1`. -/
def frobenius64 (v : BitVec 64) (flat : Nat → BitVec 64) : BitVec 64 :=
  let acc := (List.range 16).foldl (fun (acc : BitVec 64 × BitVec 64) p ↦
    let x := flat (16 * p + ((v >>> (4 * p)).toNat &&& 15))
    if p &&& 1 = 0 then (acc.1 ^^^ x, acc.2) else (acc.1, acc.2 ^^^ x)) (0#64, 0#64)
  acc.1 ^^^ acc.2

/-- `F64::inv`: with `t_k = a^(2^k - 1)`, `t_(m+n) = t_m^(2^n) · t_n` along
`1, 2, 3, 6, 12, 24, 48, 60, 63`, then `t_63^2`. -/
def inv64 (a : BitVec 64) : BitVec 64 :=
  let sq6 := frobeniusTable 6
  let sq12 := frobeniusTable 12
  let sq24 := frobeniusTable 24
  let t1 := a
  let t2 := mul64 (sqN t1 1) t1
  let t3 := mul64 (sqN t2 1) t1
  let t6 := mul64 (sqN t3 3) t3
  let t12 := mul64 (frobenius64 t6 sq6) t6
  let t24 := mul64 (frobenius64 t12 sq12) t12
  let t48 := mul64 (frobenius64 t24 sq24) t24
  let t60 := mul64 (frobenius64 t48 sq12) t12
  let t63 := mul64 (sqN t60 3) t3
  sqN t63 1

/-- `F64::pow`'s loop: while `e > 0`, multiply by `base` at a set low bit, square `base`, shift
`e`. A 128-bit exponent ends within `128` steps. -/
def powLoop : Nat → BitVec 64 → BitVec 64 → BitVec 128 → BitVec 64
  | 0, r, _, _ => r
  | fuel + 1, r, b, e =>
    if e = 0#128 then r
    else powLoop fuel (if e &&& 1#128 = 1#128 then mul64 r b else r) (square64 b) (e >>> 1)

/-- `F64::pow`: `self^e`, from `result = 1`, `base = self`. -/
def pow64 (a : BitVec 64) (e : BitVec 128) : BitVec 64 := powLoop 128 1#64 a e

/-- `F64::mul_by_g`: a shift, and `x^64 = 0x1B` folded by the carry. -/
def mulByG (v : BitVec 64) : BitVec 64 := (v <<< 1) ^^^ (0x1B#64 * (v >>> 63))

/-- `F64::div_by_g`: unfold the fold when bit `0` is set, then shift down. -/
def divByG (v : BitVec 64) : BitVec 64 :=
  if v &&& 1#64 = 1#64 then ((v ^^^ 0x1B#64) >>> 1) ||| (1#64 <<< 63) else v >>> 1

/-! ## Products and squares -/

/-- **`x86_64::mul` is `K`'s product.** -/
theorem kOf_mul64 (a b : BitVec 64) : kOf (mul64 a b) = kOf a * kOf b := by
  rw [mul64, setWidth_eq_pair, setWidth_eq_pair, clmulQwords_00]
  exact (congrArg kOf (ProverAsm.Field.reduceClmul_clmul (kOf a) (kOf b))).trans (kOf_lane _)

/-- **`F64::square` is the square in `K`.** -/
theorem kOf_square64 (a : BitVec 64) : kOf (square64 a) = kOf a ^ 2 := by
  rw [square64, spread_eq_clmul, kOf_reduce_clmul, sq]

/-- `n` squarings are the power `2^n`. -/
theorem kOf_sqN (v : BitVec 64) (n : Nat) : kOf (sqN v n) = kOf v ^ 2 ^ n := by
  induction n with
  | zero => simp [sqN]
  | succ n ih =>
    rw [sqN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, kOf_square64,
      ← sqN, ih, ← pow_mul, ← pow_succ]

/-! ## The Frobenius tables -/

/-- **`software::clmul` is the carry-less product**: its words are CompPoly's `carryLessMul`
(`NativeRustcVm.Field.wide_ofBitVec_clmul`), which is Kraken's. -/
theorem softClmul_eq (a b : BitVec 64) : softClmul a b = BitVec.clmul a b := by
  have hw : softClmul a b =
      LeanVM.Fast.Field.wide (UInt64.ofBitVec (NativeRustcVm.Field.clmul a b).2)
        (UInt64.ofBitVec (NativeRustcVm.Field.clmul a b).1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [softClmul, LeanVM.Fast.Field.getLsbD_wide]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    split
    · simp [*]
    · simp [hi, show 64 ≤ i by omega, show ¬ i < 64 by omega]
      omega
  rw [hw, NativeRustcVm.Field.wide_ofBitVec_clmul, ProverAsm.Field.clmul_eq_carryLessMul_64]

/-- `frobenius_table`'s squaring is the square in `K`. -/
theorem kOf_tableSquare (v : BitVec 64) : kOf (tableSquare v) = kOf v ^ 2 := by
  rw [tableSquare, softClmul_eq, kOf_reduce_clmul, sq]

/-- `basis[i]` is `(x^i)^(2^k)`. -/
theorem kOf_frobeniusBasis (k i : Nat) :
    kOf (frobeniusBasis k i) = kOf (1#64 <<< i) ^ 2 ^ k := by
  induction k with
  | zero => simp [frobeniusBasis]
  | succ k ih =>
    rw [frobeniusBasis, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      kOf_tableSquare, ← frobeniusBasis, ih, ← pow_mul, ← pow_succ]

private theorem kOf_ite (c : Bool) (x : BitVec 64) :
    kOf (if c then x else 0#64) = if c then kOf x else 0 := by
  cases c <;> rfl

private theorem kOf_zero : kOf 0#64 = 0 := rfl

/-- `(n >> b) & 1 != 0` is bit `b` of `n`. -/
private theorem shiftRight_and_one (n b : Nat) : ((n >>> b) &&& 1 != 0) = n.testBit b := by
  rw [Nat.testBit, Nat.land_comm]

/-- `table[p][n]` is the sum of `basis[4p + b]` over the set bits `b` of `n`. -/
theorem kOf_frobeniusEntry (k p n : Nat) :
    kOf (frobeniusEntry k p n) =
      ∑ b ∈ Finset.range 4, if n.testBit b then kOf (frobeniusBasis k (4 * p + b)) else 0 := by
  have hfold : ∀ m, kOf ((List.range m).foldl
      (fun t b ↦ if (n >>> b) &&& 1 != 0 then t ^^^ frobeniusBasis k (4 * p + b) else t) 0#64) =
      ∑ b ∈ Finset.range m, if n.testBit b then kOf (frobeniusBasis k (4 * p + b)) else 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ← ih, shiftRight_and_one]
      cases n.testBit m
      · simp
      · simp [kOf_xor]
  rw [frobeniusEntry, frobeniusEntryOf]
  split
  · subst_vars
    simp [kOf_zero]
  · exact hfold 4

/-- A word is the sum of its bits. -/
theorem kOf_eq_sum_bits (v : BitVec 64) :
    kOf v = ∑ i ∈ Finset.range 64, if v.getLsbD i then kOf (1#64 <<< i) else 0 := by
  let bitsUpTo (n : Nat) : BitVec 64 :=
    (List.range n).foldl (fun acc i ↦ acc ^^^ if v.getLsbD i then 1#64 <<< i else 0#64) 0#64
  have hbits : ∀ n, n ≤ 64 → ∀ j, (bitsUpTo n).getLsbD j = (decide (j < n) && v.getLsbD j) := by
    intro n
    induction n with
    | zero => intro _ j; simp [bitsUpTo]
    | succ n ih =>
      intro hn j
      have ih := ih (by omega) j
      simp only [bitsUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BitVec.getLsbD_xor] at ih ⊢
      rw [ih]
      rcases Nat.lt_trichotomy j n with h | h | h
      · cases v.getLsbD n <;>
          simp [h, show j < n + 1 by omega, BitVec.getLsbD_shiftLeft]
      · subst h
        simp [show j < 64 by omega]
        split <;> simp_all
      · cases v.getLsbD n <;>
          simp [show ¬ j < n by omega, show ¬ j < n + 1 by omega, BitVec.getLsbD_shiftLeft,
            show j - n ≠ 0 by omega]
  have hsum : ∀ n, kOf (bitsUpTo n) =
      ∑ i ∈ Finset.range n, if v.getLsbD i then kOf (1#64 <<< i) else 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [bitsUpTo, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        kOf_xor, kOf_ite] at ih ⊢
      rw [ih, Finset.sum_range_succ]
  have hv : bitsUpTo 64 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [hbits 64 le_rfl j, decide_eq_true hj, Bool.true_and]
  rw [← hsum 64, hv]

/-- Sums over nibbles and their bits are sums over bits. -/
theorem sum_nibbles {M : Type} [AddCommMonoid M] (g : Nat → M) (n : Nat) :
    ∑ p ∈ Finset.range n, ∑ b ∈ Finset.range 4, g (4 * p + b) =
      ∑ i ∈ Finset.range (4 * n), g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, show 4 * (n + 1) = 4 * n + 4 by omega,
      Finset.sum_range_add]

/-- Bit `b < 4` of nibble `p` of `v`, as `frobenius` computes the nibble, is bit `4p + b`. -/
theorem testBit_nibble (v : BitVec 64) (p b : Nat) (hb : b < 4) :
    ((v >>> (4 * p)).toNat &&& 15).testBit b = v.getLsbD (4 * p + b) := by
  rw [Nat.testBit_and, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one,
    BitVec.testBit_toNat, BitVec.getLsbD_ushiftRight]
  simp [hb]

/-- `frobenius`'s two accumulators sum the lookups. -/
theorem kOf_frobenius64_sum (v : BitVec 64) (flat : Nat → BitVec 64) :
    kOf (frobenius64 v flat) =
      ∑ p ∈ Finset.range 16, kOf (flat (16 * p + ((v >>> (4 * p)).toNat &&& 15))) := by
  have h : ∀ n, kOf ((List.range n).foldl (fun (acc : BitVec 64 × BitVec 64) p ↦
      let x := flat (16 * p + ((v >>> (4 * p)).toNat &&& 15))
      if p &&& 1 = 0 then (acc.1 ^^^ x, acc.2) else (acc.1, acc.2 ^^^ x)) (0#64, 0#64)).1 +
      kOf ((List.range n).foldl (fun (acc : BitVec 64 × BitVec 64) p ↦
      let x := flat (16 * p + ((v >>> (4 * p)).toNat &&& 15))
      if p &&& 1 = 0 then (acc.1 ^^^ x, acc.2) else (acc.1, acc.2 ^^^ x)) (0#64, 0#64)).2 =
      ∑ p ∈ Finset.range n, kOf (flat (16 * p + ((v >>> (4 * p)).toNat &&& 15))) := by
    intro n
    induction n with
    | zero => simp [kOf_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split <;> simp only [kOf_xor] <;> abel
  rw [frobenius64, kOf_xor]
  exact h 16

/-- **`frobenius` with `FROBENIUS`' table for `k` is `v ↦ v^(2^k)`.** -/
theorem kOf_frobenius64 (v : BitVec 64) (k : Nat) :
    kOf (frobenius64 v (frobeniusTable k)) = kOf v ^ 2 ^ k := by
  have hidx (p : Nat) : frobeniusTable k (16 * p + ((v >>> (4 * p)).toNat &&& 15)) =
      frobeniusEntry k p ((v >>> (4 * p)).toNat &&& 15) := by
    have : (v >>> (4 * p)).toNat &&& 15 < 16 := Nat.lt_succ_of_le Nat.and_le_right
    rw [frobeniusTable, show (16 * p + ((v >>> (4 * p)).toNat &&& 15)) / 16 = p by omega,
      show (16 * p + ((v >>> (4 * p)).toNat &&& 15)) % 16 = (v >>> (4 * p)).toNat &&& 15 by omega]
  have hentry (p : Nat) : kOf (frobeniusEntry k p ((v >>> (4 * p)).toNat &&& 15)) =
      ∑ b ∈ Finset.range 4,
        if v.getLsbD (4 * p + b) then kOf (1#64 <<< (4 * p + b)) ^ 2 ^ k else 0 := by
    rw [kOf_frobeniusEntry]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [testBit_nibble v p b (Finset.mem_range.mp hb), kOf_frobeniusBasis]
  rw [kOf_frobenius64_sum]
  simp only [hidx, hentry]
  rw [sum_nibbles (fun i ↦ if v.getLsbD i then kOf (1#64 <<< i) ^ 2 ^ k else 0) 16,
    kOf_eq_sum_bits v, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · exact (zero_pow (pow_ne_zero _ two_ne_zero)).symm

/-! ## The inverse -/

/-- **`F64::inv`'s chain computes `a^(2^64 - 2)`.** -/
theorem kOf_inv64_pow (a : BitVec 64) : kOf (inv64 a) = kOf a ^ (2 ^ 64 - 2) := by
  simp only [inv64, kOf_mul64, kOf_sqN, kOf_frobenius64]
  ring

/-- In `K`, `a^(2^64 - 2)` is the inverse (Fermat), `0` at `0`. -/
theorem K.pow_card_sub_two (a : K) : a ^ (2 ^ 64 - 2) = a⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    rw [inv_zero, zero_pow (by norm_num)]
  · have h := FiniteField.pow_card_sub_one_eq_one a ha
    rw [K.card] at h
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 by norm_num, h]

/-- **`F64::inv` is `K`'s inverse.** -/
theorem kOf_inv64 (a : BitVec 64) : kOf (inv64 a) = (kOf a)⁻¹ := by
  rw [kOf_inv64_pow, K.pow_card_sub_two]

/-- **`F192::inv` with the tier's `F64::inv` is `E`'s inverse.** -/
theorem toE_inv64 (a : F192) : (inv inv64 a).toE = a.toE⁻¹ :=
  toE_inv inv64 kOf_inv64 a

/-! ## The power -/

private theorem toNat_and_one (e : BitVec 128) : (e &&& 1#128).toNat = e.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]

/-- `F64::pow`'s loop multiplies `result` by `base^e`. -/
theorem kOf_powLoop (fuel : Nat) : ∀ (r b : BitVec 64) (e : BitVec 128), e.toNat < 2 ^ fuel →
    kOf (powLoop fuel r b e) = kOf r * kOf b ^ e.toNat := by
  induction fuel with
  | zero =>
    intro r b e he
    rw [powLoop, show e.toNat = 0 by omega, pow_zero, mul_one]
  | succ fuel ih =>
    intro r b e he
    rw [powLoop]
    split
    · subst_vars
      rw [BitVec.toNat_zero, pow_zero, mul_one]
    · have hhalf : (e >>> 1).toNat = e.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_one]
      have hlt : (e >>> 1).toNat < 2 ^ fuel := by rw [hhalf, pow_succ] at *; omega
      rw [ih _ _ _ hlt, hhalf, kOf_square64]
      split
      · rename_i h1
        have hodd : e.toNat % 2 = 1 := by rw [← toNat_and_one, h1]; rfl
        obtain ⟨m, hm⟩ : ∃ m, e.toNat = 2 * m + 1 := ⟨e.toNat / 2, by omega⟩
        rw [kOf_mul64, hm, show (2 * m + 1) / 2 = m by omega]
        ring
      · rename_i h1
        have heven : e.toNat % 2 = 0 := by
          have h2 := toNat_and_one e
          rcases Nat.mod_two_eq_zero_or_one e.toNat with h | h
          · exact h
          · exact absurd (BitVec.eq_of_toNat_eq (by rw [h2, h]; rfl)) h1
        obtain ⟨m, hm⟩ : ∃ m, e.toNat = 2 * m := ⟨e.toNat / 2, by omega⟩
        rw [hm, show 2 * m / 2 = m by omega]
        ring

/-- **`F64::pow` is the power in `K`.** -/
theorem kOf_pow64 (a : BitVec 64) (e : BitVec 128) : kOf (pow64 a e) = kOf a ^ e.toNat := by
  rw [pow64, kOf_powLoop 128 _ _ _ e.isLt, show kOf 1#64 = 1 from rfl, one_mul]

/-! ## The products by `g` -/

/-- `reduce`'s body is `xor`-linear in the low word. -/
private theorem reduceHalves_lo (lo h : BitVec 64) :
    ProverAsm.Field.reduceHalves lo h = lo ^^^ ProverAsm.Field.reduceHalves 0#64 h := by
  simp only [ProverAsm.Field.reduceHalves, BitVec.zero_xor]
  ac_rfl

/-- `x · g` is `x` shifted, the carry folded by `0x1B`. -/
theorem clmul_two (v : BitVec 64) : BitVec.clmul v 2#64 = v.setWidth 128 <<< 1 := by
  apply ProverAsm.Field.eq_of_toPoly_eq
  have hlt : (v.setWidth 128).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]
    exact v.isLt
  rw [ProverAsm.Field.toPoly_clmul,
    BinaryField.toPoly_shiftLeft_no_overflow _ hlt (show 64 + 1 ≤ 128 by omega),
    ProverAsm.Field.toPoly_setWidth _ _ (by omega),
    show (2#64) = (1 <<< 1 : BitVec 64) from rfl, BinaryField.toPoly_one_shiftLeft 1 (by omega)]

/-- **`F64::mul_by_g` is the product by `g = x`.** -/
theorem kOf_mulByG (v : BitVec 64) : kOf (mulByG v) = kOf v * kOf 2#64 := by
  rw [← kOf_reduce_clmul, clmul_two, reduce_eq_lanes]
  have hlo : (v.setWidth 128 <<< 1).lane 64 0 = v <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h : i = 0 <;> simp [h, show i < 128 by omega]
    omega
  have hhi : (v.setWidth 128 <<< 1).lane 64 1 = v >>> 63 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    rw [show 64 * 1 + i - 1 = 63 + i by omega]
    simp [show 64 * 1 + i < 128 by omega, show ¬ 64 * 1 + i < 1 by omega]
    omega
  rw [hlo, hhi]
  have hc : (v >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := v.isLt; omega
  have hcases : v >>> 63 = 0#64 ∨ v >>> 63 = 1#64 := by
    rcases (by omega : (v >>> 63).toNat = 0 ∨ (v >>> 63).toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  rcases hcases with h | h <;> rw [mulByG, h, reduceHalves_lo] <;> rfl

/-- `div_by_g` undoes `mul_by_g`. -/
theorem mulByG_divByG (v : BitVec 64) : mulByG (divByG v) = v := by
  have hb0 : (v &&& 1#64 = 1#64) ↔ v.getLsbD 0 = true := by
    constructor
    · intro h
      simpa using congrArg (fun x ↦ x.getLsbD 0) h
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hi0 : i = 0 <;> simp [hi0, h]
  -- Bit `j < 63` of `1 << 63`, as `simp` writes the constant.
  have htop (j : Nat) (hj : j < 63) : (9223372036854775808#64)[j]'(by omega) = false := by
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat,
      show (9223372036854775808 : Nat) = 2 ^ 63 from rfl, Nat.testBit_two_pow]
    simp [show j < 64 by omega, show ¬ 63 = j by omega]
  by_cases h0 : v &&& 1#64 = 1#64
  · have hv0 := hb0.mp h0
    have h63 : divByG v >>> 63 = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hi0 : i = 0
      · simp [divByG, h0, hi0]
      · simp [divByG, h0, hi0, BitVec.getLsbD_of_ge v (1 + (63 + i)) (by omega),
          BitVec.getLsbD_of_ge (27#64) (1 + (63 + i)) (by omega),
          BitVec.getLsbD_of_ge (9223372036854775808#64) (63 + i) (by omega)]
    have hsh : divByG v <<< 1 = v ^^^ 0x1B#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [hv0]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp [divByG, h0, hi, Nat.add_comm 1 j, htop j (by omega)]
    rw [mulByG, h63, hsh, BitVec.mul_one, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · have hv0 : v.getLsbD 0 = false := by simpa [hb0] using h0
    have h63 : divByG v >>> 63 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [divByG, h0]
    have hsh : divByG v <<< 1 = v := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hv0
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp [divByG, h0, hi, Nat.add_comm 1 j]
    rw [mulByG, h63, hsh, BitVec.mul_zero, BitVec.xor_zero]

/-- **`F64::div_by_g` is the quotient by `g = x`.** -/
theorem kOf_divByG (v : BitVec 64) : kOf (divByG v) = kOf v * (kOf 2#64)⁻¹ := by
  have hg : kOf 2#64 ≠ 0 := by decide
  rw [eq_mul_inv_iff_mul_eq₀ hg, ← kOf_mulByG, mulByG_divByG]

end

end ProverAsm.FieldE
