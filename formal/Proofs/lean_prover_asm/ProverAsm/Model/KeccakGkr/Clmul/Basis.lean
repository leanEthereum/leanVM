module

public import ProverAsm.Model.KeccakGkr.Clmul.SkipGroup
public import Common.FieldLaws

/-!
# Binary polynomials evaluated at a point: `basis.rs`

The prover accumulates unreduced binary polynomials in a challenge `s`, as runs of words, and
evaluates each at `s` at the end (`basis::PolyEval`): byte tables of the powers of `s`, eight per
table (`byteSumsR`, the Rust's `byte_sums`), read a byte of the words each (`PolyEval.eval`).

- `byteSumsR_eq`: the Rust's table is the statement's `byteSums`.
- `eval_eq`: `PolyEval.new s (8 m)` evaluates `m` words at `s`: the image of their polynomial
  under `ZMod 2 → E` at `s` (`evalE`), so the evaluation of a carry-less product is the product of
  the evaluations (`evalE_mul`).
- `addMul`, the Rust's `add_mul`, adds the product of two runs of words (`wordsPoly_addMul`).
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open Polynomial BinaryField ProverAsm.Field LeanVM.Parameters LeanVM.Protocol.Verifier
  LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## `byte_sums` -/

/-- **`basis::byte_sums`** (`basis.rs:72`) on the weights `w 0 .. w 7`: for each bit, the entries
`2^bit .. 2^(bit + 1) - 1` from those below, the table a function of its index. -/
def byteSumsR (w : ℕ → E) : ℕ → E :=
  (List.range 8).foldl (fun t bit ↦ (List.range (2 ^ bit)).foldl (fun t m ↦
    Function.update t (2 ^ bit + m) (t m + w bit)) t) fun _ ↦ 0

/-- The subset sum of `w 0 .. w (n - 1)` that the bits of `b` pick. -/
def subsetSum (w : ℕ → E) (n b : ℕ) : E := ∑ i ∈ Finset.range n, if b.testBit i then w i else 0

/-- One stage of `byte_sums`: below `2^bit` it leaves the table, and entry `2^bit + m` becomes
entry `m` plus `w bit`. -/
theorem byteSums_stage (w : ℕ → E) (bit : ℕ) (t : ℕ → E) :
    ∀ n ≤ 2 ^ bit, ∀ b, ((List.range n).foldl (fun t m ↦
      Function.update t (2 ^ bit + m) (t m + w bit)) t) b =
      if 2 ^ bit ≤ b ∧ b < 2 ^ bit + n then t (b - 2 ^ bit) + w bit else t b
  | 0, _, b => by simp
  | n + 1, hn, b => by
    have ih := byteSums_stage w bit t n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Function.update_apply]
    by_cases hb : b = 2 ^ bit + n
    · subst hb
      have h1 : ¬ (2 ^ bit ≤ n ∧ n < 2 ^ bit + n) := by omega
      have h2 : 2 ^ bit ≤ 2 ^ bit + n ∧ 2 ^ bit + n < 2 ^ bit + (n + 1) := by omega
      simp only [ite_true, ih n, h1, h2, and_self, ite_false, Nat.add_sub_cancel_left]
    · have h3 : (2 ^ bit ≤ b ∧ b < 2 ^ bit + n) ↔ (2 ^ bit ≤ b ∧ b < 2 ^ bit + (n + 1)) := by
        omega
      simp only [hb, ite_false, ih b, h3]

theorem byteSumsR_stages (w : ℕ → E) :
    ∀ k ≤ 8, ∀ b, ((List.range k).foldl (fun t bit ↦ (List.range (2 ^ bit)).foldl (fun t m ↦
      Function.update t (2 ^ bit + m) (t m + w bit)) t) fun _ ↦ 0) b =
      if b < 2 ^ k then subsetSum w k b else 0
  | 0, _, b => by
    by_cases hb : b < 1
    · simp [subsetSum, hb]
    · simp [hb]
  | k + 1, hk, b => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      byteSums_stage w k _ (2 ^ k) le_rfl b, byteSumsR_stages w k (by omega) (b - 2 ^ k),
      byteSumsR_stages w k (by omega) b]
    have hsucc : subsetSum w (k + 1) b = subsetSum w k b + if b.testBit k then w k else 0 :=
      Finset.sum_range_succ _ _
    rw [hsucc, pow_succ]
    by_cases h1 : b < 2 ^ k
    · have hbit : b.testBit k = false := Nat.testBit_eq_false_of_lt h1
      have hc : ¬ (2 ^ k ≤ b ∧ b < 2 ^ k + 2 ^ k) := by omega
      simp only [hc, h1, show b < 2 ^ k * 2 by omega, hbit, ite_true, ite_false,
        Bool.false_eq_true, add_zero]
    · by_cases h2 : b < 2 ^ k * 2
      · have hbit : b.testBit k = true := by
          have hb : b = 2 ^ k + (b - 2 ^ k) := by omega
          rw [hb, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (by omega)]
          rfl
        have hlow : subsetSum w k (b - 2 ^ k) = subsetSum w k b := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hb : b = 2 ^ k + (b - 2 ^ k) := by omega
          conv_rhs => rw [hb]
          rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.1 hi)]
        have hc : 2 ^ k ≤ b ∧ b < 2 ^ k + 2 ^ k := by omega
        simp only [hc, show b - 2 ^ k < 2 ^ k by omega, h2, and_self, ite_true, hbit, hlow]
      · have hc : ¬ (2 ^ k ≤ b ∧ b < 2 ^ k + 2 ^ k) := by omega
        simp only [hc, h1, h2, ite_false]

/-- `byte_sums`' entry `b < 256` is the subset sum of the weights that `b`'s bits pick. -/
theorem byteSumsR_apply (w : ℕ → E) {b : ℕ} (hb : b < 256) :
    byteSumsR w b = subsetSum w 8 b := by
  have h : b < 2 ^ 8 := by norm_num; exact hb
  rw [byteSumsR, byteSumsR_stages w 8 le_rfl]
  simp only [h, ite_true]

/-- The statement's loop over the bits of a byte, as a sum. -/
theorem foldl_bits (w : ℕ → E) (b n : ℕ) :
    (List.range n).foldl (fun acc t ↦ if b.testBit t then acc + w t else acc) 0 =
      subsetSum w n b := by
  refine ((foldl_range_sum id _ (fun _ ↦ True) (fun t ↦ if b.testBit t then w t else 0) n
    (fun acc t _ _ ↦ ⟨trivial, ?_⟩) n le_rfl 0 trivial).2).trans (zero_add _)
  simp only [id]; split_ifs <;> simp

/-- **The Rust's byte table is the statement's `byteSums`.** -/
theorem byteSumsR_eq (w : ℕ → E) {b : ℕ} (hb : b < 256) :
    byteSumsR w b = (byteSums w).getD b 0 := by
  rw [byteSumsR_apply w hb, byteSums, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hb, foldl_bits]

/-! ## `PolyEval` -/

/-- Entry `i` of the statement's `powers`. -/
theorem powersFrom_getD (acc base : E) : ∀ n i, i < n →
    (powersFrom acc base n).getD i 0 = acc * base ^ i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by simp [powersFrom]
  | n + 1, i + 1, h => by
    rw [powersFrom, List.getD_cons_succ, powersFrom_getD _ base n i (by omega), pow_succ]
    ring

theorem powers_getD (s : E) {n i : ℕ} (h : i < n) : (powers s n).getD i 0 = s ^ i := by
  rw [powers, powersFrom_getD 1 s n i h, one_mul]

/-- **`PolyEval::new`** (`basis.rs:88`): `powers(s, 8 n_bytes)` in chunks of eight, each chunk's
`byte_sums`; table `k` as a function of its byte. -/
def PolyEval.new (s : E) (nBytes : ℕ) : ℕ → ℕ → E :=
  let p := powers s (8 * nBytes)
  fun k ↦ byteSumsR fun t ↦ p.getD (8 * k + t) 0

/-- **`PolyEval::eval`** (`basis.rs:100`) with `n_bytes` tables on the words `words`: table `k`
read at byte `k mod 8` of word `k / 8`. -/
def PolyEval.eval (tables : ℕ → ℕ → E) (nBytes : ℕ) (words : ℕ → BitVec 64) : E :=
  (List.range nBytes).foldl (fun acc k ↦
    acc + tables k ((words (k / 8) >>> (8 * (k % 8))).toNat &&& 0xff)) 0

/-- The image in `E` of a binary polynomial at `s`. -/
noncomputable def evalE (s : E) (p : (ZMod 2)[X]) : E := eval₂ (ZMod.castHom (dvd_refl 2) E) s p

theorem evalE_add (s : E) (p q : (ZMod 2)[X]) : evalE s (p + q) = evalE s p + evalE s q :=
  eval₂_add _ _

theorem evalE_mul (s : E) (p q : (ZMod 2)[X]) : evalE s (p * q) = evalE s p * evalE s q :=
  eval₂_mul _ _

/-- A word at `s`: the powers its bits pick. -/
theorem evalE_toPoly (s : E) (v : BitVec 64) :
    evalE s (toPoly v) = ∑ b ∈ Finset.range 64, if v.getLsbD b then s ^ b else 0 := by
  rw [evalE, eval₂_eq_sum_range' _ (natDegree_toPoly_lt (by norm_num) v)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coeff_toPoly]
  split_ifs <;> simp

/-- Byte `k mod 8` of word `k / 8`, bit `t`. -/
theorem testBit_byte (v : BitVec 64) {t : ℕ} (j : ℕ) (ht : t < 8) :
    ((v >>> (8 * j)).toNat &&& 0xff).testBit t = v.getLsbD (8 * j + t) := by
  rw [Nat.testBit_and, BitVec.testBit_toNat, BitVec.getLsbD_ushiftRight,
    show (0xff : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [ht]

/-- **`PolyEval` evaluates at `s`**: `new s (8 m)`, then `eval` on `m` words, is the image of their
polynomial at `s`. -/
theorem eval_eq (s : E) (m : ℕ) (words : ℕ → BitVec 64) :
    PolyEval.eval (PolyEval.new s (8 * m)) (8 * m) words = evalE s (wordsPoly m words) := by
  have hbyte : ∀ k < 8 * m, PolyEval.new s (8 * m) k
      ((words (k / 8) >>> (8 * (k % 8))).toNat &&& 0xff) =
      ∑ t ∈ Finset.range 8, if (words (k / 8)).getLsbD (8 * (k % 8) + t) then
        s ^ (64 * (k / 8) + (8 * (k % 8) + t)) else 0 := by
    intro k hk
    simp only [PolyEval.new]
    rw [byteSumsR_apply _ (Nat.and_lt_two_pow _ (by norm_num : 0xff < 2 ^ 8)), subsetSum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    rw [testBit_byte _ _ ht', powers_getD s (by omega)]
    congr 2
    omega
  have h := (foldl_range_sum id (fun acc k ↦ acc + PolyEval.new s (8 * m) k
    ((words (k / 8) >>> (8 * (k % 8))).toNat &&& 0xff)) (fun _ ↦ True)
    (fun k ↦ PolyEval.new s (8 * m) k ((words (k / 8) >>> (8 * (k % 8))).toNat &&& 0xff))
    (8 * m) (fun _ _ _ _ ↦ ⟨trivial, rfl⟩) (8 * m) le_rfl 0 trivial).2
  simp only [id, zero_add] at h
  rw [PolyEval.eval, h, Finset.sum_congr rfl fun k hk ↦ hbyte k (Finset.mem_range.1 hk)]
  rw [wordsPoly, evalE, eval₂_finsetSum, sum_range_mul_split]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval₂_mul, eval₂_X_pow, ← evalE, evalE_toPoly, Finset.mul_sum]
  rw [show Finset.range 64 = Finset.range (8 * 8) from rfl, sum_range_mul_split]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  have h1 : (8 * i + j) / 8 = i := by omega
  have h2 : (8 * i + j) % 8 = j := by omega
  simp only [h1, h2]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs
  · rw [pow_add]
  · rw [mul_zero]

/-! ## `add_mul` -/

/-- **`basis::add_mul`** (`basis.rs:122`): `acc += a·b` on binary polynomials, `a` of `A` words
and `b` of `B`, a 128-bit product (`mul_wide`) per pair of words, added at words `i + k` and
`i + k + 1`. -/
def addMul (A B : ℕ) (acc a b : ℕ → BitVec 64) : ℕ → BitVec 64 :=
  (List.range A).foldl (fun acc i ↦ (List.range B).foldl (fun acc k ↦
    let p := BitVec.clmul (a i) (b k)
    let acc := Function.update acc (i + k) (acc (i + k) ^^^ lo p)
    Function.update acc (i + k + 1) (acc (i + k + 1) ^^^ hi p)) acc) acc

/-- Adding `v` into word `j < n` of a run adds `v·x^(64 j)`. -/
theorem wordsPoly_update_xor {n j : ℕ} (hj : j < n) (f : ℕ → BitVec 64) (v : BitVec 64) :
    wordsPoly n (Function.update f j (f j ^^^ v)) = wordsPoly n f + X ^ (64 * j) * toPoly v := by
  rw [wordsPoly, wordsPoly, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hj),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hj), Function.update_self, toPoly_xor',
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  ring

/-- **`add_mul` adds the product**: on a run of `n ≥ A + B` words, the product of the polynomials
of `a` (`A` words) and `b` (`B` words). -/
theorem wordsPoly_addMul {A B n : ℕ} (hn : A + B ≤ n) (acc a b : ℕ → BitVec 64) :
    wordsPoly n (addMul A B acc a b) = wordsPoly n acc + wordsPoly A a * wordsPoly B b := by
  have hinner : ∀ i < A, ∀ acc' : ℕ → BitVec 64,
      wordsPoly n ((List.range B).foldl (fun acc k ↦
        let p := BitVec.clmul (a i) (b k)
        let acc := Function.update acc (i + k) (acc (i + k) ^^^ lo p)
        Function.update acc (i + k + 1) (acc (i + k + 1) ^^^ hi p)) acc') =
      wordsPoly n acc' + X ^ (64 * i) * toPoly (a i) * wordsPoly B b := by
    intro i hi acc'
    refine ((foldl_range_sum (wordsPoly n) _ (fun _ ↦ True)
      (fun k ↦ X ^ (64 * (i + k)) * toPoly (BitVec.clmul (a i) (b k))) B
      (fun acc k hk _ ↦ ⟨trivial, ?_⟩) B le_rfl acc' trivial).2).trans ?_
    · dsimp only
      rw [wordsPoly_update_xor (by omega), wordsPoly_update_xor (by omega),
        toPoly_lo_hi (BitVec.clmul (a i) (b k))]
      ring
    · rw [show wordsPoly B b = ∑ k ∈ Finset.range B, X ^ (64 * k) * toPoly (b k) from rfl,
        Finset.mul_sum]
      refine congrArg (wordsPoly n acc' + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [toPoly_clmul]
      ring
  rw [addMul, (foldl_range_sum (wordsPoly n) _ (fun _ ↦ True)
    (fun i ↦ X ^ (64 * i) * toPoly (a i) * wordsPoly B b) A
    (fun acc i hi _ ↦ ⟨trivial, hinner i hi acc⟩) A le_rfl acc trivial).2,
    show wordsPoly A a = ∑ i ∈ Finset.range A, X ^ (64 * i) * toPoly (a i) from rfl,
    Finset.sum_mul]

end

end ProverAsm.Model.KeccakGkr.Clmul
