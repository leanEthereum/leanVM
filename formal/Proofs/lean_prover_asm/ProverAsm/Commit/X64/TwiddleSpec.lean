module

public import ProverAsm.Model.Ntt.Twiddles
public import Bridge.ProverAsm.Statement.Commit.Spec

/-!
# `twiddle`'s value, read from the table in memory

`twiddle(layer, block)` (`AdditiveNttF64::twiddle`) reads the table of `standard(dim)`
(`ProverAsm.Statement.Commit.NttAt`): below `2^24` three entries of the byte tables of row
`r = dim - layer - 1` (`nttTables`), above it the subset sum of the row's evaluations past its first
entry (`nttEvals`). Both are `twiddleOf dim layer block = hatAt r (block·2^(r+1))`:

- `hatAt_or`: `hatAt` is additive over values with disjoint bits;
- `hatAt_shift`: `hatAt` at `x·2^s`, `x` of `len` bits, `s + len ≤ 64`, is the subset sum of the
  row's entries `s ..`;
- `nttTables_getD`, `nttTable_getD`: the table's word at `768 r + 256 t + x`;
- `twiddleOf_bytes`: the three byte lookups' sum;
- `evalStart`, `nttEvals_getD`: where row `r` of the evaluations starts (the Rust's
  `r·dim - r·(r - 1)/2`) and its entries;
- `foldl_evals_eq`: the masked sum of the row's first `n` entries past the first is
  `hatAt r ((block mod 2^n)·2^(r+1))`, and `twiddleOf_evals` its value at `n = layer`.
-/

namespace ProverAsm.Commit.X64

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt ProverAsm.Statement.Commit

public section

/-! ## `hatAt` over bits -/

private theorem ite_or_add {p q : Bool} (h : ¬(p = true ∧ q = true)) (x : K) :
    (if (p || q) = true then x else 0) = (if p = true then x else 0) + (if q = true then x else 0) := by
  cases p <;> cases q <;> simp at h ⊢

/-- A subset sum over a value whose bits are those of `a` or of `b`, disjoint, is the sum of
theirs. -/
theorem spanSum_or : ∀ (L : List K) (x a b : Nat), (∀ j, x.testBit j = (a.testBit j || b.testBit j)) →
    (∀ j, ¬(a.testBit j = true ∧ b.testBit j = true)) →
    spanSum L x = spanSum L a + spanSum L b
  | [], _, _, _, _, _ => by simp [spanSum]
  | v :: L, x, a, b, hx, hd => by
    rw [spanSum, spanSum, spanSum, hx 0, ite_or_add (hd 0),
      spanSum_or L (x >>> 1) (a >>> 1) (b >>> 1) (fun j ↦ by simp only [Nat.testBit_shiftRight]; exact hx _)
        (fun j ↦ by simp only [Nat.testBit_shiftRight]; exact hd _)]
    ring

/-- **`hatAt` is additive over values with disjoint bits.** -/
theorem hatAt_or (c a b : Nat) (hc : c < 64) (hd : ∀ j, ¬(a.testBit j = true ∧ b.testBit j = true)) :
    hatAt c (a ||| b) = hatAt c a + hatAt c b := by
  rw [hatAt_eq c _ hc, hatAt_eq c _ hc, hatAt_eq c _ hc]
  exact spanSum_or _ _ _ _ (fun j ↦ Nat.testBit_or a b j) hd

theorem hatAt_zero (c : Nat) (hc : c < 64) : hatAt c 0 = 0 := by
  rw [hatAt_eq c _ hc]
  exact spanSum_zero_of _ _ fun j _ ↦ Nat.zero_testBit j

/-- **`hatAt` at `x·2^s`**, `x` of `len` bits, `s + len ≤ 64`: the subset sum of row `c`'s entries
from `s` over `x`'s bits. -/
theorem hatAt_shift (c s len x : Nat) (hc : c < 64) (hs : s + len ≤ 64) (hx : x < 2 ^ len) :
    hatAt c (x * 2 ^ s) = spanSum ((List.range len).map fun j ↦ (hatRow c).getD (s + j) 0) x := by
  rw [hatAt_eq c _ hc, spanSum_take_drop _ s]
  rw [spanSum_zero_of _ _ (fun j hj ↦ by
    simp only [List.length_take, List.length_map, List.length_range] at hj
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega), zero_add]
  have hs' : (x * 2 ^ s) >>> s = x := by rw [← Nat.shiftLeft_eq, Nat.shiftLeft_shiftRight]
  have hz : x >>> len = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]
  rw [hs', spanSum_take_drop _ len x, hz, spanSum_zero_of _ 0 (fun j _ ↦ Nat.zero_testBit j), add_zero]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp [List.getElem_take, List.getElem_drop]

/-- `hatAt` at a power of two is the row's entry. -/
theorem hatAt_two_pow (c m : Nat) (hc : c < 64) (hm : m < 64) : hatAt c (2 ^ m) = (hatRow c).getD m 0 := by
  have := hatAt_shift c m 1 1 hc (by omega) (by decide)
  rw [Nat.one_mul] at this
  rw [this]
  simp [spanSum]

/-- Row `r`'s entries past its first, for `twiddle(layer, ·)` of `standard(dim)`: the subset sum's
terms. -/
def rowTail (dim layer : Nat) : List K :=
  (List.range layer).map fun j ↦ (hatRow (dim - layer - 1)).getD (dim - layer + j) 0

/-- **The twiddle is the subset sum of the row's entries past its first** over the block's bits. -/
theorem twiddleOf_eq_spanSum (dim layer block : Nat) (hdim : dim ≤ 63) (hl : layer < dim)
    (hb : block < 2 ^ layer) : twiddleOf dim layer block = spanSum (rowTail dim layer) block :=
  hatAt_shift _ _ _ _ (by omega) (by omega) hb

/-! ## The byte tables -/

theorem getD_append_left {α : Type} {l l' : List α} {n : Nat} {d : α} (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type} {l l' : List α} {n : Nat} {d : α} (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- An entry of a concatenation of `n` lists of `k` entries each. -/
theorem getD_flatMap_range {α : Type} (f : Nat → List α) (k : Nat) (hf : ∀ i, (f i).length = k)
    (d : α) : ∀ n i j, i < n → j < k → ((List.range n).flatMap f).getD (k * i + j) d = (f i).getD j d
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, j, h, hj => by
    have hlen : ((List.range n).flatMap f).length = k * n := by
      simp [List.length_flatMap, hf, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    by_cases hi : i < n
    · have hk : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
      rw [getD_append_left (by rw [hlen]; rw [Nat.mul_succ] at hk; omega)]
      exact getD_flatMap_range f k hf d n i j hi hj
    · obtain rfl : i = n := by omega
      rw [getD_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
      simp

theorem length_nttTable (dim i : Nat) : (nttTable dim i).length = 768 := by
  simp [nttTable, List.length_flatMap]

/-- The word `768 i + j` of the byte tables is word `j` of row `i`'s. -/
theorem nttTables_getD (dim i j : Nat) (hi : i < dim) (hj : j < 768) :
    (nttTables dim).getD (768 * i + j) 0 = (nttTable dim i).getD j 0 :=
  getD_flatMap_range _ 768 (length_nttTable dim) 0 dim i j hi hj

/-- Entry `x` of table `t` of row `i`. -/
theorem nttTable_getD (dim i t x : Nat) (ht : t < 3) (hx : x < 256) :
    (nttTable dim i).getD (256 * t + x) 0 =
      hatAt i (x % 2 ^ (min 8 (dim - i - 1 - 8 * t)) * 2 ^ (i + 1 + 8 * t)) := by
  rw [nttTable, getD_flatMap_range _ 256 (fun _ ↦ by simp) 0 3 t x ht hx]
  simp [List.getD_eq_getElem?_getD, hx]

/-- Table `t`'s entry at byte `t` of the block is the subset sum of the row's entries `8t ..` past
its first, at most eight, over that byte. -/
theorem nttTable_byte (dim layer block t : Nat) (hdim : dim ≤ 63) (hl : layer < dim) (ht : t < 3) :
    (nttTable dim (dim - layer - 1)).getD (256 * t + (block >>> (8 * t)) % 256) 0 =
      spanSum (((rowTail dim layer).drop (8 * t)).take 8) ((block >>> (8 * t)) % 256) := by
  rw [nttTable_getD _ _ _ _ ht (Nat.mod_lt _ (by decide)), show dim - (dim - layer - 1) - 1 = layer by omega]
  by_cases hL : layer ≤ 8 * t
  · rw [show min 8 (layer - 8 * t) = 0 by omega, Nat.pow_zero, Nat.mod_one, Nat.zero_mul,
      hatAt_zero _ (by omega), List.drop_eq_nil_of_le (by simp [rowTail]; omega)]
    rfl
  · rw [hatAt_shift _ _ (min 8 (layer - 8 * t)) _ (by omega) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))]
    have hlist : ((List.range (min 8 (layer - 8 * t))).map fun j ↦
        (hatRow (dim - layer - 1)).getD (dim - layer - 1 + 1 + 8 * t + j) 0) =
        ((rowTail dim layer).drop (8 * t)).take 8 := by
      apply List.ext_getElem
      · simp [rowTail]
      · intro j h1 h2
        simp only [List.length_map, List.length_range] at h1
        simp [rowTail, List.getElem_take, List.getElem_drop]
        rw [show dim - layer - 1 + 1 + 8 * t + j = dim - layer + (8 * t + j) by omega]
    rw [hlist]
    refine spanSum_congr _ _ _ fun j hj ↦ ?_
    simp only [List.length_take, List.length_drop, rowTail, List.length_map, List.length_range] at hj
    rw [Nat.testBit_mod_two_pow]
    rw [decide_eq_true (show j < min 8 (layer - 8 * t) by omega), Bool.true_and]

/-- **The three byte lookups' sum is the twiddle**, for a block below `2^24`: words
`block mod 256`, `256 + (block >>> 8) mod 256` and `512 + (block >>> 16) mod 256` of row
`dim - layer - 1`'s tables. -/
theorem twiddleOf_bytes (dim layer block : Nat) (hdim : dim ≤ 63) (hl : layer < dim)
    (hb : block < 2 ^ layer) (h24 : block < 2 ^ 24) :
    twiddleOf dim layer block =
      (nttTable dim (dim - layer - 1)).getD (block % 256) 0 +
        (nttTable dim (dim - layer - 1)).getD (256 + (block >>> 8) % 256) 0 +
        (nttTable dim (dim - layer - 1)).getD (512 + (block >>> 16) % 256) 0 := by
  have h0 := nttTable_byte dim layer block 0 hdim hl (by decide)
  have h1 := nttTable_byte dim layer block 1 hdim hl (by decide)
  have h2 := nttTable_byte dim layer block 2 hdim hl (by decide)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.shiftRight_zero, List.drop_zero, Nat.mul_one,
    show 256 * 2 = 512 from rfl, show 8 * 2 = 16 from rfl] at h0 h1 h2
  rw [h0, h1, h2, twiddleOf_eq_spanSum dim layer block hdim hl hb, spanSum_bytes _ _ h24]

/-! ## The evaluations -/

/-- Where row `r` of the evaluations starts: after rows `0 .. r`, of `dim - i` entries each. -/
def evalStart (dim : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => evalStart dim r + (dim - r)

/-- **The Rust's `row(r)` offset**, `r·dim - r·(r - 1)/2`. -/
theorem evalStart_eq (dim : Nat) : ∀ r, r ≤ dim → evalStart dim r = r * dim - r * (r - 1) / 2
  | 0, _ => by simp [evalStart]
  | r + 1, h => by
    rw [evalStart, evalStart_eq dim r (by omega)]
    have h2 : (r + 1) * (r + 1 - 1) = r * (r - 1) + r * 2 := by
      cases r with
      | zero => rfl
      | succ r => simp only [Nat.add_sub_cancel]; ring
    rw [h2, Nat.add_mul_div_right _ _ (by decide)]
    have ha : r * (r - 1) / 2 ≤ r * dim :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
    have hm : (r + 1) * dim = r * dim + dim := by ring
    rw [hm]
    omega

theorem evalStart_succ (dim r : Nat) : evalStart dim (r + 1) = evalStart dim r + (dim - r) := by
  rw [evalStart]

theorem length_evalRow (dim i : Nat) : (evalRow dim i).length = dim - i := by simp [evalRow]

theorem evalStart_mono (dim a : Nat) : ∀ b, a ≤ b → evalStart dim a ≤ evalStart dim b
  | 0, h => by rw [Nat.le_zero.mp h]
  | b + 1, h => by
    by_cases hab : a = b + 1
    · rw [hab]
    · have := evalStart_mono dim a b (by omega)
      simp only [evalStart]; omega

theorem length_flatMap_evalRow (dim : Nat) :
    ∀ n, ((List.range n).flatMap (evalRow dim)).length = evalStart dim n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_evalRow dim n]
    simp [length_evalRow, evalStart]

/-- **Entry `k` of row `r` of the evaluations**, at `evalStart dim r + k`: `Ŵ_r(e_(r+k))`. -/
theorem nttEvals_getD (dim r k : Nat) (hr : r < dim) (hk : k < dim - r) :
    (nttEvals dim).getD (evalStart dim r + k) 0 = hatAt r (2 ^ (r + k)) := by
  suffices h : ∀ n, r < n → ((List.range n).flatMap (evalRow dim)).getD (evalStart dim r + k) 0 =
      hatAt r (2 ^ (r + k)) from h dim hr
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : r < n
    · rw [getD_append_left (by
        rw [length_flatMap_evalRow]
        have := evalStart_mono dim (r + 1) n h
        simp only [evalStart] at this; omega)]
      exact ih h
    · obtain rfl : r = n := by omega
      rw [getD_append_right (by rw [length_flatMap_evalRow]; omega),
        length_flatMap_evalRow, Nat.add_sub_cancel_left]
      simp [evalRow, List.getD_eq_getElem?_getD, hk]

/-- **The masked sum of row `r`'s first `n` entries past its first**, `r = dim - layer - 1`,
`n ≤ layer`, over the block's bits, is `hatAt r ((block mod 2^n)·2^(r+1))`. -/
theorem foldl_evals_eq (dim layer block n : Nat) (hdim : dim ≤ 63) (hl : layer < dim) (hn : n ≤ layer) :
    (List.range n).foldl (fun acc j ↦ if block.testBit j then
        acc + (nttEvals dim).getD (evalStart dim (dim - layer - 1) + 1 + j) 0 else acc) 0 =
      hatAt (dim - layer - 1) (block % 2 ^ n * 2 ^ (dim - layer)) := by
  rw [foldl_range_eq, zero_add,
    hatAt_shift _ _ n _ (by omega) (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hmap : ((List.range n).map fun j ↦ (nttEvals dim).getD (evalStart dim (dim - layer - 1) + 1 + j) 0) =
      (List.range n).map fun j ↦ (hatRow (dim - layer - 1)).getD (dim - layer + j) 0 := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj := List.mem_range.mp hj
    rw [Nat.add_assoc, nttEvals_getD _ _ _ (by omega) (by omega),
      hatAt_two_pow _ _ (by omega) (by omega)]
    congr 1; omega
  rw [hmap]
  refine spanSum_congr _ _ _ fun j hj ↦ ?_
  simp only [List.length_map, List.length_range] at hj
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

/-- **The masked sum of the row's `layer` entries past its first is the twiddle.** -/
theorem twiddleOf_evals (dim layer block : Nat) (hdim : dim ≤ 63) (hl : layer < dim)
    (hb : block < 2 ^ layer) :
    (List.range layer).foldl (fun acc j ↦ if block.testBit j then
        acc + (nttEvals dim).getD (evalStart dim (dim - layer - 1) + 1 + j) 0 else acc) 0 =
      twiddleOf dim layer block := by
  rw [foldl_evals_eq dim layer block layer hdim hl le_rfl, Nat.mod_eq_of_lt hb, twiddleOf]

end

end ProverAsm.Commit.X64
