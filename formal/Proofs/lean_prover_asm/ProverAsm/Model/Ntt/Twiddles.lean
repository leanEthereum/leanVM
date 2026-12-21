module

public import Spec.Prover.Ntt
public import Common.FieldLaws
public import Mathlib.Tactic.Ring

/-!
# The NTT's twiddles, as the Rust stores them

`AdditiveNttF64` (`crates/prover/pcs/src/ntt/twiddles.rs`) on the standard basis
`{1, x, …, x^(dim-1)}` (`standard`): the rows of `generate_evals_from_subspace`, row `i` the
subspace polynomial `s_i` at the basis elements `b_j`, `j ≥ i`, computed by
`s_{i+1}(b) = s_i(b)·(s_i(b) + s_i(b_i))` and then scaled so that its first entry is one; and per
row the byte tables, the subset sums of the row past its first entry over each byte of a block
index. `twiddle(layer, block)` is three table lookups below `2^24` and the subset sum
(`span_get`) above; `radix8` derives the seven twiddles of a radix-8 group from three.

`twiddle_eq` proves `twiddle(layer, block)` the specification's `hatAt i (block·2^(i+1))`, the
twiddle of block `block` of stage `i = dim - layer - 1`, and `radix8_eq` the radix-8 group's.
Field arithmetic is `K`'s, and the proofs use its field laws (`Common.FieldLaws`).

The rows are held as a list of rows; the Rust holds them end to end (`row(i)` starts after
`l + (l - 1) + … + (l - i + 1)` values).
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-! ## The model -/

/-- The standard basis, `F64(1 << i)` for `i < dim`. -/
def basisStd (dim : Nat) : List K := (List.range dim).map fun i ↦ K.ofBits (2 ^ i)

/-- Row `i` of `generate_evals_from_subspace` before its scaling: row `0` is the basis, and row
`i + 1` is `v·(v + first)` for each `v` of row `i` past its first entry `first`. -/
def rawRow (basis : List K) : Nat → List K
  | 0 => basis
  | i + 1 =>
    let r := rawRow basis i
    r.tail.map fun v ↦ v * (v + r.headD 0)

/-- The rows of `generate_evals_from_subspace`: each scaled by its first entry's inverse. -/
def evalRows (basis : List K) : List (List K) :=
  (List.range basis.length).map fun i ↦
    let r := rawRow basis i
    r.map (· * (r.headD 0)⁻¹)

/-- `span_get`: `Σ_j bit_j(idx)·basis[j]`, in order. -/
def spanGet (basis : List K) (idx : Nat) : K :=
  (List.range basis.length).foldl (fun acc j ↦ if idx.testBit j then acc + basis.getD j 0 else acc) 0

/-- A row's byte tables: table `k` holds, at `x < 256`, the subset sum over `x`'s bits of the row's
entries `1 + 8k .. 1 + 8k + 8` (fewer at the end of the row). -/
def tablesOf (row : List K) : Vector (Array K) 3 :=
  Vector.ofFn fun k ↦ Array.ofFn (n := 256) fun x ↦ spanGet (((row.drop 1).drop (8 * k.val)).take 8) x

/-- `AdditiveNttF64`: the rows and their byte tables. -/
structure AdditiveNtt where
  rows : List (List K)
  tables : List (Vector (Array K) 3)

namespace AdditiveNtt

/-- `new`. -/
def new (basis : List K) : AdditiveNtt :=
  ⟨evalRows basis, (evalRows basis).map tablesOf⟩

/-- `standard(dim)`, `dim ≤ 63`. -/
def standard (dim : Nat) : AdditiveNtt := new (basisStd dim)

/-- `log_domain_size`. -/
def logDomainSize (t : AdditiveNtt) : Nat := t.tables.length

/-- `twiddle(layer, block)`: below `2^24` three table lookups, `block & 255` and the next two bytes,
else the subset sum of row `log_domain_size - layer - 1` past its first entry. -/
def twiddle (t : AdditiveNtt) (layer block : Nat) : K :=
  let row := t.logDomainSize - layer - 1
  if block < 2 ^ 24 then
    let tb := t.tables.getD row (Vector.replicate 3 #[])
    tb[0].getD (block % 256) 0 + tb[1].getD ((block >>> 8) % 256) 0 +
      tb[2].getD ((block >>> 16) % 256) 0
  else spanGet ((t.rows.getD row []).drop 1) block

/-- `radix8(layer, block)`: the twiddles of layer `layer`, then `layer + 1` (one per half), then
`layer + 2` (one per quarter), from three lookups and the rows' entries `1` and `2`. -/
def radix8 (t : AdditiveNtt) (layer block : Nat) : Vector K 7 :=
  let l := t.logDomainSize
  let v1 := t.rows.getD (l - layer - 2) []
  let v2 := t.rows.getD (l - layer - 3) []
  let t0 := t.twiddle layer block
  let a := t.twiddle (layer + 1) (2 * block)
  let c := t.twiddle (layer + 2) (4 * block)
  let d := v1.getD 1 0
  let e0 := v2.getD 1 0
  let e1 := v2.getD 2 0
  #v[t0, a, a + d, c, c + e0, c + e1, c + e0 + e1]

end AdditiveNtt

/-! ## Subset sums -/

/-- The subset sum of `L` over the bits of `x`, from bit `0`. -/
def spanSum : List K → Nat → K
  | [], _ => 0
  | b :: L, x => (if x.testBit 0 then b else 0) + spanSum L (x >>> 1)

theorem spanSum_congr : ∀ (L : List K) (x y : Nat), (∀ j < L.length, x.testBit j = y.testBit j) →
    spanSum L x = spanSum L y
  | [], _, _, _ => rfl
  | b :: L, x, y, h => by
    have h0 := h 0 (by simp)
    rw [spanSum, spanSum, h0, spanSum_congr L (x >>> 1) (y >>> 1) fun j hj ↦ by
      simp only [Nat.testBit_shiftRight]
      rw [Nat.add_comm]
      exact h (j + 1) (by simp; omega)]

theorem spanSum_zero_of : ∀ (L : List K) (x : Nat), (∀ j < L.length, x.testBit j = false) →
    spanSum L x = 0
  | [], _, _ => rfl
  | b :: L, x, h => by
    rw [spanSum, h 0 (by simp), spanSum_zero_of L (x >>> 1) fun j hj ↦ by
      rw [Nat.testBit_shiftRight, Nat.add_comm]; exact h (j + 1) (by simp; omega)]
    simp

theorem spanSum_append : ∀ (L₁ L₂ : List K) (x : Nat),
    spanSum (L₁ ++ L₂) x = spanSum L₁ x + spanSum L₂ (x >>> L₁.length)
  | [], L₂, x => by simp [spanSum]
  | b :: L₁, L₂, x => by
    rw [List.cons_append, spanSum, spanSum, spanSum_append L₁ L₂, add_assoc, List.length_cons,
      ← Nat.shiftRight_add, Nat.add_comm 1]

theorem spanSum_take_drop (L : List K) (a x : Nat) :
    spanSum L x = spanSum (L.take a) x + spanSum (L.drop a) (x >>> a) := by
  by_cases h : a ≤ L.length
  · conv => lhs; rw [← List.take_append_drop a L]
    rw [spanSum_append, List.length_take, Nat.min_eq_left h]
  · rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega), spanSum, add_zero]

/-- A foldl over `0..n` adding `g j` where bit `j` of `x` is set is the subset sum of the `g j`. -/
theorem foldl_range_eq (g : Nat → K) (x : Nat) : ∀ (n : Nat) (acc : K),
    (List.range n).foldl (fun acc j ↦ if x.testBit j then acc + g j else acc) acc =
      acc + spanSum ((List.range n).map g) x
  | 0, acc => by simp [spanSum]
  | n + 1, acc => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq g x n, List.map_append, spanSum_append]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.length_map,
      List.length_range, spanSum, Nat.testBit_shiftRight, add_zero]
    split <;> simp [add_assoc]

theorem spanGet_eq (L : List K) (x : Nat) : spanGet L x = spanSum L x := by
  rw [spanGet, foldl_range_eq, zero_add]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

/-! ## The rows are the specification's -/

theorem size_vanRow : ∀ c, (vanRow c).size = 64
  | 0 => by simp [vanRow]
  | c + 1 => by simp [vanRow, size_vanRow c]

theorem vanRow_succ_getD (c m : Nat) (hm : m < 64) :
    (vanRow (c + 1)).getD m 0 =
      (vanRow c).getD m 0 * (vanRow c).getD m 0 + (vanRow c).getD c 0 * (vanRow c).getD m 0 := by
  have hs := size_vanRow c
  simp [vanRow, Array.getD_eq_getD_getElem?, hs, hm]

theorem length_rawRow (dim : Nat) : ∀ i, (rawRow (basisStd dim) i).length = dim - i
  | 0 => by simp [rawRow, basisStd]
  | i + 1 => by simp [rawRow, length_rawRow dim i]; omega

/-- **Row `i` before its scaling is `vanRow i` from entry `i` on.** -/
theorem rawRow_getD (dim : Nat) (hdim : dim ≤ 64) :
    ∀ i k, i + k < dim → (rawRow (basisStd dim) i).getD k 0 = (vanRow i).getD (i + k) 0
  | 0, k, h => by
    simp [rawRow, basisStd, vanRow, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?,
      show k < 64 by omega, List.getElem?_range (show k < dim by omega)]
  | i + 1, k, h => by
    have hl := length_rawRow dim i
    have hk : k + 1 < (rawRow (basisStd dim) i).length := by omega
    have h0 : 0 < (rawRow (basisStd dim) i).length := by omega
    have e1 := rawRow_getD dim hdim i (k + 1) (by omega)
    have e0 := rawRow_getD dim hdim i 0 (by omega)
    rw [vanRow_succ_getD _ _ (by omega), show i + 1 + k = i + (k + 1) by omega, ← e1, Nat.add_zero] at *
    rw [← e0]
    simp only [rawRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_tail,
      List.headD_eq_head?_getD, List.head?_eq_getElem?]
    rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem h0]
    simp only [Option.map_some, Option.getD_some]
    ring

/-- `hatTable`'s row `c < 64` is `hatRow c`. -/
theorem hatTable_getD (c : Nat) (hc : c < 64) : hatTable.getD c #[] = hatRow c := by
  simp [hatTable, Array.getD_eq_getD_getElem?, hc]

theorem size_hatRow (c : Nat) : (hatRow c).size = 64 := by simp [hatRow, size_vanRow]

theorem hatRow_getD (c m : Nat) (hm : m < 64) :
    (hatRow c).getD m 0 = (vanRow c).getD m 0 * ((vanRow c).getD c 0)⁻¹ := by
  simp [hatRow, Array.getD_eq_getD_getElem?, size_vanRow, hm]

/-- **Row `i` of the Rust, past its first entry, is `Ŵ_i` at `b_{i+1+j}`.** -/
theorem evalRow_drop (dim : Nat) (hdim : dim ≤ 64) (i : Nat) (hi : i < dim) :
    (((evalRows (basisStd dim)).getD i []).drop 1) =
      (List.range (dim - i - 1)).map fun j ↦ (hatRow i).getD (i + 1 + j) 0 := by
  have hlen : (basisStd dim).length = dim := by simp [basisStd]
  have hl := length_rawRow dim i
  apply List.ext_getElem
  · simp [evalRows, List.getD_eq_getElem?_getD, hlen, hi, hl]
  · intro j h1 h2
    have hj : j < dim - i - 1 := by simpa using h2
    have h0 : 0 < (rawRow (basisStd dim) i).length := by omega
    have hj1 : j + 1 < (rawRow (basisStd dim) i).length := by omega
    have hj1' : 1 + j < (rawRow (basisStd dim) i).length := by omega
    have e1 := rawRow_getD dim hdim i (1 + j) (by omega)
    have e0 := rawRow_getD dim hdim i 0 (by omega)
    simp only [List.getD_eq_getElem?_getD] at e1 e0
    rw [List.getElem?_eq_getElem hj1', Option.getD_some] at e1
    rw [List.getElem?_eq_getElem h0, Option.getD_some, Nat.add_zero] at e0
    simp only [evalRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      hlen, hi, Option.map_some, Option.getD_some, List.getElem_drop,
      List.getElem_map, List.getElem_range, List.headD_eq_head?_getD, List.head?_eq_getElem?,
      List.getElem?_eq_getElem h0]
    rw [hatRow_getD _ _ (by omega), show i + 1 + j = i + (1 + j) by omega, ← e1, ← e0]

/-! ## The twiddles are the specification's -/

/-- `hatAt` is the subset sum of the row of `hatTable`. -/
theorem hatAt_eq (c n : Nat) (hc : c < 64) :
    hatAt c n = spanSum ((List.range 64).map fun m ↦ (hatRow c).getD m 0) n := by
  rw [hatAt, hatTable_getD c hc, foldl_range_eq, zero_add]

/-- **`Ŵ_i` at block `block` of stage `i` is the subset sum of row `i` past entry `i`.** -/
theorem hatAt_block (dim : Nat) (hdim : dim ≤ 64) (i block : Nat) (hi : i < dim)
    (hb : block < 2 ^ (dim - i - 1)) :
    hatAt i (block * 2 ^ (i + 1)) =
      spanSum ((List.range (dim - i - 1)).map fun j ↦ (hatRow i).getD (i + 1 + j) 0) block := by
  rw [hatAt_eq i _ (by omega), spanSum_take_drop _ (i + 1)]
  rw [spanSum_zero_of _ _ (fun j hj ↦ by
    simp only [List.length_take, List.length_map, List.length_range] at hj
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega), zero_add]
  have hs : (block * 2 ^ (i + 1)) >>> (i + 1) = block := by
    rw [← Nat.shiftLeft_eq, Nat.shiftLeft_shiftRight]
  have hz : block >>> (dim - i - 1) = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hb]
  rw [hs, spanSum_take_drop _ (dim - i - 1) block, hz,
    spanSum_zero_of _ 0 (fun j _ ↦ Nat.zero_testBit j), add_zero]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp [List.getElem_take, List.getElem_drop]

/-- The subset sum of a list, read through its bytes: the first three bytes' subset sums over the
lists' first `24` entries, for an index below `2^24`. -/
theorem spanSum_bytes (M : List K) (b : Nat) (hb : b < 2 ^ 24) :
    spanSum M b = spanSum (M.take 8) (b % 256) + spanSum ((M.drop 8).take 8) ((b >>> 8) % 256) +
      spanSum ((M.drop 16).take 8) ((b >>> 16) % 256) := by
  have hmod : ∀ (L : List K) (x : Nat), L.length ≤ 8 → spanSum L (x % 256) = spanSum L x :=
    fun L x hL ↦ spanSum_congr L _ _ fun j hj ↦ by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]; simp; omega
  rw [hmod _ _ (by simp), hmod _ _ (by simp), hmod _ _ (by simp)]
  rw [spanSum_take_drop M 8, spanSum_take_drop (M.drop 8) 8, spanSum_take_drop ((M.drop 8).drop 8) 8,
    spanSum_zero_of (((M.drop 8).drop 8).drop 8) _ (fun j _ ↦ by
      rw [← Nat.shiftRight_add, ← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (by simpa using hb)]
      simp),
    List.drop_drop, ← Nat.shiftRight_add]
  ring

/-- `twiddle(layer, block)` is the subset sum of its row past the first entry, for any block: the
byte tables are its bytes' subset sums. -/
theorem twiddle_spanSum (dim layer block : Nat) (hl : layer < dim) :
    (AdditiveNtt.standard dim).twiddle layer block =
      spanSum (((evalRows (basisStd dim)).getD (dim - layer - 1) []).drop 1) block := by
  have hlen : (basisStd dim).length = dim := by simp [basisStd]
  have hrows : (AdditiveNtt.standard dim).logDomainSize = dim := by
    simp [AdditiveNtt.standard, AdditiveNtt.new, AdditiveNtt.logDomainSize, evalRows, hlen]
  have hi : dim - layer - 1 < dim := by omega
  simp only [AdditiveNtt.twiddle, hrows]
  split
  · rename_i h24
    have htb : (AdditiveNtt.standard dim).tables.getD (dim - layer - 1) (Vector.replicate 3 #[]) =
        tablesOf ((evalRows (basisStd dim)).getD (dim - layer - 1) []) := by
      simp [AdditiveNtt.standard, AdditiveNtt.new, List.getD_eq_getElem?_getD, evalRows, hlen, hi]
    simp only [htb]
    rw [spanSum_bytes _ _ h24]
    simp [tablesOf, Array.getD_eq_getD_getElem?, Nat.mod_lt, spanGet_eq]
  · rw [spanGet_eq]
    rfl

/-- **`twiddle(layer, block)` of `standard(dim)` is the specification's**: `hatAt i (block·2^(i+1))`,
`i = dim - layer - 1`, for `layer < dim ≤ 63` and `block < 2^layer`. -/
theorem twiddle_eq (dim layer block : Nat) (hdim : dim ≤ 63) (hl : layer < dim)
    (hb : block < 2 ^ layer) :
    (AdditiveNtt.standard dim).twiddle layer block =
      hatAt (dim - layer - 1) (block * 2 ^ (dim - layer - 1 + 1)) := by
  have hi : dim - layer - 1 < dim := by omega
  have hb' : block < 2 ^ (dim - (dim - layer - 1) - 1) := by
    rwa [show dim - (dim - layer - 1) - 1 = layer by omega]
  rw [hatAt_block dim (by omega) _ block hi hb', ← evalRow_drop dim (by omega) (dim - layer - 1) hi,
    twiddle_spanSum dim layer block hl]

/-- **The stage's twiddles are `twiddle`'s**: block `b` of stage `i` of a transform on `2^dim`
positions is `twiddle(dim - i - 1, b)`. -/
theorem stageTwiddles_eq (dim i : Nat) (hdim : dim ≤ 63) (hi : i < dim) (b : Nat)
    (hb : b < 2 ^ (dim - (i + 1))) :
    (stageTwiddles dim i).getD b 0 = (AdditiveNtt.standard dim).twiddle (dim - i - 1) b := by
  rw [twiddle_eq dim (dim - i - 1) b hdim (by omega) (by rwa [show dim - i - 1 = dim - (i + 1) by omega]),
    show dim - (dim - i - 1) - 1 = i by omega]
  simp [stageTwiddles, Array.getD_eq_getD_getElem?, hb]

theorem length_evalRow (dim i : Nat) (hi : i < dim) :
    ((evalRows (basisStd dim)).getD i []).length = dim - i := by
  have hlen : (basisStd dim).length = dim := by simp [basisStd]
  simp [evalRows, List.getD_eq_getElem?_getD, hlen, hi, length_rawRow]

theorem drop_eq_getD_cons (v : List K) (n : Nat) (h : n < v.length) :
    v.drop n = v.getD n 0 :: v.drop (n + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

theorem spanSum_cons_bit (x : K) (rest : List K) (b c : Nat) (hc : c < 2) :
    spanSum (x :: rest) (2 * b + c) = (if c = 1 then x else 0) + spanSum rest b := by
  have h1 : (2 * b + c).testBit 0 = decide (c = 1) := by
    rw [Nat.testBit_zero]; congr 1; apply propext; omega
  have h2 : (2 * b + c) >>> 1 = b := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [spanSum, h1, h2]
  by_cases h : c = 1 <;> simp [h]

/-- **`radix8(layer, block)` is the seven twiddles of the radix-8 group**: `twiddle(layer, block)`,
then `twiddle(layer + 1, ·)` of its two halves, then `twiddle(layer + 2, ·)` of its four quarters. -/
theorem radix8_eq (dim layer block : Nat) (hl : layer + 3 ≤ dim) :
    (AdditiveNtt.standard dim).radix8 layer block =
      #v[(AdditiveNtt.standard dim).twiddle layer block,
        (AdditiveNtt.standard dim).twiddle (layer + 1) (2 * block),
        (AdditiveNtt.standard dim).twiddle (layer + 1) (2 * block + 1),
        (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * block),
        (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * block + 1),
        (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * block + 2),
        (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * block + 3)] := by
  have hlen : (basisStd dim).length = dim := by simp [basisStd]
  have hrows : (AdditiveNtt.standard dim).logDomainSize = dim := by
    simp [AdditiveNtt.standard, AdditiveNtt.new, AdditiveNtt.logDomainSize, evalRows, hlen]
  have hstd : (AdditiveNtt.standard dim).rows = evalRows (basisStd dim) := rfl
  set v1 := (evalRows (basisStd dim)).getD (dim - layer - 2) []
  set v2 := (evalRows (basisStd dim)).getD (dim - layer - 3) []
  have hv1 : v1.drop 1 = v1.getD 1 0 :: v1.drop 2 :=
    drop_eq_getD_cons _ _ (by rw [length_evalRow _ _ (by omega)]; omega)
  have hv2 : v2.drop 1 = v2.getD 1 0 :: v2.getD 2 0 :: v2.drop 3 := by
    rw [drop_eq_getD_cons _ 1 (by rw [length_evalRow _ _ (by omega)]; omega),
      drop_eq_getD_cons _ 2 (by rw [length_evalRow _ _ (by omega)]; omega)]
  have t1 : ∀ c, c < 2 → (AdditiveNtt.standard dim).twiddle (layer + 1) (2 * block + c) =
      (if c = 1 then v1.getD 1 0 else 0) + spanSum (v1.drop 2) block := fun c hc ↦ by
    rw [twiddle_spanSum dim _ _ (by omega), show dim - (layer + 1) - 1 = dim - layer - 2 by omega,
      hv1, spanSum_cons_bit _ _ _ _ hc]
  have t2 : ∀ c, c < 4 → (AdditiveNtt.standard dim).twiddle (layer + 2) (4 * block + c) =
      (if c % 2 = 1 then v2.getD 1 0 else 0) + ((if c / 2 = 1 then v2.getD 2 0 else 0) +
        spanSum (v2.drop 3) block) := fun c hc ↦ by
    rw [twiddle_spanSum dim _ _ (by omega), show dim - (layer + 2) - 1 = dim - layer - 3 by omega,
      hv2, show 4 * block + c = 2 * (2 * block + c / 2) + c % 2 by omega,
      spanSum_cons_bit _ _ _ _ (Nat.mod_lt _ (by decide)), spanSum_cons_bit _ _ _ _ (by omega)]
  have e1 := t1 0 (by decide)
  have e2 := t1 1 (by decide)
  have e3 := t2 0 (by decide)
  have e4 := t2 1 (by decide)
  have e5 := t2 2 (by decide)
  have e6 := t2 3 (by decide)
  simp only [Nat.add_zero] at e1 e3
  simp only [AdditiveNtt.radix8, hrows, hstd]
  rw [e1, e2, e3, e4, e5, e6]
  simp only [Nat.reduceMod, Nat.reduceDiv, ↓reduceIte, zero_add, Nat.one_mod, Nat.zero_mod,
    Nat.zero_div, Nat.reduceEqDiff]
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 3, _ =>
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  | 2, _ | 4, _ | 5, _ | 6, _ =>
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
    ring

end ProverAsm.Model.Ntt

end
