module

public import ProverAsm.Mle.Loop
public import Spec.Prover.Mle
public import Common.FieldLaws
public import ProverAsm.FieldE.Batch
import Mathlib.Tactic.Ring

/-!
# The equality tables of `multilinear.rs`

Rust-shaped models of `eq_eval`, `fill_eq_doubling`, `fill_eq_table`, `eq_table` and
`eq_table_serial` (`crates/prover/primitives/src/multilinear.rs`), each proved equal to the
specification's `eqEval` and `eqTable` (`Spec/Prover/Mle.lean`).

Every table is read through its entries' closed form `eqWeight point i`, the product over the
coordinates of `point_k` or `1 + point_k` by bit `k` of `i` (`eqTable_eq`). The weights of a
concatenated point are a tensor product (`eqWeight_append`): one level of `fill_eq_doubling` is the
last coordinate's factor (`doublingLevel_eq`), and `fill_eq_table`'s parallel pass the product of
a low and a high table (`tensorFill_value`).

The products are `gf2_64x3.rs`'s, the field library's models on the elements' words (`F192.ofE`):
`F192 * F192` is `FieldE.mul` (`mulE`, `mulE_eq`) and `mul4` is `FieldE.mul4`, `E`'s product in each
lane (`mul4_apply`). A fresh `filled_vec` is `uninit`: the fills are proved to
write every entry they return, whatever the buffer held before (`fillEqTable_eq` holds for any
`out`).
-/

namespace ProverAsm.Mle

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## The equality weights -/

/-- The entry `i` of `eq(point, ·)`: `Π_k (point_k if bit k of i is set, else 1 + point_k)`, the
first coordinate bit `0`. -/
def eqWeight : List E → Nat → E
  | [], _ => 1
  | r :: rs, i => (if i % 2 = 1 then r else 1 + r) * eqWeight rs (i / 2)

/-- **The weights of a concatenated point are a tensor product.** -/
theorem eqWeight_append (a b : List E) (i : Nat) :
    eqWeight (a ++ b) i = eqWeight a (i % 2 ^ a.length) * eqWeight b (i / 2 ^ a.length) := by
  induction a generalizing i with
  | nil => simp [eqWeight]
  | cons r rs ih =>
    rw [List.cons_append, eqWeight, ih, eqWeight, List.length_cons, pow_succ', Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, mul_assoc]

theorem eqWeight_singleton (r : E) (i : Nat) :
    eqWeight [r] i = if i % 2 = 1 then r else 1 + r := by
  rw [eqWeight, eqWeight, mul_one]

theorem eqTable_concat (p : List E) (x : E) :
    eqTable (p ++ [x]) = (eqTable p).map (· * (1 + x)) ++ (eqTable p).map (· * x) := by
  simp only [eqTable, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The specification's `eqTable` in closed form.** -/
theorem eqTable_eq (p : List E) :
    eqTable p = Array.ofFn (n := 2 ^ p.length) fun i ↦ eqWeight p i := by
  induction p using List.reverseRecOn with
  | nil =>
    apply Array.ext
    · simp [eqTable]
    · intro i h1 h2
      simp only [eqTable, List.foldl_nil, List.length_nil, pow_zero, Array.size_ofFn] at h1 h2 ⊢
      obtain rfl : i = 0 := by omega
      simp [eqWeight]
  | append_singleton p x ih =>
    rw [eqTable_concat, ih]
    apply Array.ext
    · simp [pow_succ]; omega
    · intro i h1 h2
      simp only [Array.size_append, Array.size_map, Array.size_ofFn] at h1
      simp only [Array.getElem_append, Array.getElem_map, Array.getElem_ofFn, Array.size_map,
        Array.size_ofFn]
      rw [eqWeight_append, eqWeight_singleton]
      by_cases h : i < 2 ^ p.length
      · simp only [h, ↓reduceDIte, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.reduceMod,
          Nat.zero_ne_one, ↓reduceIte]
      · have hlo : 2 ^ p.length ≤ i := by omega
        have hdiv : i / 2 ^ p.length = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        have hmod : i % 2 ^ p.length = i - 2 ^ p.length := by
          rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]
        simp only [h, ↓reduceDIte, hdiv, hmod, Nat.reduceMod, ↓reduceIte]

theorem eqTable_size (p : List E) : (eqTable p).size = 2 ^ p.length := by
  rw [eqTable_eq, Array.size_ofFn]

theorem eqTable_getD (p : List E) {i : Nat} (h : i < 2 ^ p.length) :
    (eqTable p).getD i 0 = eqWeight p i := by
  rw [eqTable_eq, getD_ofFn _ _ h]

/-! ## The products -/

/-- An element's three limbs as the field library's `F192` words. -/
def F192.ofE (x : E) : FieldE.F192 := ⟨x.c0.lane.toBitVec, x.c1.lane.toBitVec, x.c2.lane.toBitVec⟩

@[simp] theorem F192.toE_ofE (x : E) : (F192.ofE x).toE = x := rfl

/-- `F192 * F192` (`impl Mul`): the field library's model of `x86_64::mul_unreduced` and its
reduction. -/
def mulE (a b : E) : E := (FieldE.mul (F192.ofE a) (F192.ofE b)).toE

/-- **`F192`'s product is `E`'s.** -/
theorem mulE_eq (a b : E) : mulE a b = a * b := by
  rw [mulE, FieldE.toE_mul, F192.toE_ofE, F192.toE_ofE]

theorem mulE_fun : mulE = (· * ·) := funext₂ mulE_eq

/-! ## `eq_eval` -/

/-- `eq_eval(r, x)`: `r.iter().zip(x).map(|(&ri, &xi)| ONE + ri + xi).product()`. -/
def eqEvalM (r x : List E) : E :=
  (List.zipWith (fun ri xi ↦ 1 + ri + xi) r x).foldl mulE 1

/-- **`eq_eval` is the specification's `eqEval`.** -/
theorem eqEvalM_eq (r x : List E) : eqEvalM r x = eqEval r x := by
  rw [eqEvalM, mulE_fun]
  rfl

/-! ## `fill_eq_doubling` -/

/-- `mul4(a, b)` on four lanes `l < 4`: the field library's model of `gf2_64x3.rs`'s `mul4`
(`mul2` on each half, on the pinned tier). -/
def mul4 (a b : Nat → E) : Nat → E := fun l ↦
  (FieldE.mul4 (fun i ↦ F192.ofE (a i)) (fun i ↦ F192.ofE (b i)) ⟨l % 4, Nat.mod_lt _ (by decide)⟩).toE

/-- **`mul4` is `E`'s product in each lane.** -/
theorem mul4_apply (a b : Nat → E) {l : Nat} (hl : l < 4) : mul4 a b l = a l * b l := by
  rw [mul4, FieldE.toE_mul4, F192.toE_ofE, F192.toE_ofE]
  simp only [Nat.mod_eq_of_lt hl]

/-- A store reads its values only at the offsets it writes. -/
theorem writeRange_congr {α : Type} (b : Buf α) (s n : Nat) {f g : Nat → α}
    (h : ∀ o < n, f o = g o) : writeRange b s n f = writeRange b s n g := by
  funext x
  simp only [writeRange]
  split_ifs with hx
  · exact h _ (by omega)
  · rfl

/-- `fill_eq_doubling`'s body on the four-element block `q` of level `half`: `l = lo[4q..4q+4]`,
`p = mul4([rk; 4], l)`, `hi[4q..4q+4] = p`, then `l += p`. -/
def doublingBlock (rk : E) (half q : Nat) (out : Buf E) : Buf E :=
  let l : Nat → E := fun lane ↦ out (4 * q + lane)
  let p := mul4 (fun _ ↦ rk) l
  let out := writeRange out (half + 4 * q) 4 p
  writeRange out (4 * q) 4 fun lane ↦ l lane + p lane

/-- `fill_eq_doubling`'s body on a tail element `j` of level `half`: `p = lo[j]·rk`, `hi[j] = p`,
then `lo[j] += p`. -/
def doublingTail (rk : E) (half j : Nat) (out : Buf E) : Buf E :=
  let l := out j
  let p := mulE l rk
  Function.update (Function.update out (half + j) p) j (l + p)

/-- Level `i` of `fill_eq_doubling`, with coordinate `rk`: `half = 2^i`, the blocks of four of
`lo = out[..half]` (`as_chunks_mut::<4>`), then its tail. -/
def doublingLevel (rk : E) (i : Nat) (out : Buf E) : Buf E :=
  let half := 2 ^ i
  let out := forRange (half / 4) (doublingBlock rk half) out
  forRange (half % 4) (fun t ↦ doublingTail rk half (4 * (half / 4) + t)) out

/-- The levels `i, i + 1, …` of `fill_eq_doubling` (`r.iter().enumerate()`). -/
def doublingLevels : List E → Nat → Buf E → Buf E
  | [], _, out => out
  | rk :: rs, i, out => doublingLevels rs (i + 1) (doublingLevel rk i out)

/-- `fill_eq_doubling(r, seed, out)`: `out[0] = seed`, then one level per coordinate. -/
def fillEqDoubling (r : List E) (seed : E) (out : Buf E) : Buf E :=
  doublingLevels r 0 (Function.update out 0 seed)

/-- A level after its first `k` elements: `lo[x] = old[x]·(1 + rk)` and `hi[x] = old[x]·rk` for
`x < k`, the rest as before. -/
def levelPartial (old : Buf E) (rk : E) (half k : Nat) : Buf E := fun x ↦
  if x < k then old x + old x * rk
  else if half ≤ x ∧ x < half + k then old (x - half) * rk
  else old x

private theorem levelPartial_zero (old : Buf E) (rk : E) (half : Nat) :
    levelPartial old rk half 0 = old := by
  funext x
  simp only [levelPartial]
  split_ifs <;> first | omega | rfl

private theorem levelPartial_tail (old : Buf E) (rk : E) {half k : Nat} (hk : k < half) :
    doublingTail rk half k (levelPartial old rk half k) = levelPartial old rk half (k + 1) := by
  have hkk : levelPartial old rk half k k = old k := by
    simp only [levelPartial]
    split_ifs <;> first | omega | rfl
  funext x
  simp only [doublingTail, mulE_eq]
  rw [hkk]
  simp only [Function.update_apply, levelPartial]
  split_ifs <;> first | omega | rfl | (subst_vars; simp)

private theorem levelPartial_block (old : Buf E) (rk : E) {half q : Nat} (hq : 4 * q + 4 ≤ half) :
    doublingBlock rk half q (levelPartial old rk half (4 * q)) =
      levelPartial old rk half (4 * q + 4) := by
  have hblock : ∀ out : Buf E, doublingBlock rk half q out =
      writeRange (writeRange out (half + 4 * q) 4 fun lane ↦ rk * out (4 * q + lane)) (4 * q) 4
        fun lane ↦ out (4 * q + lane) + rk * out (4 * q + lane) := by
    intro out
    simp only [doublingBlock]
    rw [writeRange_congr _ _ _ fun o ho ↦ mul4_apply _ _ ho]
    exact writeRange_congr _ _ _ fun o ho ↦ by rw [mul4_apply _ _ ho]
  funext x
  rw [hblock]
  simp only [writeRange, levelPartial]
  split_ifs <;>
    first
    | omega
    | (rw [show 4 * q + (x - 4 * q) = x by omega]; ring)
    | (rw [show 4 * q + (x - (half + 4 * q)) = x - half by omega]; ring)
    | rfl

private theorem doublingBlocks_eq (old : Buf E) (rk : E) (half : Nat) :
    ∀ m, 4 * m ≤ half →
      forRange m (doublingBlock rk half) old = levelPartial old rk half (4 * m) := by
  intro m
  induction m with
  | zero => intro _; rw [forRange_zero, Nat.mul_zero, levelPartial_zero]
  | succ m ih =>
    intro hm
    rw [Nat.mul_succ] at hm ⊢
    rw [forRange_succ, ih (by omega), levelPartial_block old rk hm]

private theorem doublingTails_eq (old : Buf E) (rk : E) (half k : Nat) :
    ∀ t, k + t ≤ half →
      forRange t (fun t ↦ doublingTail rk half (k + t)) (levelPartial old rk half k) =
        levelPartial old rk half (k + t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [forRange_succ, ih (by omega), levelPartial_tail old rk (by omega), Nat.add_assoc]

/-- A level is the whole of `levelPartial`. -/
theorem doublingLevel_eq (rk : E) (i : Nat) (old : Buf E) :
    doublingLevel rk i old = levelPartial old rk (2 ^ i) (2 ^ i) := by
  have hsplit : 4 * (2 ^ i / 4) + 2 ^ i % 4 = 2 ^ i := Nat.div_add_mod _ _
  rw [doublingLevel, doublingBlocks_eq old rk _ _ (by omega),
    doublingTails_eq old rk _ _ _ (by omega), hsplit]

/-- **A level adds the last coordinate's factor.** -/
theorem levelPartial_weights (old : Buf E) (rk seed : E) (p : List E)
    (hold : ∀ x < 2 ^ p.length, old x = seed * eqWeight p x) :
    ∀ x < 2 ^ (p ++ [rk]).length,
      levelPartial old rk (2 ^ p.length) (2 ^ p.length) x = seed * eqWeight (p ++ [rk]) x := by
  intro x hx
  rw [List.length_append, List.length_singleton, pow_succ] at hx
  rw [eqWeight_append, eqWeight_singleton]
  by_cases h1 : x < 2 ^ p.length
  · simp only [levelPartial, h1, ↓reduceIte]
    rw [hold x h1, Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1]
    simp only [Nat.reduceMod, Nat.zero_ne_one, ↓reduceIte]
    ring
  · have h2 : 2 ^ p.length ≤ x ∧ x < 2 ^ p.length + 2 ^ p.length := ⟨by omega, by omega⟩
    have hdiv : x / 2 ^ p.length = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hmod : x % 2 ^ p.length = x - 2 ^ p.length := by
      rw [Nat.mod_eq_sub_mod h2.1, Nat.mod_eq_of_lt (by omega)]
    simp only [levelPartial, h1, h2, and_self, ↓reduceIte]
    rw [hold _ (by omega), hdiv, hmod]
    simp only [Nat.reduceMod, ↓reduceIte]
    ring

theorem doublingLevels_eq (seed : E) :
    ∀ (rs p : List E) (old : Buf E), (∀ x < 2 ^ p.length, old x = seed * eqWeight p x) →
      ∀ x < 2 ^ (p ++ rs).length, doublingLevels rs p.length old x = seed * eqWeight (p ++ rs) x := by
  intro rs
  induction rs with
  | nil =>
    intro p old hold x hx
    rw [doublingLevels]
    simp only [List.append_nil] at hx ⊢
    exact hold x hx
  | cons rk rs ih =>
    intro p old hold x hx
    have hlev := levelPartial_weights old rk seed p hold
    rw [← doublingLevel_eq] at hlev
    have h := ih (p ++ [rk]) _ hlev x (by simpa using hx)
    rw [List.append_assoc, List.singleton_append] at h
    rw [doublingLevels, ← h, List.length_append, List.length_singleton]

/-- **`fill_eq_doubling` fills `seed · eq(r, ·)`.** -/
theorem fillEqDoubling_eq (r : List E) (seed : E) (out : Buf E) :
    ∀ x < 2 ^ r.length, fillEqDoubling r seed out x = seed * eqWeight r x := by
  have h := doublingLevels_eq seed r [] (Function.update out 0 seed) (by
    intro x hx
    obtain rfl : x = 0 := by simpa using hx
    simp [eqWeight])
  intro x hx
  have hx' := h x (by simpa using hx)
  simpa [fillEqDoubling] using hx'

/-! ## `fill_eq_table` -/

/-- `EQ_PAR_LEN`: tables below this size are built by `fill_eq_doubling`. -/
def eqParLen : Nat := 2 ^ 16

/-- `EQ_LOW_VARS`: the coordinates of the low factor of a large table. -/
def eqLowVars : Nat := 10

/-- `parallel::recommended_chunk_size(n)` on a pool of `threads` workers:
`n.div_ceil(threads · 32).max(64).min(n.max(1))`. -/
def recommendedChunkSize (threads n : Nat) : Nat :=
  min (max ((n + threads * 32 - 1) / (threads * 32)) 64) (max n 1)

theorem recommendedChunkSize_pos (threads n : Nat) : 0 < recommendedChunkSize threads n := by
  simp only [recommendedChunkSize]
  omega

/-- The contents of a fresh `filled_vec` before its fill writes it. -/
def uninit : Buf E := fun _ ↦ 0

/-- One row of `fill_eq_table`'s parallel pass, at `out[base..]`: per block `q` of four,
`mul4([w; 4], low[4q..4q+4])`. -/
def tensorRow (low : Array E) (w : E) (base : Nat) (out : Buf E) : Buf E :=
  forRange (low.size / 4)
    (fun q out ↦ writeRange out (base + q * 4) 4
      (mul4 (fun _ ↦ w) fun lane ↦ low.getD (4 * q + lane) 0)) out

/-- The rows of chunk `c` of `fill_eq_table`'s parallel pass (`chunks_mut` with `rows ·
low.len()` entries a chunk): `chunk.chunks_exact_mut(low.len())` zipped with `high[c·rows..]`. -/
def tensorChunk (low high : Array E) (rows outLen c : Nat) (out : Buf E) : Buf E :=
  let chunkLen := rows * low.size
  let len := min chunkLen (outLen - c * chunkLen)
  forRange (min (len / low.size) (high.size - c * rows))
    (fun j out ↦ tensorRow low (high.getD (c * rows + j) 0) (c * chunkLen + j * low.size) out) out

/-- `fill_eq_table`'s parallel pass, its chunks as a sequential loop:
`out[h·2^L + l] = high[h]·low[l]`. -/
def tensorFill (low high : Array E) (rows outLen : Nat) (out : Buf E) : Buf E :=
  let chunkLen := rows * low.size
  forRange ((outLen + chunkLen - 1) / chunkLen) (tensorChunk low high rows outLen) out

private theorem lt_pow_of_not_lt {n : Nat} (h : ¬ 2 ^ n < eqParLen) : 16 ≤ n := by
  by_contra hn
  exact h (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- `fill_eq_table(r, seed, out)` on a pool of `threads` workers: `fill_eq_doubling` below
`EQ_PAR_LEN`; above, the tensor product of `low = eq_table(r[..10])` and
`high = seed·eq(r[10..])`. -/
def fillEqTable (threads : Nat) (r : List E) (seed : E) (out : Buf E) : Buf E :=
  if h : 2 ^ r.length < eqParLen then fillEqDoubling r seed out
  else
    let low := Array.ofFn (n := 2 ^ (r.take eqLowVars).length)
      fun i ↦ fillEqTable threads (r.take eqLowVars) 1 uninit i
    let high := Array.ofFn (n := 2 ^ (r.drop eqLowVars).length)
      fun i ↦ fillEqTable threads (r.drop eqLowVars) seed uninit i
    tensorFill low high (recommendedChunkSize threads high.size) (2 ^ r.length) out
termination_by r.length
decreasing_by
  all_goals
    have := lt_pow_of_not_lt h
    simp only [List.length_take, List.length_drop, eqLowVars]
    omega

/-- `eq_table(r)`: `filled_vec(2^|r|, |eq| fill_eq_table(r, ONE, eq))`. -/
def eqTableM (threads : Nat) (r : List E) : Array E :=
  Array.ofFn (n := 2 ^ r.length) fun i ↦ fillEqTable threads r 1 uninit i

/-- `eq_table_serial(r)`: `filled_vec(2^|r|, |eq| fill_eq_doubling(r, ONE, eq))`. -/
def eqTableSerial (r : List E) : Array E :=
  Array.ofFn (n := 2 ^ r.length) fun i ↦ fillEqDoubling r 1 uninit i

/-! ### The parallel pass -/

private theorem tensorRow_frame (low : Array E) (w : E) (base : Nat) (out : Buf E) (x : Nat)
    (hx : x < base ∨ base + low.size / 4 * 4 ≤ x) : tensorRow low w base out x = out x :=
  forRange_frame _ base 4 (fun j b y hy ↦ writeRange_frame base 4 4 le_rfl
    (fun q ↦ mul4 (fun _ ↦ w) fun lane ↦ low.getD (4 * q + lane) 0) j b y hy) out _ x hx

private theorem tensorRow_value (low : Array E) (w : E) (base : Nat) (out : Buf E) {o : Nat}
    (h4 : 4 ∣ low.size) (ho : o < low.size) :
    tensorRow low w base out (base + o) = w * low.getD o 0 := by
  have hv := forRange_value_div (fun q out ↦ writeRange out (base + q * 4) 4
      (mul4 (fun _ ↦ w) fun lane ↦ low.getD (4 * q + lane) 0)) base 4 (fun _ ↦ 4)
    (fun q lane ↦ w * low.getD (4 * q + lane) 0) (fun _ ↦ le_rfl)
    (fun j b y hy ↦ writeRange_frame base 4 4 le_rfl
      (fun q ↦ mul4 (fun _ ↦ w) fun lane ↦ low.getD (4 * q + lane) 0) j b y hy)
    (fun j b o ho ↦ by rw [writeRange_of_lt _ _ _ _ ho, mul4_apply _ _ ho]) out (low.size / 4)
    (base + o)
    (Nat.le_add_right _ _) (by omega) (by omega)
  rw [tensorRow, hv, Nat.add_sub_cancel_left, Nat.div_add_mod]

private theorem tensorChunk_frame (low high : Array E) (rows outLen c : Nat) (out : Buf E)
    (hlow : 0 < low.size) (h4 : 4 ∣ low.size) (x : Nat)
    (hx : x < c * (rows * low.size) ∨ c * (rows * low.size) + rows * low.size ≤ x) :
    tensorChunk low high rows outLen c out x = out x := by
  have hcnt : min (min (rows * low.size) (outLen - c * (rows * low.size)) / low.size)
      (high.size - c * rows) ≤ rows :=
    le_trans (min_le_left _ _) (le_trans (Nat.div_le_div_right (min_le_left _ _))
      (Nat.le_of_eq (Nat.mul_div_cancel _ hlow)))
  have hcS := Nat.mul_le_mul_right low.size hcnt
  simp only [tensorChunk]
  exact forRange_frame _ (c * (rows * low.size)) low.size
    (fun j b y hy ↦ tensorRow_frame low _ _ b y (by rw [Nat.div_mul_cancel h4]; exact hy)) out _ x
    (by omega)

private theorem tensorChunk_value (low high : Array E) (rows outLen c : Nat) (out : Buf E)
    (hlow : 0 < low.size) (h4 : 4 ∣ low.size) {o : Nat}
    (ho : o / low.size < min (min (rows * low.size) (outLen - c * (rows * low.size)) / low.size)
      (high.size - c * rows)) :
    tensorChunk low high rows outLen c out (c * (rows * low.size) + o) =
      high.getD (c * rows + o / low.size) 0 * low.getD (o % low.size) 0 := by
  simp only [tensorChunk]
  have hv := forRange_value_div
    (fun j out ↦ tensorRow low (high.getD (c * rows + j) 0) (c * (rows * low.size) + j * low.size) out)
    (c * (rows * low.size)) low.size (fun _ ↦ low.size)
    (fun j o' ↦ high.getD (c * rows + j) 0 * low.getD o' 0) (fun _ ↦ le_rfl)
    (fun j b y hy ↦ tensorRow_frame low _ _ b y (by rw [Nat.div_mul_cancel h4]; exact hy))
    (fun j b o' ho' ↦ tensorRow_value low _ _ b h4 ho') out _ (c * (rows * low.size) + o)
    (Nat.le_add_right _ _) (by rw [Nat.add_sub_cancel_left]; exact ho)
    (by rw [Nat.add_sub_cancel_left]; exact Nat.mod_lt _ hlow)
  simp only [Nat.add_sub_cancel_left] at hv
  exact hv

/-- **The entries of the parallel pass**: with `outLen = |high|·|low|`, entry `x` is
`high[x / |low|]·low[x % |low|]`, for any chunk size and any buffer. -/
theorem tensorFill_value (low high : Array E) (rows outLen : Nat) (out : Buf E) (hrows : 0 < rows)
    (hlow : 0 < low.size) (h4 : 4 ∣ low.size) (hout : outLen = high.size * low.size) {x : Nat}
    (hx : x < outLen) :
    tensorFill low high rows outLen out x =
      high.getD (x / low.size) 0 * low.getD (x % low.size) 0 := by
  subst hout
  obtain ⟨h, l, hl, rfl⟩ : ∃ h l, l < low.size ∧ x = h * low.size + l :=
    ⟨x / low.size, x % low.size, Nat.mod_lt _ hlow, by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod x _).symm⟩
  have hdiv : (h * low.size + l) / low.size = h := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hlow, Nat.div_eq_of_lt hl, Nat.zero_add]
  have hmod : (h * low.size + l) % low.size = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  rw [hdiv, hmod]
  have hh : h < high.size := by
    by_contra h'
    have : high.size * low.size ≤ h * low.size := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨c, j, hj, rfl⟩ : ∃ c j, j < rows ∧ h = c * rows + j :=
    ⟨h / rows, h % rows, Nat.mod_lt _ hrows, by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod h rows).symm⟩
  -- Chunk `c` holds `min rows (|high| - c·rows)` rows.
  have hcnt : ∀ c, min (min (rows * low.size) (high.size * low.size - c * (rows * low.size)) /
      low.size) (high.size - c * rows) = min rows (high.size - c * rows) := by
    intro c
    have e1 : high.size * low.size - c * (rows * low.size) = (high.size - c * rows) * low.size := by
      rw [Nat.sub_mul, Nat.mul_assoc]
    rw [e1]
    rcases le_total rows (high.size - c * rows) with h' | h'
    · rw [min_eq_left (Nat.mul_le_mul_right _ h'), Nat.mul_div_cancel _ hlow]
    · rw [min_eq_right (Nat.mul_le_mul_right _ h'), Nat.mul_div_cancel _ hlow]; omega
  have hxe : (c * rows + j) * low.size + l = 0 + c * (rows * low.size) + (j * low.size + l) := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hjS : j * low.size + l < min rows (high.size - c * rows) * low.size := by
    have hj' : j + 1 ≤ min rows (high.size - c * rows) := by omega
    have := Nat.mul_le_mul_right low.size hj'
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hRS : 0 < rows * low.size := Nat.mul_pos hrows hlow
  have hc : c < (high.size * low.size + rows * low.size - 1) / (rows * low.size) := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hRS, Nat.add_mul, Nat.one_mul]
    have : (c * rows + j) * low.size + l < high.size * low.size := by
      have := Nat.mul_le_mul_right low.size (show c * rows + j + 1 ≤ high.size by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    omega
  simp only [tensorFill]
  rw [hxe, forRange_value (tensorChunk low high rows (high.size * low.size)) 0 (rows * low.size)
    (fun c ↦ min rows (high.size - c * rows) * low.size)
    (fun c o ↦ high.getD (c * rows + o / low.size) 0 * low.getD (o % low.size) 0)
    (fun c ↦ Nat.mul_le_mul_right _ (min_le_left _ _))
    (fun c b y hy ↦ tensorChunk_frame low high rows _ c b hlow h4 y (by omega))
    (fun c b o ho ↦ by
      rw [Nat.zero_add]
      exact tensorChunk_value low high rows _ c b hlow h4 (by
        rw [hcnt c]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ho)))
    out _ c _ hc hjS]
  have hdiv' : (j * low.size + l) / low.size = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hlow, Nat.div_eq_of_lt hl, Nat.zero_add]
  have hmod' : (j * low.size + l) % low.size = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  simp only [hdiv', hmod']

/-! ### The tables -/

/-- **`fill_eq_table` fills `seed · eq(r, ·)`**, for any number of workers and any buffer. -/
theorem fillEqTable_eq (threads : Nat) (r : List E) (seed : E) (out : Buf E) :
    ∀ x < 2 ^ r.length, fillEqTable threads r seed out x = seed * eqWeight r x := by
  intro x hx
  by_cases h : 2 ^ r.length < eqParLen
  · rw [fillEqTable]
    simp only [h, ↓reduceDIte]
    exact fillEqDoubling_eq r seed out x hx
  · have h16 := lt_pow_of_not_lt h
    have hlo : (r.take eqLowVars).length = 10 := by simp [eqLowVars]; omega
    have hhi : (r.drop eqLowVars).length = r.length - 10 := by simp [eqLowVars]
    have hsplit : 2 ^ r.length = 2 ^ (r.drop eqLowVars).length * 2 ^ (r.take eqLowVars).length := by
      rw [hhi, hlo, ← pow_add]; congr 1; omega
    rw [fillEqTable]
    simp only [h, ↓reduceDIte]
    rw [tensorFill_value _ _ _ _ _ (recommendedChunkSize_pos _ _) (by simp)
      (by simp [hlo]) (by simp [hsplit]) hx]
    have hxS : x / 2 ^ (r.take eqLowVars).length < 2 ^ (r.drop eqLowVars).length :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hsplit]; exact hx)
    have hxL : x % 2 ^ (r.take eqLowVars).length < 2 ^ (r.take eqLowVars).length :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    simp only [Array.size_ofFn]
    rw [getD_ofFn _ _ hxS, getD_ofFn _ _ hxL,
      fillEqTable_eq threads (r.drop eqLowVars) seed uninit _ hxS,
      fillEqTable_eq threads (r.take eqLowVars) 1 uninit _ hxL]
    conv_rhs => rw [← List.take_append_drop eqLowVars r, eqWeight_append]
    ring
termination_by r.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, eqLowVars]
    omega

/-- **`eq_table` is the specification's `eqTable`.** -/
theorem eqTableM_eq (threads : Nat) (r : List E) : eqTableM threads r = eqTable r := by
  rw [eqTable_eq, eqTableM]
  congr 1
  funext i
  rw [fillEqTable_eq threads r 1 uninit i i.2, one_mul]

/-- **`eq_table_serial` is the specification's `eqTable`.** -/
theorem eqTableSerial_eq (r : List E) : eqTableSerial r = eqTable r := by
  rw [eqTable_eq, eqTableSerial]
  congr 1
  funext i
  rw [fillEqDoubling_eq r 1 uninit i i.2, one_mul]

end

end ProverAsm.Mle
