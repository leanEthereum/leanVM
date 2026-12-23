module

public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverAsm.Model.KeccakGkr.Layer.Basic

/-!
# The product polynomial

`pack_products` then the sum over the packs at `eq(point[..5])` (`productCoeffs`) is the
statement's `gCoeffs` (`productCoeffs_eq`), when the witness's blocks hold the statement's masks
(`BlocksHold`). In order:

* bits: `testBit_packBits`, `byteSums_getD`, `gPack_getD` (a pack's share of `G` is a sum over
  the positions);
* carry-less products: `clmul` is bilinear over `xor` and ignores the zero bits above its factor
  (`productOf_eq`: `products_portable`'s `ones·(a + c) + b·c` is `chiProduct`);
* the equality table of a concatenated point is the product of the two (`eqTable_append_getD`);
* the sums: over the packs `z = q + 32·y`, and over the tasks, the padding block's one standing
  for every block after the written ones.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Sums -/

theorem along_lt' {j : ℕ} (hj : j < 1600) (k : ℕ) : keccakAlong j k < 1600 := by
  simp only [keccakAlong]; omega

theorem foldl_range_sum (step : E → ℕ → E) (f : ℕ → E) (hstep : ∀ acc i, step acc i = acc + f i) :
    ∀ (n : ℕ) (a : E), (List.range n).foldl step a = a + ∑ i ∈ Finset.range n, f i
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_range_sum step f hstep n a, List.foldl_cons,
      List.foldl_nil, hstep, Finset.sum_range_succ, add_assoc]

/-- A sum over `a·b` indices as a double sum. -/
theorem sum_range_mul (a b : ℕ) (f : ℕ → E) :
    ∑ j ∈ Finset.range (a * b), f j = ∑ q ∈ Finset.range a, ∑ t ∈ Finset.range b, f (b * q + t) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_comm a b]

/-! ## Bits -/

theorem testBit_packBits (f : ℕ → Bool) : ∀ (n i : ℕ),
    (packBits f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [packBits]
  | n + 1, i => by
    rw [packBits, Nat.testBit_or, testBit_packBits f n i]
    by_cases hin : i = n
    · subst hin; split_ifs with hf <;> simp [hf]
    · have : decide (i < n + 1) = decide (i < n) := by
        by_cases h : i < n <;> simp [h] <;> omega
      split_ifs <;> simp [Nat.one_shiftLeft, Ne.symm hin, this]

theorem packBits_lt (f : ℕ → Bool) : ∀ n, packBits f n < 2 ^ n
  | 0 => by simp [packBits]
  | n + 1 => by
    rw [packBits]
    refine Nat.or_lt_two_pow ((packBits_lt f n).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
    split_ifs
    · rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · exact Nat.two_pow_pos _

/-- **A byte table's entry** is the sum of the values the byte selects. -/
theorem byteSums_getD (v : ℕ → E) {b : ℕ} (hb : b < 256) :
    (byteSums v).getD b 0 = ∑ t ∈ Finset.range 8, if b.testBit t then v t else 0 := by
  rw [byteSums, getD_ofFn_lt _ hb]
  simp only
  rw [foldl_range_sum _ (fun t ↦ if b.testBit t then v t else 0)
    (fun acc t ↦ by split_ifs <;> simp) 8 0, zero_add]

/-- **A pack's share of `G`**, coefficient `c`: the weights of the positions whose χ product has
bit `c`. -/
theorem gPack_getD (w : Array E) (S : Array ℕ) {c : ℕ} (hc : c < 47) :
    (gPack (weightTabs w) S).getD c 0 = ∑ j ∈ Finset.range 1600,
      if (chiProduct (S.getD j 0) (S.getD (keccakAlong j 1) 0)
        (S.getD (keccakAlong j 2) 0)).testBit c then w.getD j 0 else 0 := by
  rw [gPack, getD_ofFn_lt _ hc, sumRange_eq, show 1600 = 200 * 8 from rfl, sum_range_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := Finset.mem_range.1 hq
  rw [weightTabs, getD_ofFn_lt _ hq', byteSums_getD _ (packBits_lt _ 8)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  rw [testBit_packBits, decide_eq_true ht', Bool.true_and, getD_ofFn_lt _ (by omega)]

/-! ## Carry-less products -/

theorem testBit_xor_mod_two (a b : ℕ) : ((a ^^^ b) % 2 = 1) = ((a % 2 = 1) ≠ (b % 2 = 1)) := by
  have h := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp_all

theorem xor_div_two (a b : ℕ) : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_xor]

theorem xor_shiftLeft_one (a b : ℕ) : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_xor]
  cases decide (i ≥ 1) <;> simp

theorem clmul_zero_left : ∀ (k b : ℕ), clmul k 0 b = 0
  | 0, _ => rfl
  | k + 1, b => by simp [clmul, clmul_zero_left k b]

/-- `clmul` ignores the zero bits above its first factor. -/
theorem clmul_extend : ∀ (k e a b : ℕ), a < 2 ^ k → clmul (k + e) a b = clmul k a b
  | 0, e, a, b, ha => by
    rw [show a = 0 by simpa using ha, Nat.zero_add, clmul_zero_left, clmul_zero_left]
  | k + 1, e, a, b, ha => by
    rw [show k + 1 + e = (k + e) + 1 by omega, clmul, clmul,
      clmul_extend k e (a / 2) b (by rw [pow_succ] at ha; omega)]

theorem xor_left_comm' (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem xor_cancel_left' (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hx | hx <;> simp_all

set_option linter.unusedSimpArgs false in
theorem clmul_xor_left : ∀ (k a a' b : ℕ), clmul k (a ^^^ a') b = clmul k a b ^^^ clmul k a' b
  | 0, _, _, _ => by simp [clmul]
  | k + 1, a, a', b => by
    rw [clmul, clmul, clmul, xor_div_two, clmul_xor_left k, xor_shiftLeft_one, xor_mod_two]
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one a' with hb | hb <;>
      simp only [ha, hb] <;> norm_num <;>
      simp only [Nat.xor_assoc, Nat.xor_comm, xor_left_comm', xor_cancel_left', Nat.xor_zero,
        Nat.zero_xor]

set_option linter.unusedSimpArgs false in
theorem clmul_xor_right : ∀ (k a b b' : ℕ), clmul k a (b ^^^ b') = clmul k a b ^^^ clmul k a b'
  | 0, _, _, _ => by simp [clmul]
  | k + 1, a, b, b' => by
    rw [clmul, clmul, clmul, clmul_xor_right k, xor_shiftLeft_one]
    split_ifs <;> simp only [Nat.xor_assoc, Nat.xor_comm, xor_left_comm', Nat.zero_xor]

theorem rmfeEmbed_lt (i : ℕ) : rmfeEmbed.getD i 0 < 2 ^ 24 := by
  by_cases hi : i < 16
  · revert i; decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [rmfeEmbed]; omega)]
    norm_num

theorem embedByte_lt (off b : ℕ) : embedByte off b < 2 ^ 24 := by
  unfold embedByte
  have : ∀ (n a : ℕ), a < 2 ^ 24 → (List.range n).foldl (fun acc t ↦
      if b.testBit t then acc ^^^ rmfeEmbed.getD (off + t) 0 else acc) a < 2 ^ 24 := by
    intro n
    induction n with
    | zero => intro a ha; exact ha
    | succ n ih =>
      intro a ha
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have := ih a ha
      split_ifs
      · exact Nat.xor_lt_two_pow this (rmfeEmbed_lt _)
      · exact this
  exact this 8 0 (by norm_num)

theorem embedMask_lt (m : ℕ) : embedMask m < 2 ^ 24 := by
  unfold embedMask embedLow embedHigh
  rw [getD_ofFn_lt _ (Nat.mod_lt _ (by norm_num)), getD_ofFn_lt _ (Nat.mod_lt _ (by norm_num))]
  exact Nat.xor_lt_two_pow (embedByte_lt _ _) (embedByte_lt _ _)

/-- **`products_portable`'s `ones·(a + c) + b·c` is `chiProduct`** on embeddings. -/
theorem productOf_eq {a b c : ℕ} (hb : b < 2 ^ 24) :
    productOf a b c = chiProduct a b c := by
  have hk : kappaBits < 2 ^ 24 := embedMask_lt _
  rw [productOf, chiProduct, mulWide, mulWide, show 64 = 24 + 40 from rfl,
    clmul_extend 24 40 _ _ hk, clmul_extend 24 40 _ _ hb, clmul_xor_right, clmul_xor_left,
    Nat.xor_assoc]

/-! ## Equality tables -/

theorem eqTable_snoc (p : List E) (r : E) :
    eqTable (p ++ [r]) = (eqTable p).map (· * (1 + r)) ++ (eqTable p).map (· * r) := by
  simp [eqTable, List.foldl_append]

theorem size_eqTable (p : List E) : (eqTable p).size = 2 ^ p.length := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih =>
    simp only [eqTable_snoc, Array.size_append, Array.size_map, ih, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem getD_append_maps (A : Array E) (a b : E) (z : ℕ) :
    (A.map (· * a) ++ A.map (· * b)).getD z 0 =
      if z < A.size then A.getD z 0 * a else A.getD (z - A.size) 0 * b := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_map,
    Array.getElem?_map]
  split
  · cases A[z]? <;> simp
  · cases A[z - A.size]? <;> simp

/-- **The equality table of `a ++ b`** at `z` is `a`'s at the low bits times `b`'s at the high
ones. -/
theorem eqTable_append_getD (a : List E) : ∀ (b : List E) (z : ℕ),
    (eqTable (a ++ b)).getD z 0 =
      (eqTable a).getD (z % 2 ^ a.length) 0 * (eqTable b).getD (z / 2 ^ a.length) 0 := by
  have hA : 0 < 2 ^ a.length := Nat.two_pow_pos _
  intro b
  induction b using List.reverseRecOn with
  | nil =>
    intro z
    rw [List.append_nil]
    by_cases hz : z < 2 ^ a.length
    · rw [Nat.mod_eq_of_lt hz, Nat.div_eq_of_lt hz]; simp [eqTable]
    · rw [getD_of_le _ (by rw [size_eqTable]; omega),
        getD_of_le (eqTable []) (by simp [eqTable]; exact (Nat.le_div_iff_mul_le hA).2 (by omega)),
        mul_zero]
  | append_singleton b r ih =>
    intro z
    rw [← List.append_assoc, eqTable_snoc, getD_append_maps, size_eqTable, eqTable_snoc,
      getD_append_maps, size_eqTable, List.length_append, pow_add]
    by_cases hz : z < 2 ^ a.length * 2 ^ b.length
    · rw [ite_eq_left hz, ite_eq_left ((Nat.div_lt_iff_lt_mul hA).2 (by rw [mul_comm]; exact hz)), ih]
      ring
    · obtain ⟨z', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hz)
      rw [ite_eq_right hz, ite_eq_right (by rw [Nat.not_lt, Nat.le_div_iff_mul_le hA]; rw [mul_comm]; omega),
        Nat.add_sub_cancel_left, ih, mul_comm (2 ^ a.length) (2 ^ b.length),
        Nat.add_comm, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hA, Nat.add_sub_cancel]
      ring

/-! ## The sums -/

/-- A loop of rows: entry `c` of the result is `Σ_z f z c`. -/
theorem foldl_rows (k : ℕ) (f : ℕ → ℕ → E) (step : Array E → ℕ → Array E)
    (hstep : ∀ G z, step G z = Array.ofFn (n := k) fun c ↦ G.getD c.val 0 + f z c.val) :
    ∀ n, ∀ c < k, ((List.range n).foldl step (Array.replicate k 0)).getD c 0 =
      ∑ z ∈ Finset.range n, f z c
  | 0, c, hc => by simp [Array.getD_eq_getD_getElem?, hc]
  | n + 1, c, hc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep,
      getD_ofFn_lt _ hc, foldl_rows k f step hstep n c hc, Finset.sum_range_succ]

/-- **`G`'s coefficients** as sums over the packs. -/
theorem gCoeffs_eq (P : ℕ) (masks : Array (Array ℕ)) (point w : List E) :
    gCoeffs P masks point w = (List.range 47).map fun c ↦
      ∑ z ∈ Finset.range (2 ^ (P + 1)), (eqTable point).getD z 0 *
        (gPack (weightTabs w.toArray) ((masks.getD z #[]).map embedMask)).getD c 0 := by
  unfold gCoeffs
  dsimp only
  apply List.map_congr_left
  intro c hc
  exact foldl_rows 47 (fun z c ↦ (eqTable point).getD z 0 *
      (gPack (weightTabs w.toArray) ((masks.getD z #[]).map embedMask)).getD c 0) _
    (fun _ _ ↦ rfl) _ c (List.mem_range.1 hc)

/-- The packs `z = 32·y + q` of a point whose first five coordinates index `q`. -/
theorem sum_packs {P : ℕ} (hP : 5 ≤ P) (point : List E) (hlen : point.length = P + 1)
    (X : ℕ → E) :
    ∑ z ∈ Finset.range (2 ^ (P + 1)), (eqTable point).getD z 0 * X z =
      ∑ q ∈ Finset.range 32, (eqTable (point.take 5)).getD q 0 *
        ∑ y ∈ Finset.range (2 ^ (P - 4)), (eqTable (point.drop 5)).getD y 0 * X (32 * y + q) := by
  have h5 : (point.take 5).length = 5 := by simp [hlen]; omega
  rw [show 2 ^ (P + 1) = 2 ^ (P - 4) * 32 by rw [show P + 1 = (P - 4) + 5 by omega, pow_add]; rfl,
    sum_range_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hq := Finset.mem_range.1 hq
  rw [← List.take_append_drop 5 point, eqTable_append_getD, h5, List.take_append_drop,
    show (2 : ℕ) ^ 5 = 32 from rfl, show (32 * y + q) % 32 = q by omega,
    show (32 * y + q) / 32 = y by omega]
  ring

/-- Division and remainder of `b·q + t` by `b`. -/
theorem mul_add_div_mod {b q t : ℕ} (ht : t < b) : (b * q + t) / b = q ∧ (b * q + t) % b = t :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]⟩

/-- The blocks from `w` on, all the padding block, as one term at the sum of their weights. -/
theorem sum_padding {n w : ℕ} (hw : w < n) (e Y : ℕ → E) (hY : ∀ g, w ≤ g → g < n → Y g = Y w) :
    ∑ g ∈ Finset.range w, e g * Y g + (∑ k ∈ Finset.range (n - w), e (w + k)) * Y w =
      ∑ g ∈ Finset.range n, e g * Y g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw.le
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [hY (w + k) (by omega) (by have := Finset.mem_range.1 hk; omega)]

/-- **The tasks' sums**: tasks over the segments and the blocks held, the padding block's at the
sum of the weights of the blocks after the written ones, are the sum over every block when those
blocks are the padding block. -/
theorem sum_tasks (W : LayerWitness) (hw : W.written ≤ W.shape.nBlocks) (eq : Array E)
    (Y : ℕ → ℕ → E)
    (hY : ∀ m < 2, ∀ g, W.written ≤ g → g < W.shape.nBlocks → Y m g = Y m W.written) :
    ∑ task ∈ Finset.range (2 * held W),
      (taskWeights W 2 eq).getD task 0 * Y (task / held W) (task % held W) =
    ∑ m ∈ Finset.range 2, ∑ g ∈ Finset.range W.shape.nBlocks,
      eq.getD (W.shape.nBlocks * m + g) 0 * Y m g := by
  rw [sum_range_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm := Finset.mem_range.1 hm
  have hterm : ∀ g < held W, (taskWeights W 2 eq).getD (held W * m + g) 0 *
      Y ((held W * m + g) / held W) ((held W * m + g) % held W) =
      (if g < W.written then eq.getD (W.shape.nBlocks * m + g) 0
        else ∑ k ∈ Finset.range (W.shape.nBlocks - g), eq.getD (W.shape.nBlocks * m + g + k) 0) *
        Y m g := by
    intro g hg
    obtain ⟨h1, h2⟩ := mul_add_div_mod (q := m) hg
    rw [h1, h2, taskWeights, getD_ofFn_lt _ (by
        calc held W * m + g < held W * m + held W := by omega
          _ = held W * (m + 1) := by ring
          _ ≤ held W * 2 := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * held W := by ring)]
    simp only [sumRange_eq, h1, h2]
  rw [Finset.sum_congr rfl fun g hg ↦ hterm g (Finset.mem_range.1 hg)]
  by_cases hfull : W.written < W.shape.nBlocks
  · have hh : held W = W.written + 1 := by unfold held; rw [ite_eq_left hfull]
    rw [hh, Finset.sum_range_succ, ite_eq_right (lt_irrefl _),
      Finset.sum_congr rfl fun g hg ↦ by rw [ite_eq_left (Finset.mem_range.1 hg)]]
    simp only [Nat.add_assoc]
    exact sum_padding hfull (fun g ↦ eq.getD (W.shape.nBlocks * m + g) 0) (Y m)
      fun g h1 h2 ↦ hY m hm g h1 h2
  · have hh : held W = W.shape.nBlocks := by unfold held; rw [ite_eq_right hfull]; omega
    rw [hh]
    exact Finset.sum_congr rfl fun g hg ↦ by
      rw [ite_eq_left (show g < W.written by have := Finset.mem_range.1 hg; omega)]

/-! ## The product polynomial -/

/-- The witness's blocks hold the statement's masks: `2^(P - 5)` blocks of `512` instances in each
of the two segments, the first `written` of them written and the others the padding block, and
pack `q` of block `g` of segment `m`, at the round step `step` claims, holds the statement's pack
`q + 32·g + 2^P·m` (`layerMasks`), the padding block's packs all equal. -/
structure BlocksHold (W : LayerWitness) (step P : ℕ) (masks : Array (Array ℕ)) : Prop where
  nBlocks : W.shape.nBlocks = 2 ^ (P - 5)
  segments : W.shape.segments = 2
  written_le : W.written ≤ W.shape.nBlocks
  size : ∀ z < 2 ^ (P + 1), (masks.getD z #[]).size = 1600
  holds : ∀ m < 2, ∀ g < W.shape.nBlocks, ∀ q < 32, ∀ j < 1600,
    packOf (W.layer (W.shape.round m step) g) j q = (masks.getD (q + 32 * g + 2 ^ P * m) #[]).getD j 0
  padding : ∀ m < 2, ∀ g, W.written ≤ g → g < W.shape.nBlocks →
    W.layer (W.shape.round m step) g = W.layer (W.shape.round m step) W.written
  /-- The padding block's packs are equal: its instances are all the same input. -/
  padUniform : W.written < W.shape.nBlocks → ∀ m < 2, ∀ q < 32, ∀ j < 1600,
    packOf (W.layer (W.shape.round m step) W.written) j q =
      packOf (W.layer (W.shape.round m step) W.written) j 0

theorem length_rounds (W : LayerWitness) (step : ℕ) : (W.rounds step).length = W.shape.segments := by
  simp [LayerWitness.rounds]

theorem getD_rounds (W : LayerWitness) (step : ℕ) {m : ℕ} (hm : m < W.shape.segments) :
    (W.rounds step).getD m 0 = W.shape.round m step := by
  simp [LayerWitness.rounds, List.getD_eq_getElem?_getD, hm]

/-- A block's sum for pack `q`, coefficient `c`, is the statement's pack's share of `G`. -/
theorem blockProductSums_eq {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)}
    (hP : 5 ≤ P) (h : BlocksHold W step P masks) (w : Array E) {m g q c : ℕ} (hm : m < 2)
    (hg : g < W.shape.nBlocks) (hq : q < 32) (hc : c < 47) :
    blockProductSums w (W.layer (W.shape.round m step) g) q c =
      (gPack (weightTabs w) ((masks.getD (32 * (W.shape.nBlocks * m + g) + q) #[]).map
        embedMask)).getD c 0 := by
  have hz : 32 * (W.shape.nBlocks * m + g) + q = q + 32 * g + 2 ^ P * m := by
    rw [h.nBlocks, show 2 ^ P = 32 * 2 ^ (P - 5) by
      rw [show P = 5 + (P - 5) from (Nat.add_sub_of_le hP).symm, pow_add]; simp]
    ring
  have hzlt : q + 32 * g + 2 ^ P * m < 2 ^ (P + 1) := by
    rw [← hz, h.nBlocks, show 2 ^ (P + 1) = 32 * (2 ^ (P - 5) * 2) by
      rw [show P + 1 = 5 + (P - 5) + 1 by omega, pow_succ, pow_add]; ring]
    rw [h.nBlocks] at hg
    generalize 2 ^ (P - 5) = N at hg ⊢
    have : N * m ≤ N * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hS (i : ℕ) (hi : i < 1600) :
      ((masks.getD (32 * (W.shape.nBlocks * m + g) + q) #[]).map embedMask).getD i 0 =
        embedAt (W.layer (W.shape.round m step) g) i q := by
    have hsz := h.size _ hzlt
    rw [hz, embedAt, h.holds m hm g hg q hq i hi]
    generalize masks.getD (q + 32 * g + 2 ^ P * m) #[] = A at hsz ⊢
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i < A.size by omega)]
  rw [gPack_getD _ _ hc, blockProductSums, sumRange_eq, show keccakBits = 1600 from rfl]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  rw [hS j hj, hS _ (along_lt' hj 1), hS _ (along_lt' hj 2), productOf_eq (b := embedAt _ _ _) (embedMask_lt _)]

/-- **`pack_products`' entry**: pack `q`'s coefficient `c`, the statement's pack `32·y + q`'s share
of `G` summed over `y` at `eq(point[5..], y)`. -/
theorem getD_packProducts {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)}
    (hP : 5 ≤ P) (h : BlocksHold W step P masks) (claim : KeccakClaim) {q c : ℕ} (hq : q < 32)
    (hc : c < 47) :
    ((packProducts W step claim).getD q #[]).getD c 0 =
      ∑ y ∈ Finset.range (2 ^ (P - 4)), (eqTable (claim.point.drop 5)).getD y 0 *
        (gPack (weightTabs claim.weights.toArray) ((masks.getD (32 * y + q) #[]).map
          embedMask)).getD c 0 := by
  rw [packProducts, getD_ofFn_lt _ (show q < blockPacks from hq)]
  simp only
  rw [getD_ofFn_lt _ (show c < productBits from hc), sumTasks, sumRange_eq, length_rounds,
    h.segments]
  have hY : ∀ task ∈ Finset.range (2 * held W),
      (taskWeights W 2 (eqTable (claim.point.drop (skipVars + 1)))).getD task 0 *
        blockProductSums claim.weights.toArray
          (W.layer ((W.rounds step).getD (task / held W) 0) (task % held W)) q c =
      (taskWeights W 2 (eqTable (claim.point.drop 5))).getD task 0 *
        (fun m g ↦ blockProductSums claim.weights.toArray (W.layer (W.shape.round m step) g) q c)
          (task / held W) (task % held W) := by
    intro task htask
    have ht := Finset.mem_range.1 htask
    have hm : task / held W < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    rw [getD_rounds _ _ (by rw [h.segments]; exact hm)]
    rfl
  rw [Finset.sum_congr rfl hY, sum_tasks W h.written_le _
    (fun m g ↦ blockProductSums claim.weights.toArray (W.layer (W.shape.round m step) g) q c)
    (fun m hm g h1 h2 ↦ by rw [h.padding m hm g h1 h2]),
    show 2 ^ (P - 4) = 2 * W.shape.nBlocks by
      rw [h.nBlocks, show P - 4 = (P - 5) + 1 by omega, pow_succ, Nat.mul_comm],
    sum_range_mul]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun g hg ↦ ?_
  rw [blockProductSums_eq hP h _ (Finset.mem_range.1 hm) (Finset.mem_range.1 hg) hq hc]

/-- **The product polynomial**: `pack_products`, summed over the packs at `eq(point[..5])`, is the
statement's `G` (`gCoeffs`), when the witness's blocks hold the statement's masks. -/
theorem productCoeffs_eq {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)}
    (hP : 5 ≤ P) (h : BlocksHold W step P masks) (claim : KeccakClaim)
    (hlen : claim.point.length = P + 1) :
    productCoeffs claim (packProducts W step claim) = gCoeffs P masks claim.point claim.weights := by
  rw [gCoeffs_eq]
  unfold productCoeffs
  dsimp only
  apply List.map_congr_left
  intro c hc
  have hc : c < 47 := List.mem_range.1 hc
  rw [sumRange_eq, sum_packs hP _ hlen, show skipVars + 1 = 5 from rfl]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [getD_packProducts hP h claim (Finset.mem_range.1 hq) hc]

end

end ProverAsm.Model.KeccakGkr.Layer
