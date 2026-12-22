module

public import ProverAsm.Model.KeccakGkr.Callees.Buckets

/-!
# `pack_products_buckets` sums the products

Bit `n` of a payload, as an element of `ZMod 2` (`bitZ`), adds under `Part::add`. In order:

* `bucketW_bit`: `Groups::new`'s counting sort puts the positions of digit `v` at
  `order[starts[v] .. starts[v + 1]]` (`order_range`), so a bucket sums their payloads;
* `rowsW_bit`: row `r` of `add_rows` sums the payloads whose weight has bit `r` set;
* `toE_elemW`: payload bit `n` across the rows is `Σ_{j : bit n of payload j} w_j`;
* `payloadsLoop_eq`: the Rust's loop over `row_positions(r, z)` writes `payloadW` at every position;
* `sumsLoop_eq`: the transposes' loop is `addTask`;
* `packProductsW_eq`: the reduced sums are `Layer.packProducts`.
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.FieldE (F192 F192.toE F192Unreduced mulUnreduced)
open ProverAsm.Model.KeccakGkr.Layer (LayerWitness skipVars)

@[expose] public section

/-! ## Bits of payloads -/

/-- Bit `n` of a payload in `ZMod 2`. -/
def bitZ (a : Part) (n : ℕ) : ZMod 2 := if (a (n / 64)).testBit (n % 64) then 1 else 0

theorem bitZ_partAdd (a b : Part) (n : ℕ) : bitZ (partAdd a b) n = bitZ a n + bitZ b n := by
  unfold bitZ partAdd
  rw [Nat.testBit_xor]
  cases (a (n / 64)).testBit (n % 64) <;> cases (b (n / 64)).testBit (n % 64) <;> decide

theorem bitZ_partZero (n : ℕ) : bitZ partZero n = 0 := by simp [bitZ, partZero]

theorem sum_map_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ k, ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i
  | 0 => by simp
  | k + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f k,
      Finset.sum_range_succ]; simp

/-- A loop of `Part::add`s, bit by bit. -/
theorem bitZ_foldl (f : ℕ → Part) (n : ℕ) :
    ∀ (l : List ℕ) (a : Part), bitZ (l.foldl (fun acc x ↦ partAdd acc (f x)) a) n =
      bitZ a n + (l.map fun x ↦ bitZ (f x) n).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, bitZ_foldl f n l, bitZ_partAdd, List.map_cons, List.sum_cons, add_assoc]

theorem sum_map_filter_range {M : Type} [AddCommMonoid M] (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → M) : ∀ N, (((List.range N).filter fun p ↦ decide (P p)).map f).sum =
      ∑ p ∈ Finset.range N, if P p then f p else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
      sum_map_filter_range P f N, Finset.sum_range_succ]
    by_cases h : P N <;> simp [h]

/-! ## `Groups::new` -/

/-- The positions of `n` with digit `v`. -/
def withDigit (ds : ℕ → ℕ) (n v : ℕ) : List ℕ := (List.range n).filter fun p ↦ ds p = v

theorem withDigit_succ (ds : ℕ → ℕ) (n v : ℕ) :
    withDigit ds (n + 1) v = withDigit ds n v ++ if ds n = v then [n] else [] := by
  unfold withDigit
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : ds n = v <;> simp [h]

/-- The counts `Groups::new` starts from: at `v + 1`, the positions of digit `v`. -/
theorem counts_eq (ds : ℕ → ℕ) : ∀ (n w : ℕ),
    (List.range n).foldl (fun st p ↦ Function.update st (ds p + 1) (st (ds p + 1) + 1))
      (fun _ ↦ 0) w = ((List.range n).filter fun p ↦ ds p + 1 = w).length
  | 0, w => rfl
  | n + 1, w => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Function.update_apply,
      List.filter_append, List.length_append]
    split_ifs with h
    · subst h; rw [counts_eq ds n]; simp
    · rw [counts_eq ds n]
      simp [show ¬ ds n + 1 = w from fun h' ↦ h h'.symm]

/-- The prefix sums: after `k` steps, entry `w ≤ k` is the sum of the counts below it. -/
theorem prefix_eq (c : ℕ → ℕ) (hc : c 0 = 0) : ∀ (k w : ℕ),
    (List.range k).foldl (fun st v ↦ Function.update st (v + 1) (st (v + 1) + st v)) c w =
      if w ≤ k then ∑ u ∈ Finset.range w, c (u + 1) else c w
  | 0, w => by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp [hc]
    · simp [show ¬ w ≤ 0 by omega]
  | k + 1, w => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Function.update_apply]
    split_ifs with h1 h2 h2
    · subst h1
      rw [prefix_eq c hc k, prefix_eq c hc k, ite_eq_right (by omega), ite_eq_left le_rfl,
        Finset.sum_range_succ, add_comm]
    · omega
    · rw [prefix_eq c hc k, ite_eq_left (by omega)]
    · rw [prefix_eq c hc k, ite_eq_right (by omega)]

/-- **`starts[v]`**: the positions of digit below `v`. -/
theorem startsOf_eq (ds : ℕ → ℕ) {v : ℕ} (hv : v ≤ 256) :
    startsOf ds v = ∑ u ∈ Finset.range v, (withDigit ds keccakBits u).length := by
  unfold startsOf
  rw [prefix_eq _ (counts_eq ds keccakBits 0 ▸ by simp) 256 v, ite_eq_left hv]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [counts_eq, withDigit]
  simp

theorem startsOf_succ (ds : ℕ → ℕ) {v : ℕ} (hv : v < 256) :
    startsOf ds (v + 1) = startsOf ds v + (withDigit ds keccakBits v).length := by
  rw [startsOf_eq ds (by omega), startsOf_eq ds (by omega), Finset.sum_range_succ]

theorem startsOf_mono (ds : ℕ → ℕ) {v w : ℕ} (hvw : v ≤ w) (hw : w ≤ 256) :
    startsOf ds v ≤ startsOf ds w := by
  rw [startsOf_eq ds (by omega), startsOf_eq ds hw]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hvw)

theorem withDigit_length_mono (ds : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) (v : ℕ) :
    (withDigit ds m v).length ≤ (withDigit ds n v).length := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · rw [withDigit_succ, List.length_append]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)

/-- The counting sort's state after `n` positions: each digit's next slot, and its slots so far
holding its positions in order. -/
def SortInv (ds : ℕ → ℕ) (n : ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ)) : Prop :=
  ∀ v < 256, st.2 v = startsOf ds v + (withDigit ds n v).length ∧
    (List.range (withDigit ds n v).length).map (fun k ↦ st.1 (startsOf ds v + k)) =
      withDigit ds n v

theorem sortInv_step (ds : ℕ → ℕ) (hds : ∀ p, ds p < 256) {n : ℕ} (hn : n < keccakBits)
    {st : (ℕ → ℕ) × (ℕ → ℕ)} (h : SortInv ds n st) :
    SortInv ds (n + 1)
      (Function.update st.1 (st.2 (ds n)) n, Function.update st.2 (ds n) (st.2 (ds n) + 1)) := by
  intro v hv
  obtain ⟨u, hu⟩ : ∃ u, u = ds n := ⟨_, rfl⟩
  rw [← hu]
  have hu256 : u < 256 := hu ▸ hds n
  obtain ⟨hnext, hlist⟩ := h v hv
  obtain ⟨hnextu, -⟩ := h u hu256
  -- Digit `u`'s next slot is below the slots of the digits after it.
  have hcu : (withDigit ds n u).length < (withDigit ds keccakBits u).length := by
    have h1 := withDigit_length_mono ds (show n + 1 ≤ keccakBits by omega) u
    rw [withDigit_succ, ite_eq_left hu.symm, List.length_append] at h1
    simp at h1
    omega
  -- The slots of digit `v` so far miss digit `u`'s next one, when `v ≠ u`.
  have hmiss : v ≠ u → ∀ k < (withDigit ds n v).length, startsOf ds v + k ≠ st.2 u := by
    intro hne k hk
    have hkv := withDigit_length_mono ds (show n ≤ keccakBits by omega) v
    rw [hnextu]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := startsOf_succ ds hv
      have h2 := startsOf_mono ds (show v + 1 ≤ u by omega) (by omega)
      omega
    · have h1 := startsOf_succ ds hu256
      have h2 := startsOf_mono ds (show u + 1 ≤ v by omega) (by omega)
      omega
  have hdu : ds n = u := hu.symm
  by_cases hvu : v = u
  · subst hvu
    refine ⟨?_, ?_⟩
    · show Function.update st.2 v (st.2 v + 1) v = _
      rw [Function.update_self, hnext, withDigit_succ, ite_eq_left hdu, List.length_append,
        List.length_singleton, Nat.add_assoc]
    · rw [withDigit_succ, ite_eq_left hdu, List.length_append, List.length_singleton,
        List.range_succ, List.map_append, List.map_singleton]
      conv_rhs => rw [← hlist]
      congr 1
      · refine List.map_congr_left fun k hk ↦ ?_
        show Function.update st.1 (st.2 v) n _ = _
        rw [Function.update_of_ne (by rw [hnext]; have := List.mem_range.1 hk; omega)]
      · show [Function.update st.1 (st.2 v) n _] = _
        rw [← hnext, Function.update_self]
  · have hdv : ¬ ds n = v := fun h ↦ hvu (by rw [← h, hdu])
    refine ⟨?_, ?_⟩
    · show Function.update st.2 u (st.2 u + 1) v = _
      rw [Function.update_of_ne hvu, hnext, withDigit_succ, ite_eq_right hdv, List.append_nil]
    · rw [withDigit_succ, ite_eq_right hdv, List.append_nil]
      conv_rhs => rw [← hlist]
      refine List.map_congr_left fun k hk ↦ ?_
      show Function.update st.1 (st.2 u) n _ = _
      rw [Function.update_of_ne (hmiss hvu k (List.mem_range.1 hk))]

theorem sortInv_foldl (ds : ℕ → ℕ) (hds : ∀ p, ds p < 256) :
    ∀ n ≤ keccakBits, SortInv ds n ((List.range n).foldl (fun (st : (ℕ → ℕ) × (ℕ → ℕ)) p ↦
      (Function.update st.1 (st.2 (ds p)) p, Function.update st.2 (ds p) (st.2 (ds p) + 1)))
      (fun _ ↦ 0, startsOf ds))
  | 0, _ => fun v _ ↦ by simp [withDigit]
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact sortInv_step ds hds (by omega) (sortInv_foldl ds hds n (by omega))

/-- **`order[starts[v] .. starts[v + 1]]` holds the positions of digit `v`**, in order. -/
theorem order_range (ds : ℕ → ℕ) (hds : ∀ p, ds p < 256) {v : ℕ} (hv : v < 256) :
    (List.range (startsOf ds (v + 1) - startsOf ds v)).map (fun k ↦ orderOf ds (startsOf ds v + k)) =
      withDigit ds keccakBits v := by
  rw [startsOf_succ ds hv, Nat.add_sub_cancel_left]
  exact ((sortInv_foldl ds hds keccakBits le_rfl) v hv).2

/-- **A bucket sums the payloads of its digit's positions.** -/
theorem bucketW_bit (pl : ℕ → Part) (ds : ℕ → ℕ) (hds : ∀ p, ds p < 256) {v : ℕ} (hv : v < 256)
    (n : ℕ) :
    bitZ (bucketW pl (orderOf ds) (startsOf ds) v) n =
      ∑ p ∈ Finset.range keccakBits, if ds p = v then bitZ (pl p) n else 0 := by
  rw [bucketW, bitZ_foldl, bitZ_partZero, zero_add]
  have hm := congrArg (fun l ↦ (l.map fun p ↦ bitZ (pl p) n).sum) (order_range ds hds hv)
  simp only [List.map_map] at hm
  rw [show (fun x ↦ bitZ (pl (orderOf ds (startsOf ds v + x))) n) =
    (fun p ↦ bitZ (pl p) n) ∘ fun k ↦ orderOf ds (startsOf ds v + k) from rfl, hm, withDigit,
    sum_map_filter_range]

/-! ## `Groups::add_rows` -/

/-- One high nibble's buckets: each added to its low nibble's sum and to the high nibble's. -/
theorem lowStep_bit (pl : ℕ → Part) (ord st : ℕ → ℕ) (h n : ℕ) (base : ℕ → Part) :
    ∀ k, (∀ l, bitZ (((List.range k).foldl (lowStep pl ord st h) (base, partZero)).1 l) n =
        bitZ (base l) n + if l < k then bitZ (bucketW pl ord st (16 * h + l)) n else 0) ∧
      bitZ ((List.range k).foldl (lowStep pl ord st h) (base, partZero)).2 n =
        ∑ l ∈ Finset.range k, bitZ (bucketW pl ord st (16 * h + l)) n
  | 0 => ⟨fun l ↦ by simp, by simp [bitZ_partZero]⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := lowStep_bit pl ord st h n base k
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨fun l ↦ ?_, ?_⟩
    · simp only [lowStep, Function.update_apply]
      split_ifs with h1 h2 h2
      · subst h1; rw [bitZ_partAdd, ih1, ite_eq_right (by omega)]; ring
      · omega
      · rw [ih1, ite_eq_left (by omega)]
      · rw [ih1, ite_eq_right (by omega)]
    · simp only [lowStep]
      rw [bitZ_partAdd, ih2, Finset.sum_range_succ]

/-- **`add_rows`' nibble sums**: `low[l]` sums the buckets of low nibble `l`, `high[h]` those of
high nibble `h`. -/
theorem lowHighW_bit (pl : ℕ → Part) (ord st : ℕ → ℕ) (n : ℕ) :
    (∀ l < 16, bitZ ((lowHighW pl ord st).1 l) n =
        ∑ h ∈ Finset.range 16, bitZ (bucketW pl ord st (16 * h + l)) n) ∧
      ∀ h < 16, bitZ ((lowHighW pl ord st).2 h) n =
        ∑ l ∈ Finset.range 16, bitZ (bucketW pl ord st (16 * h + l)) n := by
  have outer : ∀ k, (∀ l < 16, bitZ (((List.range k).foldl (highStep pl ord st)
      (fun _ ↦ partZero, fun _ ↦ partZero)).1 l) n =
        ∑ h ∈ Finset.range k, bitZ (bucketW pl ord st (16 * h + l)) n) ∧
      ∀ h, bitZ (((List.range k).foldl (highStep pl ord st)
        (fun _ ↦ partZero, fun _ ↦ partZero)).2 h) n =
        if h < k then ∑ l ∈ Finset.range 16, bitZ (bucketW pl ord st (16 * h + l)) n else 0 := by
    intro k
    induction k with
    | zero => exact ⟨fun l _ ↦ by simp [bitZ_partZero], fun h ↦ by simp [bitZ_partZero]⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨i1, i2⟩ := lowStep_bit pl ord st k n
        ((List.range k).foldl (highStep pl ord st) (fun _ ↦ partZero, fun _ ↦ partZero)).1 16
      refine ⟨fun l hl ↦ ?_, fun h ↦ ?_⟩
      · simp only [highStep]
        rw [i1, ih.1 l hl, ite_eq_left hl, Finset.sum_range_succ]
      · simp only [highStep, Function.update_apply]
        split_ifs with h1 h2 h2
        · subst h1; exact i2
        · omega
        · rw [ih.2 h, ite_eq_left (by omega)]
        · rw [ih.2 h, ite_eq_right (by omega)]
  obtain ⟨o1, o2⟩ := outer 16
  exact ⟨o1, fun h hh ↦ (o2 h).trans (ite_eq_left hh)⟩

/-- **`add_rows`' fold of a nibble array**: row `i` sums the entries whose index has bit `i`. -/
theorem nibbleRowsW_bit (sums : ℕ → Part) (n : ℕ) {i : ℕ} (hi : i < 4) :
    bitZ (nibbleRowsW sums i) n =
      ∑ v ∈ Finset.range 16, if v.testBit i then bitZ (sums v) n else 0 := by
  have r8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  have r2 : List.range 2 = [0, 1] := rfl
  have r1 : List.range 1 = [0] := rfl
  interval_cases i <;>
    simp (config := { decide := true }) [nibbleRowsW, r8, r4, r2, r1, bitZ_partAdd, bitZ_partZero,
      Finset.sum_range_succ] <;> ring

/-- Bit `i` of digit `d` is bit `8d + i` of the limbs. -/
def limbBit (a : E) (r : ℕ) : Bool := (limbsOf a (r / 64)).getLsbD (r % 64)

theorem testBit_digitOf (a : E) {r : ℕ} :
    (digitOf a (r / 8)).testBit (r % 8) = limbBit a r := by
  rw [digitOf, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.testBit_shiftRight, limbBit,
    BitVec.testBit_toNat, show r / 8 / 8 = r / 64 by omega,
    show 8 * (r / 8 % 8) + r % 8 = r % 64 by omega]

/-- The one bucket a position lies in, among those of a nibble's bit. -/
theorem collapse (x : ℕ) (hx : x < 256) (T : ℕ → ℕ → Prop) [DecidableRel T] (b : ZMod 2) :
    ∑ h ∈ Finset.range 16, ∑ v ∈ Finset.range 16, (if T h v then (if x = 16 * h + v then b else 0)
      else 0) = if T (x / 16) (x % 16) then b else 0 := by
  rw [Finset.sum_eq_single (x / 16), Finset.sum_eq_single (x % 16)]
  · rw [ite_eq_left (show x = 16 * (x / 16) + x % 16 by omega)]
  · intro v _ hv; split_ifs <;> first | rfl | omega
  · intro hv; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by decide))) hv
  · intro h _ hh
    exact Finset.sum_eq_zero fun v hv ↦ by
      have := Finset.mem_range.1 hv; split_ifs <;> first | rfl | omega
  · intro hh; exact absurd (Finset.mem_range.2 (by omega)) hh

/-- **Row `r` of `add_rows` sums the payloads whose weight has bit `r` set.** -/
theorem rowsW_bit (w : ℕ → E) (pl : ℕ → Part) {r : ℕ} (n : ℕ) :
    bitZ (rowsW w pl r) n =
      ∑ p ∈ Finset.range keccakBits, if limbBit (w p) r then bitZ (pl p) n else 0 := by
  set ds := fun p ↦ digitOf (w p) (r / 8) with hds_def
  have hds : ∀ p, ds p < 256 := fun p ↦ Nat.mod_lt _ (by decide)
  have hB : ∀ y < 256, bitZ (bucketW pl (orderOf ds) (startsOf ds) y) n =
      ∑ p ∈ Finset.range keccakBits, if ds p = y then bitZ (pl p) n else 0 :=
    fun y hy ↦ bucketW_bit pl ds hds hy n
  obtain ⟨hlow, hhigh⟩ := lowHighW_bit pl (orderOf ds) (startsOf ds) n
  -- A position's term, through the nibble arrays: the bucket its digit lies in.
  have hsum : ∀ (T : ℕ → ℕ → Prop) [DecidableRel T],
      ∑ h ∈ Finset.range 16, ∑ v ∈ Finset.range 16,
        (if T h v then bitZ (bucketW pl (orderOf ds) (startsOf ds) (16 * h + v)) n else 0) =
      ∑ p ∈ Finset.range keccakBits, if T (ds p / 16) (ds p % 16) then bitZ (pl p) n else 0 := by
    intro T _
    have : ∀ h ∈ Finset.range 16, ∀ v ∈ Finset.range 16,
        (if T h v then bitZ (bucketW pl (orderOf ds) (startsOf ds) (16 * h + v)) n else 0) =
        ∑ p ∈ Finset.range keccakBits,
          if T h v then (if ds p = 16 * h + v then bitZ (pl p) n else 0) else 0 := by
      intro h hh v hv
      have := Finset.mem_range.1 hh; have := Finset.mem_range.1 hv
      split_ifs
      · exact hB _ (by omega)
      · simp
    rw [Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun v hv ↦ this h hh v hv,
      Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ collapse (ds p) (hds p) T _
  unfold rowsW
  dsimp only
  split_ifs with hi
  · rw [nibbleRowsW_bit _ n hi]
    have e : ∀ v ∈ Finset.range 16, (if v.testBit (r % 8) then
        bitZ ((lowHighW pl (orderOf ds) (startsOf ds)).1 v) n else 0) =
        ∑ h ∈ Finset.range 16, if v.testBit (r % 8) then
          bitZ (bucketW pl (orderOf ds) (startsOf ds) (16 * h + v)) n else 0 := by
      intro v hv
      rw [hlow v (Finset.mem_range.1 hv)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_comm,
      hsum (fun _ v ↦ v.testBit (r % 8) = true)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show (ds p % 16).testBit (r % 8) = (ds p).testBit (r % 8) by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hi,
        Bool.true_and], hds_def, testBit_digitOf]
  · rw [nibbleRowsW_bit _ n (by omega)]
    have e : ∀ h ∈ Finset.range 16, (if h.testBit (r % 8 - 4) then
        bitZ ((lowHighW pl (orderOf ds) (startsOf ds)).2 h) n else 0) =
        ∑ v ∈ Finset.range 16, if h.testBit (r % 8 - 4) then
          bitZ (bucketW pl (orderOf ds) (startsOf ds) (16 * h + v)) n else 0 := by
      intro h hh
      rw [hhigh h (Finset.mem_range.1 hh)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e, hsum (fun h _ ↦ h.testBit (r % 8 - 4) = true)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show (ds p / 16).testBit (r % 8 - 4) = (ds p).testBit (r % 8) by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow,
        show r % 8 - 4 + 4 = r % 8 by omega], hds_def, testBit_digitOf]

/-! ## Payloads -/

theorem partPack_zero (p : ℕ → ℕ) (a : ℕ) :
    partPack p (3 * a) = (p (4 * a) ||| p (4 * a + 1) <<< 48) % 2 ^ 64 := by
  unfold partPack
  simp only [show 3 * a % 3 = 0 by omega, show 3 * a / 3 = a by omega, ↓reduceIte]

theorem partPack_one (p : ℕ → ℕ) (a : ℕ) :
    partPack p (3 * a + 1) = (p (4 * a + 1) >>> 16 ||| p (4 * a + 2) <<< 32) % 2 ^ 64 := by
  unfold partPack
  simp only [show (3 * a + 1) % 3 = 1 by omega, show (3 * a + 1) / 3 = a by omega,
    Nat.one_ne_zero, ↓reduceIte]

theorem partPack_two (p : ℕ → ℕ) (a : ℕ) :
    partPack p (3 * a + 2) = (p (4 * a + 2) >>> 32 ||| p (4 * a + 3) <<< 16) % 2 ^ 64 := by
  unfold partPack
  simp only [show (3 * a + 2) % 3 = 2 by omega, show (3 * a + 2) / 3 = a by omega,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]

/-- **`Part::pack`**: bit `48q + c` of a payload is bit `c` of product `q`, the products below
`2^48`. -/
theorem testBit_partPack (p : ℕ → ℕ) (hp : ∀ k < 32, p k < 2 ^ 48) {q c : ℕ} (hq : q < 32)
    (hc : c < 48) :
    (partPack p ((48 * q + c) / 64)).testBit ((48 * q + c) % 64) = (p q).testBit c := by
  have hz : ∀ k < 32, ∀ j, 48 ≤ j → (p k).testBit j = false := fun k hk j hj ↦
    Nat.testBit_lt_two_pow ((hp k hk).trans_le (Nat.pow_le_pow_right (by decide) hj))
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 4 ∧ q = 4 * a + b :=
    ⟨q / 4, q % 4, Nat.mod_lt _ (by decide), by omega⟩
  interval_cases b
  · rw [show (48 * (4 * a + 0) + c) / 64 = 3 * a by omega,
      show (48 * (4 * a + 0) + c) % 64 = c by omega, partPack_zero, Nat.testBit_mod_two_pow,
      Nat.testBit_or, Nat.testBit_shiftLeft]
    simp [show c < 64 by omega, show ¬ 48 ≤ c by omega]
  · by_cases hc16 : c < 16
    · rw [show (48 * (4 * a + 1) + c) / 64 = 3 * a by omega,
        show (48 * (4 * a + 1) + c) % 64 = 48 + c by omega, partPack_zero,
        Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
        hz (4 * a) (by omega) (48 + c) (by omega)]
      simp [show 48 + c < 64 by omega]
    · rw [show (48 * (4 * a + 1) + c) / 64 = 3 * a + 1 by omega,
        show (48 * (4 * a + 1) + c) % 64 = c - 16 by omega, partPack_one,
        Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        show 16 + (c - 16) = c by omega]
      simp [show c - 16 < 64 by omega, show ¬ 32 ≤ c - 16 by omega]
  · by_cases hc32 : c < 32
    · rw [show (48 * (4 * a + 2) + c) / 64 = 3 * a + 1 by omega,
        show (48 * (4 * a + 2) + c) % 64 = 32 + c by omega, partPack_one,
        Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        show 16 + (32 + c) = 48 + c by omega, hz (4 * a + 1) (by omega) (48 + c) (by omega)]
      simp [show 32 + c < 64 by omega]
    · rw [show (48 * (4 * a + 2) + c) / 64 = 3 * a + 2 by omega,
        show (48 * (4 * a + 2) + c) % 64 = c - 32 by omega, partPack_two,
        Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        show 32 + (c - 32) = c by omega]
      simp [show c - 32 < 64 by omega, show ¬ 16 ≤ c - 32 by omega]
  · rw [show (48 * (4 * a + 3) + c) / 64 = 3 * a + 2 by omega,
      show (48 * (4 * a + 3) + c) % 64 = 16 + c by omega, partPack_two,
      Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      show 32 + (16 + c) = 48 + c by omega, hz (4 * a + 2) (by omega) (48 + c) (by omega)]
    simp [show 16 + c < 64 by omega]

/-- χ's product on embeddings has degree below `47`. -/
theorem productOf_lt {a b c : ℕ} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (hc : c < 2 ^ 24) :
    Layer.productOf a b c < 2 ^ 48 := by
  have hk : kappaBits < 2 ^ 24 := Layer.embedMask_lt _
  have hac : a ^^^ c < 2 ^ 24 := Nat.xor_lt_two_pow ha hc
  have h1 : Layer.mulWide kappaBits (a ^^^ c) < 2 ^ 47 := by
    rw [Layer.mulWide, show 64 = 24 + 40 from rfl, Layer.clmul_extend 24 40 _ _ hk]
    exact Eval.clmul_lt 24 (m := 24) (by decide) hk hac
  have h2 : Layer.mulWide b c < 2 ^ 47 := by
    rw [Layer.mulWide, show 64 = 24 + 40 from rfl, Layer.clmul_extend 24 40 _ _ hb]
    exact Eval.clmul_lt 24 (m := 24) (by decide) hb hc
  exact (Nat.xor_lt_two_pow h1 h2).trans (by norm_num)

/-- **A payload's bit `48q + c`** is bit `c` of χ's product of pack `q`. -/
theorem payloadW_bit (B : ℕ → BitVec 64) (j : ℕ) {q c : ℕ} (hq : q < 32) (hc : c < 48) :
    (payloadW B j ((48 * q + c) / 64)).testBit ((48 * q + c) % 64) =
      (Layer.productOf (Layer.embedAt (blockNat B) j q)
        (Layer.embedAt (blockNat B) (keccakAlong j 1) q)
        (Layer.embedAt (blockNat B) (keccakAlong j 2) q)).testBit c := by
  rw [payloadW, testBit_partPack _ (fun k hk ↦ ?_) hq hc, productOf_eq_products B j hq]
  rw [← productOf_eq_products B j hk]
  exact productOf_lt (Layer.embedMask_lt _) (Layer.embedMask_lt _) (Layer.embedMask_lt _)

/-! ## The transposes -/

/-- Limb bit `r` of an element in `ZMod 2`. -/
def limbZ (a : E) (r : ℕ) : ZMod 2 := if limbBit a r then 1 else 0

theorem limbBit_add (a b : E) (r : ℕ) : limbBit (a + b) r = (limbBit a r ^^ limbBit b r) := by
  unfold limbBit limbsOf
  rw [E.add_def]
  split_ifs <;> simp [UInt64.toBitVec_xor, BitVec.getLsbD_xor]

theorem limbZ_add (a b : E) (r : ℕ) : limbZ (a + b) r = limbZ a r + limbZ b r := by
  unfold limbZ
  rw [limbBit_add]
  cases limbBit a r <;> cases limbBit b r <;> decide

theorem limbZ_zero (r : ℕ) : limbZ 0 r = 0 :=
  calc limbZ 0 r = limbZ 0 r + limbZ 0 r := by rw [← limbZ_add, add_zero]
    _ = 0 := CharTwo.add_self_eq_zero _

theorem limbZ_sum (f : ℕ → E) (r : ℕ) :
    ∀ k, limbZ (∑ p ∈ Finset.range k, f p) r = ∑ p ∈ Finset.range k, limbZ (f p) r
  | 0 => by simp [limbZ_zero]
  | k + 1 => by rw [Finset.sum_range_succ, Finset.sum_range_succ, limbZ_add, limbZ_sum f r k]

/-- Two elements with the same limb bits are equal. -/
theorem E_ext_limbBit {a b : E} (h : ∀ r < 192, limbBit a r = limbBit b r) : a = b := by
  have hl : ∀ k < 3, limbsOf a k = limbsOf b k := fun k hk ↦
    BitVec.eq_of_getLsbD_eq fun i hi ↦ by
      have := h (64 * k + i) (by omega)
      unfold limbBit at this
      rwa [show (64 * k + i) / 64 = k by omega, show (64 * k + i) % 64 = i by omega] at this
  rw [← ofLimbsE_limbsOf a, ← ofLimbsE_limbsOf b, ofLimbsE, ofLimbsE, hl 0 (by decide),
    hl 1 (by decide), hl 2 (by decide)]

/-- **The transposes' element**: limb bit `r` is bit `t` of word `m` of row `r`. -/
theorem limbBit_elemW (rows : ℕ → Part) (m : ℕ) {t r : ℕ} (ht : t < 64) (hr : r < 192) :
    limbBit (elemW rows m t).toE r = (rows r m).testBit t := by
  unfold limbBit elemW
  rw [limbsOf_toE]
  have hb := Witness.bit_transpose64 (fun b ↦ UInt64.ofNat (rows (64 * (r / 64) + b) m)) t
    (Nat.mod_lt r (show 0 < 64 by decide))
  simp only [UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat] at hb
  rw [show 64 * (r / 64) + r % 64 = r by omega] at hb
  simp only [ht, decide_true, Bool.true_and] at hb
  unfold toLimbs
  rcases (show r / 64 = 0 ∨ r / 64 = 1 ∨ r / 64 = 2 by omega) with h | h | h <;>
    simp only [h] at hb ⊢ <;> simpa using hb

/-- **Payload bit `64m + t` across the rows is `Σ_{j : bit of payload j} w_j`.** -/
theorem toE_elemW (w : ℕ → E) (pl : ℕ → Part) (m : ℕ) {t : ℕ} (ht : t < 64) :
    (elemW (rowsW w pl) m t).toE =
      ∑ p ∈ Finset.range keccakBits, if ((pl p) m).testBit t then w p else 0 := by
  refine E_ext_limbBit fun r hr ↦ ?_
  have hz : ∀ x y : Bool, (if x then (1 : ZMod 2) else 0) = (if y then 1 else 0) → x = y := by
    decide
  refine hz _ _ ?_
  rw [show (if limbBit (∑ p ∈ Finset.range keccakBits, if ((pl p) m).testBit t then w p else 0) r
      then (1 : ZMod 2) else 0) = limbZ _ r from rfl, limbZ_sum, limbBit_elemW _ m ht hr]
  have hrow := rowsW_bit w pl (r := r) (64 * m + t)
  unfold bitZ at hrow
  rw [show (64 * m + t) / 64 = m by omega, show (64 * m + t) % 64 = t by omega] at hrow
  rw [hrow]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hb : (pl p m).testBit t = true
  · simp only [hb, ↓reduceIte]
    unfold limbZ
    rfl
  · simp only [hb, ↓reduceIte, Bool.false_eq_true, limbZ_zero]
    split_ifs <;> rfl

/-! ## The payloads' loop -/

/-- The array's content: `g` at the positions written, `init` elsewhere. -/
def Written (g init : ℕ → Part) (V : ℕ → Prop) (pl : ℕ → Part) : Prop :=
  ∀ j, (V j → pl j = g j) ∧ (¬ V j → pl j = init j)

theorem Written.congr {g init : ℕ → Part} {V V' : ℕ → Prop} {pl : ℕ → Part}
    (h : ∀ j, V j ↔ V' j) (hi : Written g init V pl) : Written g init V' pl :=
  fun j ↦ ⟨fun hv ↦ (hi j).1 ((h j).2 hv), fun hv ↦ (hi j).2 fun h' ↦ hv ((h j).1 h')⟩

theorem Written.update {g init : ℕ → Part} {V : ℕ → Prop} {pl : ℕ → Part} (k : ℕ)
    (hi : Written g init V pl) : Written g init (fun j ↦ V j ∨ j = k) (Function.update pl k (g k)) := by
  intro j
  rw [Function.update_apply]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · split_ifs with h
    · subst h; rfl
    · exact (hi j).1 (hv.resolve_right h)
  · rw [ite_eq_right (fun h ↦ hv (Or.inr h))]
    exact (hi j).2 fun h ↦ hv (Or.inl h)

/-- A loop whose steps each write some positions writes their union. -/
theorem Written.foldl {α : Type} {g init : ℕ → Part} (f : (ℕ → Part) → α → ℕ → Part)
    (W : α → ℕ → Prop) (L : List α)
    (hf : ∀ a ∈ L, ∀ V pl, Written g init V pl → Written g init (fun j ↦ V j ∨ W a j) (f pl a)) :
    ∀ V pl, Written g init V pl → Written g init (fun j ↦ V j ∨ ∃ a ∈ L, W a j) (L.foldl f pl) := by
  induction L with
  | nil => intro V pl h; exact h.congr fun j ↦ by simp
  | cons a l ih =>
    intro V pl h
    have := ih (fun a' ha' ↦ hf a' (List.mem_cons_of_mem _ ha')) (fun j ↦ V j ∨ W a j) _
      (hf a (by simp) V pl h)
    exact this.congr fun j ↦ by simp [or_assoc]

theorem payloadStep_value (B : ℕ → BitVec 64) {r z x : ℕ} (hz : z < 64) (hx : x < 5) :
    (partPack fun q ↦ (products (embedR (words B (rowPositions r z x)))
      (embedR (words B (rowPositions r z ((x + 1) % 5))))
      (embedR (words B (rowPositions r z ((x + 2) % 5)))) q).toNat) =
      payloadW B (rowPositions r z x) := by
  rw [rowPositions_along hz hx 1, rowPositions_along hz hx 2]
  rfl

/-- **The Rust's loop over `row_positions(r, z)` writes `payloadW` at every position**, whatever
the array held before. -/
theorem payloadsLoop_eq (B : ℕ → BitVec 64) (init : ℕ → Part) {j : ℕ} (hj : j < keccakBits) :
    payloadsLoop B init j = payloadW B j := by
  have hinner : ∀ r z, z < 64 → ∀ V pl, Written (payloadW B) init V pl →
      Written (payloadW B) init (fun j ↦ V j ∨ ∃ x ∈ List.range 5, j = rowPositions r z x)
        ((List.range 5).foldl (payloadStep B r z) pl) := by
    intro r z hz
    refine Written.foldl (payloadStep B r z) (fun x j ↦ j = rowPositions r z x) _ ?_
    intro x hx V pl h
    have hx5 := List.mem_range.1 hx
    have := h.update (rowPositions r z x)
    rw [← payloadStep_value B hz hx5] at this
    exact this
  have hmid : ∀ r, ∀ V pl, Written (payloadW B) init V pl →
      Written (payloadW B) init
        (fun j ↦ V j ∨ ∃ z ∈ List.range 64, ∃ x ∈ List.range 5, j = rowPositions r z x)
        ((List.range 64).foldl (fun pl z ↦ (List.range 5).foldl (payloadStep B r z) pl) pl) := by
    intro r
    refine Written.foldl _ (fun z j ↦ ∃ x ∈ List.range 5, j = rowPositions r z x) _ ?_
    intro z hz V pl h
    exact (hinner r z (List.mem_range.1 hz) V pl h).congr fun j ↦ Iff.rfl
  have hall := Written.foldl (g := payloadW B) (init := init) _
    (fun r j ↦ ∃ z ∈ List.range 64, ∃ x ∈ List.range 5, j = rowPositions r z x) (List.range 5)
    (fun r _ V pl h ↦ hmid r V pl h) (fun _ ↦ False) init
    (fun j ↦ ⟨fun h ↦ h.elim, fun _ ↦ rfl⟩)
  refine (hall j).1 (Or.inr ⟨j / 320, List.mem_range.2 (by simp [keccakBits] at hj; omega), j % 64,
    List.mem_range.2 (by omega), j / 64 % 5, List.mem_range.2 (by omega), ?_⟩)
  simp only [rowPositions]
  omega

/-! ## The transposes' loop -/

theorem sumStep_foldl (weight : E) (rows : ℕ → Part) (m : ℕ) (sums : ℕ → F192Unreduced) :
    ∀ k ≤ 64, ∀ n, ((List.range k).foldl (sumStep weight rows m) sums) n =
      if n / 64 = m ∧ n % 64 < k then
        (sums n).xor (mulUnreduced (toF weight) (elemW rows m (n % 64))) else sums n
  | 0, _, n => by simp
  | k + 1, hk, n => by
    rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := sumStep_foldl weight rows m sums k (by omega)
    simp only [sumStep, Function.update_apply]
    by_cases hn : n = 64 * m + k
    · subst hn
      have h1 : (64 * m + k) / 64 = m := by omega
      have h2 : (64 * m + k) % 64 = k := by omega
      rw [ite_eq_left rfl, ih, ite_eq_right (by omega), h1, h2, ite_eq_left ⟨rfl, by omega⟩]
      rfl
    · rw [ite_eq_right hn, ih n]
      by_cases hc : n / 64 = m ∧ n % 64 < k
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega⟩]
      · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- **The transposes' loop is `addTask`**: each sum gains its term once. -/
theorem sumsLoop_eq (sums : ℕ → F192Unreduced) (weight : E) (rows : ℕ → Part) :
    sumsLoop sums weight rows = addTask sums weight rows := by
  have hout : ∀ k ≤ 24, ∀ n, ((List.range k).foldl
      (fun sums m ↦ (List.range 64).foldl (sumStep weight rows m) sums) sums) n =
      if n / 64 < k then
        (sums n).xor (mulUnreduced (toF weight) (elemW rows (n / 64) (n % 64))) else sums n := by
    intro k
    induction k with
    | zero => intro _ n; simp
    | succ k ih =>
      intro hk n
      rw [List.range_succ (n := k), List.foldl_append, List.foldl_cons, List.foldl_nil,
        sumStep_foldl weight rows k _ 64 le_rfl, ih (by omega) n]
      by_cases hc : n / 64 = k
      · rw [ite_eq_left ⟨hc, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega), hc]
      · rw [ite_eq_right (fun h ↦ hc h.1)]
        by_cases hc' : n / 64 < k
        · rw [ite_eq_left hc', ite_eq_left (by omega)]
        · rw [ite_eq_right hc', ite_eq_right (by omega)]
  funext n
  rw [sumsLoop, hout 24 le_rfl n, addTask]
  by_cases hn : n < 64 * 24
  · rw [ite_eq_left (by omega), ite_eq_left hn]
  · rw [ite_eq_right (by omega), ite_eq_right hn]

/-! ## The sums -/

theorem toE_zero_unreduced : (⟨0, 0, 0⟩ : F192Unreduced).reduce.toE = 0 := by
  simp only [ProverAsm.FieldE.F192Unreduced.reduce_eq, F192.toE, E.zero_def]
  rfl

/-- **The tasks' sums, reduced**: sum `n` is the sum over the tasks of their weight times the
element at `n`. -/
theorem toE_tasks (T : ℕ) (wt : ℕ → E) (rows : ℕ → ℕ → Part) {n : ℕ} (hn : n < 64 * 24) :
    ∀ k ≤ T, ((List.range k).foldl (fun sums task ↦ sumsLoop sums (wt task) (rows task))
      (fun _ ↦ ⟨0, 0, 0⟩) n).reduce.toE =
      ∑ task ∈ Finset.range k, wt task * (elemW (rows task) (n / 64) (n % 64)).toE
  | 0, _ => by simpa using toE_zero_unreduced
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sumsLoop_eq, addTask,
      ite_eq_left hn, ProverAsm.FieldE.toE_reduce_xor, toE_tasks T wt rows hn k (by omega),
      Finset.sum_range_succ]
    congr 1
    exact (ProverAsm.FieldE.toE_mul _ _).trans (by rw [toE_toF])

/-- **The loop's payloads and the transposes' elements**, as `toE_elemW` with `payloadW`. -/
theorem toE_elemW_loop (w : ℕ → E) (B : ℕ → BitVec 64) (init : ℕ → Part) (m : ℕ) {t : ℕ}
    (ht : t < 64) :
    (elemW (rowsW w (payloadsLoop B init)) m t).toE =
      ∑ p ∈ Finset.range keccakBits, if ((payloadW B p) m).testBit t then w p else 0 := by
  rw [toE_elemW _ _ _ ht]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [payloadsLoop_eq B init (Finset.mem_range.1 hp)]

theorem blockNat_blocksOf {W : LayerWitness} (hW : ∀ r g k, W.layer r g k < 2 ^ 64) (r g : ℕ) :
    W.layer r g = blockNat (blocksOf W r g) :=
  funext fun k ↦ by
    simp only [blockNat, blocksOf, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (hW r g k)).symm

/-- **`pack_products_buckets` is `Layer.packProducts`**, the witness's words `u64`s. -/
theorem packProductsW_eq (W : LayerWitness) (hW : ∀ r g k, W.layer r g k < 2 ^ 64) (step : ℕ)
    (claim : KeccakClaim) : packProductsW W step claim = Layer.packProducts W step claim := by
  unfold packProductsW Layer.packProducts
  refine congrArg Array.ofFn (funext fun q ↦ congrArg Array.ofFn (funext fun c ↦ ?_))
  have hn : 48 * q.val + c.val < 64 * 24 := by
    have := q.isLt; have := c.isLt
    simp only [Layer.blockPacks, productBits, embedBits] at *
    omega
  rw [toE_tasks _ _ _ hn _ le_rfl, Layer.sumTasks, Layer.sumRange_eq]
  refine Finset.sum_congr rfl fun task _ ↦ congrArg _ ?_
  rw [toE_elemW_loop _ _ _ _ (Nat.mod_lt _ (by decide)), Layer.blockProductSums, Layer.sumRange_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : c.val < 48 := by
    have := c.isLt; simp only [productBits, embedBits] at this; omega
  rw [payloadW_bit _ j (show q.val < 32 from q.isLt) hc, ← blockNat_blocksOf hW]

end

end ProverAsm.Model.KeccakGkr.Callees
