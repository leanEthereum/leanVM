module

public import ProverAsm.Model.KeccakGkr.Power.RowMaps
public import ProverAsm.Model.KeccakGkr.Power.Value
public import ProverAsm.Model.KeccakGkr.Layer.Product

/-!
# The rows by byte maps are the table's rows

`RowMaps::rows`' row of a group is, at `s`, Layer's `groupRow`: per position, the sum over the
packs of the fold weight times the pack's embedding. Output bit `n` of a position is the sum over
the group's set bits of bit `n` of their images (`testBit_outByte`), so the entry is the sum of
those images (`entryAt_mapRow_images`), and an image is a unit embedding times its pack's weight.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (polyAt groupRow embedAt packOf groupPacks sumRange_eq
  sum_range_mul getD_ofFn_lt rmfeEmbed_lt)
open ProverAsm.Model.KeccakGkr.Eval

@[expose] public section

/-! ## Bits of loops -/

/-- Bit `i` of an `or` loop: some term has it. -/
private theorem testBit_foldl_or (l : List Nat) (g : Nat → Nat) (x i : Nat) :
    (l.foldl (fun r k ↦ r ||| g k) x).testBit i = (x.testBit i || l.any fun k ↦ (g k).testBit i) := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

/-- Bit `i` of an `xor` loop: the `xor` of the terms' bits. -/
private theorem testBit_foldl_xor (l : List Nat) (g : Nat → Nat) (x i : Nat) :
    (l.foldl (fun r k ↦ r ^^^ g k) x).testBit i =
      l.foldl (fun b k ↦ b ^^ (g k).testBit i) (x.testBit i) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [List.foldl_cons, ih, Nat.testBit_xor]

/-- An `any` with one candidate. -/
private theorem any_eq_single {l : List Nat} {f : Nat → Bool} {k₀ : Nat} (hk : k₀ ∈ l)
    (h : ∀ k ∈ l, k ≠ k₀ → f k = false) : l.any f = f k₀ := by
  cases hf : f k₀
  · rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨k, hkl, hfk⟩ := List.any_eq_true.mp hany
    by_cases hkk : k = k₀
    · subst hkk; simp [hf] at hfk
    · simp [h k hkl hkk] at hfk
  · exact List.any_eq_true.mpr ⟨k₀, hk, hf⟩

/-- A sum (`xor`) of two `xor` loops is the loop of the sums. -/
private theorem foldl_bxor_add (l : List Nat) (f g : Nat → Bool) (x y : Bool) :
    l.foldl (fun acc c ↦ acc ^^ (f c ^^ g c)) (x ^^ y) =
      (l.foldl (fun acc c ↦ acc ^^ f c) x ^^ l.foldl (fun acc c ↦ acc ^^ g c) y) := by
  induction l generalizing x y with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    cases x <;> cases y <;> cases f a <;> cases g a <;> rfl

/-- In characteristic two, a term at a sum (`xor`) of bits is the sum of the terms. -/
private theorem ite_foldl_bxor (n : Nat) (f : Nat → Bool) (x : E) :
    (if (List.range n).foldl (fun acc i ↦ acc ^^ f i) false then x else 0) =
      ∑ i ∈ Finset.range n, if f i then x else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ← ih]
    cases (List.range n).foldl (fun acc i ↦ acc ^^ f i) false <;> cases f n <;>
      simp [CharTwo.add_self_eq_zero]

private theorem testBit_ite_shiftLeft (p : Bool) (k i : Nat) :
    ((if p then 1 else 0) <<< k).testBit i = (decide (k = i) && p) := by
  cases p <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- Bit `k` of a byte map: the parity against matrix byte `7 - k`, none from `8` up. -/
private theorem testBit_byteImage (m x k : Nat) :
    (byteImage m x).testBit k =
      (decide (k < 8) && parity8 ((m >>> (8 * (7 - k))) % 256 &&& x)) := by
  rw [byteImage, testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or, testBit_ite_shiftLeft]
  by_cases hk : k < 8
  · rw [any_eq_single (k₀ := k) (List.mem_range.mpr hk) fun k' _ hne ↦ by simp [hne]]
    simp [hk]
  · simp only [hk, decide_false, Bool.false_and]
    rw [List.any_eq_false]
    intro k' hk'
    have : k' ≠ k := by have := List.mem_range.mp hk'; omega
    simp [this]

/-- A byte map is a byte. -/
private theorem byteImage_lt (m x : Nat) : byteImage m x < 2 ^ 8 :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [testBit_byteImage]; simp; omega

/-! ## Byte maps are linear -/

private theorem parity8_eq (y : Nat) :
    parity8 y = (List.range 8).foldl (fun acc c ↦ acc ^^ y.testBit c) false := rfl

/-- The parity of a sum (`xor`) is the sum of the parities. -/
private theorem parity8_xor (a b : Nat) : parity8 (a ^^^ b) = (parity8 a ^^ parity8 b) := by
  simp only [parity8_eq, Nat.testBit_xor]
  rw [← foldl_bxor_add]; rfl

/-- A byte map is GF(2)-linear. -/
private theorem byteImage_xor (m a b : Nat) : byteImage m (a ^^^ b) = byteImage m a ^^^ byteImage m b := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor, testBit_byteImage, Nat.and_xor_distrib_left, parity8_xor]
  cases decide (k < 8) <;> simp

/-- **The `vpshufb` tables are the byte map**: a byte's image is its nibbles' images, summed. -/
theorem nibbleProduct_nibbleTable (m : Nat) {x : Nat} (hx : x < 256) :
    nibbleProduct (nibbleTable m) x = byteImage m x := by
  have hlo : x % 16 = x % 2 ^ 4 := rfl
  have hhi : x / 16 % 16 = (x >>> 4) % 2 ^ 4 := by rw [Nat.shiftRight_eq_div_pow]; rfl
  have hsplit : x = x % 16 ^^^ ((x / 16 % 16) <<< 4) := by
    rw [hlo, hhi]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    by_cases h4 : i < 4
    · simp [h4, show ¬ 4 ≤ i by omega]
    · by_cases h8 : i < 8
      · simp [h4, show 4 ≤ i by omega, show i - 4 < 4 by omega, show 4 + (i - 4) = i by omega]
      · have hxi : x.testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ i by omega)))
        simp [h4, show ¬ i - 4 < 4 by omega, hxi]
  have hy : x / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [nibbleProduct, nibbleTable, nibbleTable, Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt _
    (by decide) : x % 16 < 16), Nat.mul_zero, Nat.shiftLeft_zero,
    show (16 + x / 16 % 16) % 16 = x / 16 % 16 by omega,
    show (16 + x / 16 % 16) / 16 = 1 by omega, Nat.mul_one, ← byteImage_xor, ← hsplit]

/-! ## The value of a row -/

/-- An entry by its bits: `Σ_{n < 192, bit n} s^n`. -/
theorem wordsAt_three_bits (W : Nat → Nat) (s : E) :
    wordsAt 3 W s = ∑ n ∈ Finset.range 192, if (W (n / 64)).testBit (n % 64) then s ^ n else 0 := by
  rw [show 192 = 3 * 64 from rfl, sum_range_mul, wordsAt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bitsAt_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [show (64 * k + i) / 64 = k by omega, show (64 * k + i) % 64 = i by omega, pow_add]
  split <;> simp

/-! ## Bytes side by side -/

/-- A bit of a number below `2`, shifted. -/
private theorem testBit_shiftLeft_of_lt_two {b : Nat} (hb : b < 2) (c i : Nat) :
    (b <<< c).testBit i = (decide (c = i) && b.testBit 0) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : c = i
  · subst h; simp
  · by_cases hci : c ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by decide)
        (show 1 ≤ i - c by omega)))]
      simp [h]
    · simp [h, hci]

/-- Bytes `B r` at bytes `pos r` of a word: byte `pos r₀` is `B r₀`. -/
private theorem testBit_foldl_bytes {l : List Nat} {B pos : Nat → Nat} (hB : ∀ r ∈ l, B r < 2 ^ 8)
    {r₀ : Nat} (hr₀ : r₀ ∈ l) (hpos : ∀ r ∈ l, r ≠ r₀ → pos r ≠ pos r₀) {c : Nat} (hc : c < 8) :
    (l.foldl (fun w r ↦ w ||| B r <<< (8 * pos r)) 0).testBit (8 * pos r₀ + c) = (B r₀).testBit c := by
  rw [testBit_foldl_or, Nat.zero_testBit, Bool.false_or, any_eq_single hr₀ fun r hr hne ↦ ?_]
  · rw [Nat.testBit_shiftLeft, show 8 * pos r₀ + c - 8 * pos r₀ = c by omega]; simp
  · have hp := hpos r hr hne
    rw [Nat.testBit_shiftLeft]
    by_cases hlt : pos r < pos r₀
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hB r hr) (Nat.pow_le_pow_right (by decide)
        (show 8 ≤ 8 * pos r₀ + c - 8 * pos r by omega)))]
      simp
    · simp; omega

/-- `bit(image, n)` is a bit. -/
private theorem imageBit_lt (img : Nat → Nat) (image n : Nat) : imageBit img image n < 2 :=
  Nat.mod_lt _ (by decide)

private theorem testBit_mod_256 (y c : Nat) : (y % 256).testBit c = (decide (c < 8) && y.testBit c) :=
  Nat.testBit_mod_two_pow y 8 c

private theorem testBit_mod_two_zero (y : Nat) : (y % 2).testBit 0 = y.testBit 0 := by
  simp [Nat.testBit_zero]

/-- The rows of a matrix are bits of images. -/
private theorem testBit_matrixOf (img : Nat → Nat) (t o : Nat) {k c : Nat} (hk : k < 8) (hc : c < 8) :
    ((matrixOf img t o >>> (8 * (7 - k))) % 256).testBit c =
      (img ((8 * o + k) / 64 * 256 + (16 * (t / 2) + 8 * (t % 2) + c))).testBit ((8 * o + k) % 64) := by
  have hrow : ∀ k', (List.range 8).foldl (fun row c ↦
      row ||| imageBit img (16 * (t / 2) + 8 * (t % 2) + c) (8 * o + k') <<< c) 0 < 2 ^ 8 := by
    intro k'
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [testBit_foldl_or, Nat.zero_testBit, Bool.false_or, List.any_eq_false]
    intro c' hc'
    rw [testBit_shiftLeft_of_lt_two (imageBit_lt _ _ _)]
    have := List.mem_range.mp hc'
    simp; omega
  rw [testBit_mod_256, decide_eq_true hc, Bool.true_and,
    Nat.testBit_shiftRight, matrixOf,
    testBit_foldl_bytes (pos := fun k ↦ 7 - k) (fun k' _ ↦ hrow k') (List.mem_range.mpr hk)
      (fun k' hk' hne ↦ by have := List.mem_range.mp hk'; omega) hc,
    testBit_foldl_or, Nat.zero_testBit, Bool.false_or,
    any_eq_single (k₀ := c) (List.mem_range.mpr hc) fun c' _ hne ↦ by
      rw [testBit_shiftLeft_of_lt_two (imageBit_lt _ _ _)]; simp [hne],
    testBit_shiftLeft_of_lt_two
      (b := imageBit img (16 * (t / 2) + 8 * (t % 2) + c) (8 * o + k)) (imageBit_lt _ _ _),
    imageBit, testBit_mod_two_zero, Nat.testBit_shiftRight, Nat.add_zero]
  simp

/-! ## Output bytes -/

theorem groupByte_lt (block : Nat → Nat) (j h t : Nat) : groupByte block j h t < 2 ^ 8 :=
  Nat.mod_lt _ (by decide)

/-- The `vpshufb` product of a group's byte is its byte map. -/
private theorem nibbleProduct_groupByte (m : Nat) (block : Nat → Nat) (j h t : Nat) :
    nibbleProduct (nibbleTable m) (groupByte block j h t) = byteImage m (groupByte block j h t) :=
  nibbleProduct_nibbleTable m (groupByte_lt block j h t)

private theorem foldl_bxor_false (l : List Nat) :
    l.foldl (fun b (_ : Nat) ↦ b ^^ false) false = false := by
  induction l <;> simp_all

/-- An output byte is a byte. -/
private theorem outByte_lt (F : PowerField) (fold : Nat → Nat → Nat) (block : Nat → Nat) (j h o : Nat) :
    outByte F fold block j h o < 2 ^ 8 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [outByte, testBit_foldl_xor, Nat.zero_testBit]
  simp only [nibbleProduct_groupByte, testBit_byteImage, show ¬ i < 8 by omega, decide_false,
    Bool.false_and]
  exact foldl_bxor_false _

/-- **An output bit** is the sum, over the group's set bits, of that bit of their images. -/
theorem testBit_outByte (F : PowerField) (fold : Nat → Nat → Nat) (block : Nat → Nat)
    (j h o : Nat) {k : Nat} (hk : k < 8) :
    (outByte F fold block j h o).testBit k =
      (List.range 32).foldl (fun b t ↦ b ^^ (List.range 8).foldl (fun b' c ↦ b' ^^
        ((groupByte block j h t).testBit c &&
          (images F fold ((8 * o + k) / 64 * 256 + (16 * (t / 2) + 8 * (t % 2) + c))).testBit
            ((8 * o + k) % 64))) false) false := by
  rw [outByte, testBit_foldl_xor, Nat.zero_testBit]
  simp only [nibbleProduct_groupByte, testBit_byteImage, hk, decide_true, Bool.true_and, parity8_eq,
    Nat.testBit_and]
  congr 1
  funext b t
  congr 1
  refine foldl_range_congr 8 (fun b' c hc ↦ ?_) _
  rw [testBit_matrixOf _ _ _ hk hc, Bool.and_comm]

/-! ## Rows -/

/-- Bit `n` of an entry of `mapRow` is bit `n % 8` of output byte `n / 8`. -/
private theorem testBit_mapRow_word (F : PowerField) (fold : Nat → Nat → Nat) (block : Nat → Nat)
    (j h n : Nat) :
    ((List.range 8).foldl (fun w r ↦
        w ||| outByte F fold block j h (8 * (n / 64) + r) <<< (8 * r)) 0).testBit (n % 64) =
      (outByte F fold block j h (n / 8)).testBit (n % 8) := by
  have hr : n % 64 / 8 < 8 := by omega
  have key := testBit_foldl_bytes (l := List.range 8)
    (B := fun r ↦ outByte F fold block j h (8 * (n / 64) + r)) (pos := fun r ↦ r)
    (fun r _ ↦ outByte_lt F fold block j h _) (List.mem_range.mpr hr) (fun r _ hne ↦ hne)
    (Nat.mod_lt (n % 64) (by decide : 0 < 8))
  rw [show n % 64 = 8 * (n % 64 / 8) + n % 64 % 8 by omega, key,
    show 8 * (n / 64) + n % 64 / 8 = n / 8 by omega, show n % 64 % 8 = n % 8 by omega]

/-- **A row's entry is the sum of the images** of the group's set bits. -/
theorem entryAt_mapRow_images (F : PowerField) (fold : Nat → Nat → Nat) (block : Nat → Nat)
    (h : Nat) {j : Nat} (hj : j < keccakBits) (s : E) :
    entryAt (mapRow F fold block h) keccakBits j s =
      ∑ t ∈ Finset.range 32, ∑ c ∈ Finset.range 8,
        if (groupByte block j h t).testBit c then
          entryAt (images F fold) 256 (16 * (t / 2) + 8 * (t % 2) + c) s else 0 := by
  rw [mapRow, PowerField.entryAt_setRow hj, wordsAt_three_bits]
  have hbit : ∀ n ∈ Finset.range 192,
      (if ((List.range 8).foldl (fun w r ↦
          w ||| outByte F fold block j h (8 * (n / 64) + r) <<< (8 * r)) 0).testBit (n % 64)
        then s ^ n else 0) =
      ∑ t ∈ Finset.range 32, ∑ c ∈ Finset.range 8,
        if (groupByte block j h t).testBit c &&
            (images F fold (n / 64 * 256 + (16 * (t / 2) + 8 * (t % 2) + c))).testBit (n % 64)
          then s ^ n else 0 := by
    intro n _
    rw [testBit_mapRow_word F fold block j h n, testBit_outByte F fold block j h (n / 8)
      (Nat.mod_lt _ (by decide)), show 8 * (n / 8) + n % 8 = n by omega, ite_foldl_bxor]
    exact Finset.sum_congr rfl fun t _ ↦ ite_foldl_bxor _ _ _
  rw [Finset.sum_congr rfl hbit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [entryAt, wordsAt_three_bits]
  by_cases hA : (groupByte block j h t).testBit c
  · simp only [hA, Bool.true_and, ite_true]
    rfl
  · simp [hA]

/-- An image at `s`: unit embedding `i` times pack `q`'s weight. -/
theorem entryAt_images {F : PowerField} {s : E} (hv : F.Valid s) {fold : Nat → Nat → Nat}
    (hfold : ∀ k < 3, ∀ q < 16, fold k q < 2 ^ 64) {q i : Nat} (hq : q < 16) (hi : i < 16) :
    entryAt (images F fold) 256 (16 * q + i) s =
      polyAt 24 (rmfeEmbed.getD i 0) s * wordsAt 3 (fun k ↦ fold k q) s := by
  have hget : get (imageWide fold) 256 (16 * q + i) =
      addMul 1 3 (fun _ ↦ rmfeEmbed.getD i 0) (fun k ↦ fold k q) (fun _ ↦ 0) := by
    funext kk
    simp only [get, imageWide]
    rw [show (kk * 256 + (16 * q + i)) % 256 % 16 = i by omega,
      show (kk * 256 + (16 * q + i)) % 256 / 16 = q by omega,
      show (kk * 256 + (16 * q + i)) / 256 = kk by omega]
  have he : rmfeEmbed.getD i 0 < 2 ^ 64 := Nat.lt_trans (rmfeEmbed_lt i) (by norm_num)
  have hw := words_addMul (N := 4) (A := 1) (B := 3) (a := fun _ ↦ rmfeEmbed.getD i 0)
    (b := fun k ↦ fold k q) (fun _ _ ↦ he) (fun k hk ↦ hfold k hk q hq) (words_zero 4)
  rw [images, F.reduceRowPortable_at hv (by omega) (by rw [hget]; exact hw 3 (by decide)), hget,
    wordsAt_addMul le_rfl (fun _ _ ↦ he) (fun k hk ↦ hfold k hk q hq), wordsAt_zero_words,
    zero_add, wordsAt_one, show 64 = 24 + 40 from rfl, bitsAt_of_lt (rmfeEmbed_lt i),
    polyAt_eq_bitsAt]

/-- Bit `c < 8` of byte `2q + b` of a group is bit `8b + c` of its pack `q`. -/
theorem testBit_groupByte (block : Nat → Nat) (j h : Nat) {q b c : Nat} (hb : b < 2) (hc : c < 8) :
    (groupByte block j h (2 * q + b)).testBit c =
      (packOf block j (groupPacks * h + q)).testBit (8 * b + c) := by
  simp only [groupByte, packOf, groupPacks]
  rw [testBit_mod_256, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    show 8 * j + 4 * h + (2 * q + b) / 8 = 8 * j + (16 * h + q) / 4 by omega,
    show 8 * ((2 * q + b) % 8) + c = 16 * ((16 * h + q) % 4) + (8 * b + c) by omega]
  simp [hc, show 8 * b + c < 16 by omega]

/-- **`RowMaps::rows` writes the table's rows**: at `s`, entry `j` of group `h`'s row is
`groupRow`'s, `Σ_q fold[q]·emb(pack q)`, `fold k q` the words of the fold weights `foldE`. -/
theorem entryAt_mapRow {F : PowerField} {s : E} (hv : F.Valid s) {fold : Nat → Nat → Nat}
    (hfold : ∀ k < 3, ∀ q < 16, fold k q < 2 ^ 64) {foldE : Array E}
    (hfE : ∀ q < 16, foldE.getD q 0 = wordsAt 3 (fun k ↦ fold k q) s) (block : Nat → Nat)
    (h : Nat) {j : Nat} (hj : j < keccakBits) :
    entryAt (mapRow F fold block h) keccakBits j s = (groupRow s foldE block h).getD j 0 := by
  rw [entryAt_mapRow_images F fold block h hj, groupRow, getD_ofFn_lt _ hj, sumRange_eq,
    show (32 : Nat) = 16 * 2 from rfl, sum_range_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := Finset.mem_range.mp hq
  simp only [embedAt, show embedBits = 24 from rfl, polyAt_embedMask, Finset.sum_filter,
    Finset.mul_sum, show (16 : Nat) = 2 * 8 from rfl, sum_range_mul]
  refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun c hc ↦ ?_
  have hb' := Finset.mem_range.mp hb
  have hc' := Finset.mem_range.mp hc
  rw [testBit_groupByte block j h hb' hc', show (2 * q + b) / 2 = q by omega,
    show (2 * q + b) % 2 = b by omega, show 16 * q + 8 * b + c = 16 * q + (8 * b + c) by ring,
    entryAt_images hv hfold hq' (by omega), getD_keccakInstanceWeights s (by omega), hfE q hq']
  split <;> simp [mul_comm]

end

end ProverAsm.Model.KeccakGkr.Power
