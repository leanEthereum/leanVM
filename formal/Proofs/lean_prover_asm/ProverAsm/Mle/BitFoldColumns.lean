module

public import ProverAsm.Mle.BitFoldRows
public import ProverAsm.Lanes.Basic

/-!
# `BitFold::fold_columns` on the pinned tier

A Rust-shaped model of `avx2::fold_columns` (`crates/prover/primitives/src/bit_fold.rs`), which
`portable::Imp::fold_columns` calls on the pinned tier (AVX2 without GFNI), with the intrinsics as
Kraken's instruction semantics (`Kraken.X64.SIMD`): `vpand`, `vpsrlw`, `vpshufb`, `vpxor`,
`vpunpck{l,h}{bw,wd,dq}`.

For each limb `k` and half `h` of the 64 rows, eight accumulators gather the output bytes
`8k + i` of 32 rows: each input byte's two nibbles index its nibble tables (`columnAcc_byte`). The
unpack network then transposes the accumulators into the rows' words (`transposeReg_byte`), which the
stores place at the rows (`storeWords_byte`). The result: row `p` folds to the sum of the weights of
its set bits (`foldColumns_eq`), as `fold_block_pair` does for a row given row-major.
-/

namespace ProverAsm.Mle

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr Finset ProverAsm.Lanes

@[expose] public section

/-! ## Loops writing disjoint places -/

/-- A loop whose `t`-th body writes `g t x` at the places `R t x` and nothing else, the places of
two bodies disjoint, leaves `g t x` at a place of body `t`. -/
theorem forRange_disjoint {α : Type} (body : Nat → Buf α → Buf α) (R : Nat → Nat → Prop)
    (g : Nat → Nat → α) (b : Buf α) : ∀ n,
    (∀ t < n, ∀ b x, ¬ R t x → body t b x = b x) →
    (∀ t < n, ∀ b x, R t x → body t b x = g t x) →
    (∀ t < n, ∀ t' < n, ∀ x, R t x → R t' x → t = t') →
    ∀ t x, t < n → R t x → forRange n body b x = g t x := by
  intro n
  induction n with
  | zero => intro _ _ _ t x ht; omega
  | succ n ih =>
    intro hframe hval hdisj t x ht hR
    rw [forRange_succ]
    by_cases hn : t = n
    · subst hn; exact hval _ (by omega) _ _ hR
    · rw [hframe n (by omega) _ x fun hR' ↦ hn (hdisj _ ht _ (by omega) _ hR hR'),
        ih (fun t ht ↦ hframe t (by omega)) (fun t ht ↦ hval t (by omega))
          (fun t ht t' ht' ↦ hdisj t (by omega) t' (by omega)) t x (by omega) hR]

/-- A loop whose bodies write nothing at `x` leaves it. -/
theorem forRange_disjoint_frame {α : Type} (body : Nat → Buf α → Buf α) (R : Nat → Nat → Prop)
    (b : Buf α) (x : Nat) : ∀ n, (∀ t < n, ∀ b x, ¬ R t x → body t b x = b x) →
    (∀ t < n, ¬ R t x) → forRange n body b x = b x := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hframe h
    rw [forRange_succ, hframe n (by omega) _ x (h n (by omega)),
      ih (fun t ht ↦ hframe t (by omega)) fun t ht ↦ h t (by omega)]

/-! ## Bytes of registers -/

/-- A `ymm` register from its 32 bytes (`load_at`, `_mm256_set1_epi8`). -/
def ymmOfBytes (f : Nat → BitVec 8) : BitVec 256 := BitVec.ofLanes .W256 .W8 fun p ↦ f p.val

theorem byte_ymmOfBytes (f : Nat → BitVec 8) {j : Nat} (hj : j < 32) :
    (ymmOfBytes f).lane 8 j = f j :=
  lane_ofLanes .W256 .W8 _ _ j hj

theorem lane_and {w : Nat} (a b : BitVec w) (c i : Nat) :
    (a &&& b).lane c i = a.lane c i &&& b.lane c i :=
  BitVec.extractLsb'_and

/-- A byte of a word, read through its 16-bit lane. -/
theorem byte_lane16 (v : BitVec 256) (L m : Nat) (hm : m < 2) :
    (v.lane 16 L).lane 8 m = v.lane 8 (2 * L + m) :=
  lane_lane v 8 2 L m hm

/-- A byte of a word, read through its 32-bit lane. -/
theorem byte_lane32 (v : BitVec 256) (L m : Nat) (hm : m < 4) :
    (v.lane 32 L).lane 8 m = v.lane 8 (4 * L + m) :=
  lane_lane v 8 4 L m hm

/-- A byte of a word, read through its 64-bit lane. -/
theorem byte_lane64 {w : Nat} (v : BitVec w) (L m : Nat) (hm : m < 8) :
    (v.lane 64 L).lane 8 m = v.lane 8 (8 * L + m) :=
  lane_lane v 8 8 L m hm

/-- `_mm256_set1_epi8(0x0f)`. -/
def nibbleMask : BitVec 256 := ymmOfBytes fun _ ↦ 0x0f#8

/-- `_mm256_srli_epi16::<4>` (`vpsrlw $4`): each 16-bit lane shifted right by four. -/
def srli16 (v : BitVec 256) : BitVec 256 := v.mapLanes .W16 fun x ↦ x >>> 4

/-- The low nibble of each byte, `v & mask`. -/
theorem byte_lowNibble (v : BitVec 256) {j : Nat} (hj : j < 32) :
    (v &&& nibbleMask).lane 8 j = v.lane 8 j &&& 0x0f#8 := by
  rw [lane_and, nibbleMask, byte_ymmOfBytes _ hj]

/-- The high nibble of each byte, `srli_epi16::<4>(v) & mask`. -/
theorem byte_highNibble (v : BitVec 256) {j : Nat} (hj : j < 32) :
    (srli16 v &&& nibbleMask).lane 8 j = v.lane 8 j >>> 4 := by
  rw [lane_and, nibbleMask, byte_ymmOfBytes _ hj]
  have hb : (srli16 v).lane 8 j = ((v.lane 16 (j / 2)) >>> 4).lane 8 (j % 2) := by
    have e := byte_lane16 (srli16 v) (j / 2) (j % 2) (by omega)
    rw [show 2 * (j / 2) + j % 2 = j by omega] at e
    have hm := lane_mapLanes (simdW := .W256) .W16 (fun x ↦ x >>> 4) v (by decide) (j / 2)
      (by show j / 2 < 16; omega)
    rw [← e]
    exact congrArg (BitVec.lane 8 (j % 2)) hm
  have hmask : ∀ k < 8, (0x0f#8).getLsbD k = decide (k < 4) := by decide
  rw [hb]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hk, decide_true,
    Bool.true_and]
  by_cases h4 : k < 4
  · have h1 : 4 + (8 * (j % 2) + k) < 16 := by omega
    have h2 : 4 + k < 8 := by omega
    simp only [h1, h2, decide_true, Bool.true_and]
    rw [show 16 * (j / 2) + (4 + (8 * (j % 2) + k)) = 8 * j + (4 + k) by omega, hmask k hk,
      decide_eq_true h4, Bool.and_true]
  · rw [hmask k hk, decide_eq_false h4, Bool.and_false]
    have h2 : ¬ 4 + k < 8 := by omega
    simp [h2]

theorem toNat_and_0f (b : BitVec 8) : (b &&& 0x0f#8).toNat = b.toNat % 16 := by
  rw [BitVec.toNat_and, show (0x0f#8).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_ushiftRight_4 (b : BitVec 8) : (b >>> 4).toNat = b.toNat / 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem msb_of_toNat_lt (b : BitVec 8) (h : b.toNat < 128) : b.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, not_le]
  exact h

/-- `vpshufb` of a table register by an index below `16`: the table's entry at the index, in the
index's 128-bit block. -/
theorem byte_shuffle_table (t : Nat → BitVec 8) (m : BitVec 256) {j : Nat} (hj : j < 32)
    (hm : (m.lane 8 j).toNat < 16) :
    (BitVec.shuffleBytes (w := .W256) (ymmOfBytes t) m).lane 8 j =
      t (16 * (j / 16) + (m.lane 8 j).toNat) := by
  have hmsb := msb_of_toNat_lt (m.lane 8 j) (by omega)
  rw [lane_shuffleBytes (w := .W256) _ _ j hj]
  simp only [hmsb, Bool.false_eq_true, ite_false]
  rw [byte_ymmOfBytes _ (by omega), Nat.mod_eq_of_lt hm]

/-! ## The unpacks -/

theorem ite_toNat (b : Bool) (c : Nat) : (if b = true then c else 0) = c * b.toNat := by
  cases b <;> simp

/-- Byte `j` of `vpunpck{l,h}bw a, b`. -/
theorem byte_unpack8 (high : Bool) (a b : BitVec 256) {j : Nat} (hj : j < 32) :
    (BitVec.unpack (w := .W256) .W8 high a b).lane 8 j =
      if j % 2 = 0 then a.lane 8 (16 * (j / 16) + 8 * high.toNat + j % 16 / 2)
      else b.lane 8 (16 * (j / 16) + 8 * high.toNat + j % 16 / 2) := by
  rw [BitVec.unpack, lane_ofLanes .W256 .W8 _ _ j hj]
  simp only [LaneWidth.bits, beq_iff_eq, Nat.reduceDiv, Nat.reduceMul, ite_toNat]
  split_ifs <;> rfl

/-- Byte `j` of `vpunpck{l,h}wd a, b`. -/
theorem byte_unpack16 (high : Bool) (a b : BitVec 256) {j : Nat} (hj : j < 32) :
    (BitVec.unpack (w := .W256) .W16 high a b).lane 8 j =
      if j / 2 % 2 = 0
      then a.lane 8 (2 * (8 * (j / 2 / 8) + 4 * high.toNat + j / 2 % 8 / 2) + j % 2)
      else b.lane 8 (2 * (8 * (j / 2 / 8) + 4 * high.toNat + j / 2 % 8 / 2) + j % 2) := by
  have hj' : (BitVec.unpack (w := .W256) .W16 high a b).lane 8 j =
      ((BitVec.unpack (w := .W256) .W16 high a b).lane 16 (j / 2)).lane 8 (j % 2) := by
    rw [byte_lane16 _ _ _ (by omega), show 2 * (j / 2) + j % 2 = j by omega]
  rw [hj', BitVec.unpack, lane_ofLanes .W256 .W16 _ _ (j / 2) (by show j / 2 < 16; omega)]
  simp only [LaneWidth.bits, beq_iff_eq, Nat.reduceDiv, Nat.reduceMul, ite_toNat]
  split_ifs <;> exact byte_lane16 _ _ _ (by omega)

/-- Byte `j` of `vpunpck{l,h}dq a, b`. -/
theorem byte_unpack32 (high : Bool) (a b : BitVec 256) {j : Nat} (hj : j < 32) :
    (BitVec.unpack (w := .W256) .W32 high a b).lane 8 j =
      if j / 4 % 2 = 0
      then a.lane 8 (4 * (4 * (j / 4 / 4) + 2 * high.toNat + j / 4 % 4 / 2) + j % 4)
      else b.lane 8 (4 * (4 * (j / 4 / 4) + 2 * high.toNat + j / 4 % 4 / 2) + j % 4) := by
  have hj' : (BitVec.unpack (w := .W256) .W32 high a b).lane 8 j =
      ((BitVec.unpack (w := .W256) .W32 high a b).lane 32 (j / 4)).lane 8 (j % 4) := by
    rw [byte_lane32 _ _ _ (by omega), show 4 * (j / 4) + j % 4 = j by omega]
  rw [hj', BitVec.unpack, lane_ofLanes .W256 .W32 _ _ (j / 4) (by show j / 4 < 8; omega)]
  simp only [LaneWidth.bits, beq_iff_eq, Nat.reduceDiv, Nat.reduceMul, ite_toNat]
  split_ifs <;> exact byte_lane32 _ _ _ (by omega)

/-- The transpose's register for the flags `b1` (`unpack{lo,hi}_epi8`), `b2` (`_epi16`) and
`b3` (`_epi32`), of the eight accumulators `acc[0..8]`: `l01, h01 = pairs(acc[0], acc[1])` and so on,
the quads of `(a, b, c, d)`, then the words of `(x, y)`. -/
def transposeReg (acc : Nat → BitVec 256) (b1 b2 b3 : Bool) : BitVec 256 :=
  let p8 (x y : BitVec 256) := BitVec.unpack (w := .W256) .W8 b1 x y
  BitVec.unpack (w := .W256) .W32 b3
    (BitVec.unpack (w := .W256) .W16 b2 (p8 (acc 0) (acc 1)) (p8 (acc 2) (acc 3)))
    (BitVec.unpack (w := .W256) .W16 b2 (p8 (acc 4) (acc 5)) (p8 (acc 6) (acc 7)))

/-- The first two stages of the transpose on four registers `a base, …, a (base + 3)`: byte `j`
is byte `8 b1 + 4 b2 + (j % 16) / 4 + 16 (j / 16)` of register `base + j % 4`. -/
theorem stage16_byte (a : Nat → BitVec 256) (base : Nat) (b1 b2 : Bool) {j : Nat} (hj : j < 32) :
    (BitVec.unpack (w := .W256) .W16 b2
        (BitVec.unpack (w := .W256) .W8 b1 (a base) (a (base + 1)))
        (BitVec.unpack (w := .W256) .W8 b1 (a (base + 2)) (a (base + 3)))).lane 8 j =
      (a (base + j % 4)).lane 8 (8 * b1.toNat + 4 * b2.toNat + j % 16 / 4 + 16 * (j / 16)) := by
  have h1 := Bool.toNat_le b1
  have h2 := Bool.toNat_le b2
  rw [byte_unpack16 _ _ _ hj]
  split_ifs <;>
  (rw [byte_unpack8 _ _ _ (by omega)]
   split_ifs <;>
   exact congrArg₂ (fun v n ↦ BitVec.lane 8 n v) (congrArg a (by omega)) (by omega))

/-- **The unpack network transposes**: byte `j` of the register of flags `b1 b2 b3` is byte
`8 b1 + 4 b2 + 2 b3 + (j / 8) % 2 + 16 (j / 16)` of accumulator `j % 8`. -/
theorem transposeReg_byte (acc : Nat → BitVec 256) (b1 b2 b3 : Bool) {j : Nat} (hj : j < 32) :
    (transposeReg acc b1 b2 b3).lane 8 j =
      (acc (j % 8)).lane 8
        (8 * b1.toNat + 4 * b2.toNat + 2 * b3.toNat + j / 8 % 2 + 16 * (j / 16)) := by
  have h1 := Bool.toNat_le b1
  have h2 := Bool.toNat_le b2
  have h3 := Bool.toNat_le b3
  simp only [transposeReg]
  rw [byte_unpack32 _ _ _ hj]
  split_ifs with hc
  · have := stage16_byte acc 0 b1 b2
      (j := 4 * (4 * (j / 4 / 4) + 2 * b3.toNat + j / 4 % 4 / 2) + j % 4) (by omega)
    simp only [Nat.zero_add] at this
    rw [this]
    exact congrArg₂ (fun v n ↦ BitVec.lane 8 n v) (congrArg acc (by omega)) (by omega)
  · have := stage16_byte acc 4 b1 b2
      (j := 4 * (4 * (j / 4 / 4) + 2 * b3.toNat + j / 4 % 4 / 2) + j % 4) (by omega)
    rw [this]
    exact congrArg₂ (fun v n ↦ BitVec.lane 8 n v) (congrArg acc (by omega)) (by omega)

/-! ## The model -/

/-- `avx2::Nibbles` entry `e`, table `half`, as a register (`load_at(&t[half], 0)`). -/
def nibbleReg (nibbles : Nat → Nat → Nat → UInt8) (e half : Nat) : BitVec 256 :=
  ymmOfBytes fun i ↦ (nibbles e half i).toBitVec

/-- The body of `fold_columns`' loop over the columns, for column `j` of limb `k` and half `h`:
`v = load_at(col, 32h)`, its nibbles `lo` and `hi`, then for each accumulator `i < 8` the images of
the nibbles in tables `24j + 8k + i` added. -/
def columnStep (nibbles : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8) (k h j : Nat)
    (acc : Nat → BitVec 256) : Nat → BitVec 256 :=
  let v := ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec
  let lo := v &&& nibbleMask
  let hi := srli16 v &&& nibbleMask
  forRange 8 (fun i acc ↦
    let t := 24 * j + 8 * k + i
    let image := BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles t 0) lo ^^^
      BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles t 1) hi
    Function.update acc i (acc i ^^^ image)) acc

/-- The eight accumulators of limb `k` and half `h` over `chunks` columns, from zero. -/
def columnAcc (nibbles : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8) (chunks k h : Nat) :
    Nat → BitVec 256 :=
  forRange chunks (columnStep nibbles cols k h) fun _ ↦ 0

/-- The store of transposed register `t` of half `h`. -/
def storeStep (acc : Nat → BitVec 256) (h t : Nat) (words : Buf (BitVec 64)) : Buf (BitVec 64) :=
  let w := transposeReg acc (t / 4 % 2 == 1) (t / 2 % 2 == 1) (t % 2 == 1)
  let row := 32 * h + 8 * (t / 4) + 4 * (t / 2 % 2) + 2 * (t % 2)
  let words := writeRange words row 2 fun q ↦ (w.lane 128 0).lane 64 q
  writeRange words (row + 16) 2 fun q ↦ (w.lane 128 1).lane 64 q

/-- The stores of the transposed registers into `words`, in the loops' order: register `t` has
the flags of `t`'s three bits, high first, and goes to the rows `row = 32h + 2t` and `row + 1`
(`_mm256_castsi256_si128`) and `row + 16` and `row + 17` (`_mm256_extracti128_si256::<1>`). -/
def storeWords (acc : Nat → BitVec 256) (h : Nat) (words : Buf (BitVec 64)) : Buf (BitVec 64) :=
  forRange 8 (storeStep acc h) words

/-- `F192::new(c0, c1, c2)`. -/
def eOfWords (c0 c1 c2 : BitVec 64) : E :=
  E.ofLimbs (K.ofLane (UInt64.ofBitVec c0)) (K.ofLane (UInt64.ofBitVec c1))
    (K.ofLane (UInt64.ofBitVec c2))

/-- `avx2::fold_columns(tables, cols, out)` on `chunks` columns: per limb `k`, per half `h`, the
accumulators and their stores into `words[k]`; then `out[p] = F192::new(words[0][p], words[1][p],
words[2][p])`. -/
def foldColumns (bf : BitFoldM) (cols : Nat → Nat → UInt8) (chunks : Nat) : Buf E :=
  let words : Nat → Buf (BitVec 64) := fun k ↦
    forRange 2 (fun h words ↦ storeWords (columnAcc bf.nibbles cols chunks k h) h words)
      fun _ ↦ 0
  fun p ↦ eOfWords (words 0 p) (words 1 p) (words 2 p)

/-! ## The accumulators -/

private theorem columnStep_eq (nibbles : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8)
    (k h j : Nat) (acc : Nat → BitVec 256) {i : Nat} (hi : i < 8) :
    columnStep nibbles cols k h j acc i = acc i ^^^
      (BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles (24 * j + 8 * k + i) 0)
          (ymmOfBytes (fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask) ^^^
        BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles (24 * j + 8 * k + i) 1)
          (srli16 (ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask)) := by
  have key : ∀ n, n ≤ 8 → ∀ i, forRange n (fun i acc ↦
      Function.update acc i (acc i ^^^
        (BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles (24 * j + 8 * k + i) 0)
          (ymmOfBytes (fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask) ^^^
        BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles (24 * j + 8 * k + i) 1)
          (srli16 (ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask)))) acc i =
      if i < n then acc i ^^^
        (BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles (24 * j + 8 * k + i) 0)
          (ymmOfBytes (fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask) ^^^
        BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles (24 * j + 8 * k + i) 1)
          (srli16 (ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask))
      else acc i := by
    intro n
    induction n with
    | zero => intro _ i; simp
    | succ n ih =>
      intro hn i
      rw [forRange_succ, Function.update_apply]
      by_cases hin : i = n
      · subst hin
        rw [ite_eq_left rfl, ih (by omega), ite_eq_right (Nat.lt_irrefl _),
          ite_eq_left (Nat.lt_succ_self _)]
      · rw [ite_eq_right hin, ih (by omega)]
        by_cases hlt : i < n
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  have := key 8 le_rfl i
  rw [ite_eq_left hi] at this
  exact this

/-- The byte of one column's image in accumulator `i`: the nibble tables at the byte's nibbles. -/
private theorem image_byte (nibbles : Nat → Nat → Nat → UInt8) (cols : Nat → Nat → UInt8)
    (t h j : Nat) {q : Nat} (hq : q < 32) :
    (BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles t 0)
          (ymmOfBytes (fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask) ^^^
        BitVec.shuffleBytes (w := .W256) (nibbleReg nibbles t 1)
          (srli16 (ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) &&& nibbleMask)).lane 8 q =
      (nibbles t 0 (16 * (q / 16) + (cols j (32 * h + q)).toNat % 16)).toBitVec ^^^
        (nibbles t 1 (16 * (q / 16) + (cols j (32 * h + q)).toNat / 16)).toBitVec := by
  have hlo := byte_lowNibble (ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) hq
  have hhi := byte_highNibble (ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) hq
  rw [byte_ymmOfBytes _ hq] at hlo hhi
  have hn : (cols j (32 * h + q)).toBitVec.toNat < 256 := (cols j (32 * h + q)).toBitVec.isLt
  have hlo' : (BitVec.lane 8 q ((ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) &&&
      nibbleMask)).toNat < 16 := by
    rw [hlo, toNat_and_0f]
    exact Nat.mod_lt _ (by decide)
  have hhi' : (BitVec.lane 8 q (srli16 (ymmOfBytes fun p ↦ (cols j (32 * h + p)).toBitVec) &&&
      nibbleMask)).toNat < 16 := by
    rw [hhi, toNat_ushiftRight_4]
    omega
  rw [lane_xor, nibbleReg, nibbleReg, byte_shuffle_table _ _ hq hlo',
    byte_shuffle_table _ _ hq hhi', hlo, hhi, toNat_and_0f, toNat_ushiftRight_4]
  rfl

/-- `xor` of the bytes of a sum's terms. -/
theorem byteOf_sum (f : Nat → E) (o : Nat) : ∀ n,
    forRange n (fun j acc ↦ acc ^^^ (byteOf (f j) o).toBitVec) 0#8 =
      (byteOf (∑ j ∈ range n, f j) o).toBitVec := by
  intro n
  induction n with
  | zero => rw [forRange_zero, Finset.sum_range_zero, byteOf_zero]; rfl
  | succ n ih => rw [forRange_succ, ih, Finset.sum_range_succ, byteOf_add, UInt8.toBitVec_xor]

/-- The subset sum of a byte, by its two nibbles. -/
theorem subsetSum_nibbles (w : Nat → E) (n : Nat) :
    subsetSum w (n % 16) + subsetSum w ((n / 16 % 16) <<< 4) = subsetSum w (n % 256) := by
  rw [subsetSum, subsetSum, subsetSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [mem_range] at ht
  have h16 : n % 16 = n % 2 ^ 4 := rfl
  have h256 : n % 256 = n % 2 ^ 8 := rfl
  have hd : n / 16 = n / 2 ^ 4 := rfl
  rw [h16, h256, hd, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h4 : t < 4
  · simp [h4, show ¬ 4 ≤ t by omega, ht]
  · have : (n / 16 % 16).testBit (t - 4) = n.testBit t := by
      have e : n / 16 % 16 = n / 2 ^ 4 % 2 ^ 4 := rfl
      rw [e, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp [show t - 4 < 4 by omega, show t - 4 + 4 = t by omega]
    simp [h4, show 4 ≤ t by omega, ht, this]

/-- **The accumulators of limb `k` and half `h`**: byte `q < 32` of accumulator `i < 8` is byte
`8k + i` of the sum over the columns of the subset sums of their bytes at row `32h + q`. -/
theorem columnAcc_byte (weights : Array E) (cols : Nat → Nat → UInt8) (chunks : Nat) {k h i q : Nat}
    (hk : k < 3) (hi : i < 8) (hq : q < 32) :
    (columnAcc (bitFoldNew weights).nibbles cols chunks k h i).lane 8 q =
      (byteOf (∑ j ∈ range chunks, subsetSum (fun t ↦ weights.getD (8 * j + t) 0)
        (cols j (32 * h + q)).toNat) (8 * k + i)).toBitVec := by
  rw [← byteOf_sum]
  simp only [columnAcc]
  induction chunks with
  | zero => simp
  | succ n ih =>
    rw [forRange_succ, forRange_succ, columnStep_eq _ _ _ _ _ _ hi, lane_xor, ih, image_byte _ _ _ _ _ hq]
    congr 1
    have e1 := bitFoldNew_nibbles weights n (o := 8 * k + i) (half := 0) (by omega) (by omega)
      (16 * (q / 16) + (cols n (32 * h + q)).toNat % 16)
    have e2 := bitFoldNew_nibbles weights n (o := 8 * k + i) (half := 1) (by omega) (by omega)
      (16 * (q / 16) + (cols n (32 * h + q)).toNat / 16)
    rw [show 24 * n + (8 * k + i) = 24 * n + 8 * k + i by omega] at e1 e2
    have hn := (cols n (32 * h + q)).toNat_lt
    rw [e1, e2, ← UInt8.toBitVec_xor, ← byteOf_add]
    refine congrArg (fun x ↦ (byteOf x (8 * k + i)).toBitVec) ?_
    rw [byteSums_getD _ (by simp; omega), byteSums_getD _ (by simp [Nat.shiftLeft_eq]; omega)]
    simp only [show (16 * (q / 16) + (cols n (32 * h + q)).toNat % 16) % 16 =
        (cols n (32 * h + q)).toNat % 16 by omega,
      show (16 * (q / 16) + (cols n (32 * h + q)).toNat / 16) % 16 =
        (cols n (32 * h + q)).toNat / 16 % 16 by omega, Nat.mul_zero, Nat.shiftLeft_zero,
      Nat.mul_one]
    rw [subsetSum_nibbles, Nat.mod_eq_of_lt (by simpa using hn)]

/-! ## The stores -/

private theorem decide_toNat (n : Nat) (h : n < 2) : (n == 1).toNat = n := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl

/-- **The stores put the transposed rows in place**: byte `i < 8` of word `32h + r`, `r < 32`, is
byte `r` of accumulator `i`. -/
theorem storeWords_byte (acc : Nat → BitVec 256) (h : Nat) (words : Buf (BitVec 64)) {r i : Nat}
    (hr : r < 32) (hi : i < 8) :
    (storeWords acc h words (32 * h + r)).lane 8 i = (acc i).lane 8 r := by
  let row : Nat → Nat := fun t ↦ 32 * h + 8 * (t / 4) + 4 * (t / 2 % 2) + 2 * (t % 2)
  let R : Nat → Nat → Prop := fun t x ↦
    x = row t ∨ x = row t + 1 ∨ x = row t + 16 ∨ x = row t + 17
  let W : Nat → BitVec 256 := fun t ↦
    transposeReg acc (t / 4 % 2 == 1) (t / 2 % 2 == 1) (t % 2 == 1)
  let g : Nat → Nat → BitVec 64 := fun t x ↦
    if x < row t + 16 then ((W t).lane 128 0).lane 64 (x - row t)
    else ((W t).lane 128 1).lane 64 (x - (row t + 16))
  have hrow : ∀ t, t < 8 → row t = 32 * h + 2 * t := fun t ht ↦ by simp only [row]; omega
  have hv := forRange_disjoint (storeStep acc h) R g words 8
    (fun t ht b x hx ↦ by
      have e := hrow t ht
      simp only [R] at hx
      simp only [storeStep, writeRange]
      split_ifs <;> first | rfl | (exfalso; apply hx; omega))
    (fun t ht b x hx ↦ by
      have e := hrow t ht
      simp only [R] at hx
      simp only [storeStep, writeRange, g, W]
      split_ifs <;> first | omega | congr 2)
    (fun t ht t' ht' x h1 h2 ↦ by
      have e := hrow t ht
      have e' := hrow t' ht'
      simp only [R] at h1 h2
      omega)
    ((r % 16) / 2) (32 * h + r) (by omega) (by
      have e := hrow ((r % 16) / 2) (by omega)
      simp only [R]
      omega)
  rw [storeWords, hv]
  simp only [g, W, hrow _ (show r % 16 / 2 < 8 by omega)]
  split_ifs with hc
  · rw [lane_lane_128 _ _ _ (by omega), byte_lane64 _ _ _ hi, transposeReg_byte _ _ _ _ (by omega),
      decide_toNat _ (by omega), decide_toNat _ (by omega), decide_toNat _ (by omega)]
    exact congrArg₂ (fun v n ↦ BitVec.lane 8 n v) (congrArg acc (by omega)) (by omega)
  · rw [lane_lane_128 _ _ _ (by omega), byte_lane64 _ _ _ hi, transposeReg_byte _ _ _ _ (by omega),
      decide_toNat _ (by omega), decide_toNat _ (by omega), decide_toNat _ (by omega)]
    exact congrArg₂ (fun v n ↦ BitVec.lane 8 n v) (congrArg acc (by omega)) (by omega)

/-- The stores of half `h` write only the rows `32h` to `32h + 31`. -/
theorem storeWords_frame (acc : Nat → BitVec 256) (h : Nat) (words : Buf (BitVec 64)) {x : Nat}
    (hx : x < 32 * h ∨ 32 * h + 32 ≤ x) : storeWords acc h words x = words x := by
  rw [storeWords]
  refine forRange_disjoint_frame _ (fun _ x ↦ 32 * h ≤ x ∧ x < 32 * h + 32) words x 8
    (fun t ht b y hy ↦ ?_) fun t _ h' ↦ ?_
  · simp only [storeStep, writeRange]
    split_ifs <;> first | rfl | (exfalso; apply hy; omega)
  · omega

/-! ## The fold -/

/-- Byte `o % 8` of limb `o / 8` of an element is its byte `o`. -/
theorem byteOf_toBitVec (x : E) (o : Nat) :
    (byteOf x o).toBitVec = (limbOf x (o / 8)).lane.toBitVec.lane 8 (o % 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [byteOf, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, UInt64.toBitVec_shiftRight,
    getLsbD_lane, hk, decide_true, Bool.true_and]
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  congr 1
  simp [BitVec.toNat_umod]
  omega

/-- The words of limb `k` after both halves. -/
private theorem words_byte (bf : BitFoldM) (cols : Nat → Nat → UInt8) (chunks k : Nat) {p i : Nat}
    (hp : p < 64) (hi : i < 8) :
    (forRange 2 (fun h words ↦ storeWords (columnAcc bf.nibbles cols chunks k h) h words)
        (fun _ ↦ 0) p).lane 8 i =
      (columnAcc bf.nibbles cols chunks k (p / 32) i).lane 8 (p % 32) := by
  rw [forRange_succ, forRange_succ, forRange_zero]
  by_cases h0 : p < 32
  · rw [storeWords_frame _ _ _ (Or.inl (by omega)),
      show p = 32 * 0 + p by omega, storeWords_byte _ _ _ (by omega) hi]
    congr 2 <;> omega
  · rw [show p = 32 * 1 + (p - 32) by omega, storeWords_byte _ _ _ (by omega) hi]
    congr 2 <;> omega

/-- A sum of subset sums of a row's bytes is the sum of the weights of the row's set bits. -/
theorem sum_subsetSum_eq_bitDot (weights : Array E) (row : Nat → UInt8) (chunks : Nat) :
    ∑ j ∈ range chunks, subsetSum (fun t ↦ weights.getD (8 * j + t) 0) (row j).toNat =
      bitDot (fun s ↦ weights.getD s 0) row (8 * chunks) := by
  rw [← foldRowLookup_eq, foldRowLookup_byteSums]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [byteSums_getD _ (row j).toNat_lt]

/-- **`fold_columns` folds each row**: slot `p < BLOCK` is the sum of the weights of the set bits of
row `p`, whose byte `j` is `cols[j][p]`. -/
theorem foldColumns_eq (weights : Array E) (cols : Nat → Nat → UInt8) (chunks : Nat) {p : Nat}
    (hp : p < block) :
    foldColumns (bitFoldNew weights) cols chunks p =
      bitDot (fun s ↦ weights.getD s 0) (fun j ↦ cols j p) (8 * chunks) := by
  rw [← sum_subsetSum_eq_bitDot]
  set T := ∑ j ∈ range chunks, subsetSum (fun t ↦ weights.getD (8 * j + t) 0) (cols j p).toNat
  have hlimb : ∀ k, k < 3 → ∀ i, i < 8 →
      (forRange 2 (fun h words ↦ storeWords (columnAcc (bitFoldNew weights).nibbles cols chunks k h)
        h words) (fun _ ↦ 0) p).lane 8 i = (limbOf T k).lane.toBitVec.lane 8 i := by
    intro k hk i hi
    rw [words_byte _ _ _ _ (by simpa [block] using hp) hi, columnAcc_byte _ _ _ hk hi
      (Nat.mod_lt _ (by decide)), show 32 * (p / 32) + p % 32 = p by omega, byteOf_toBitVec,
      show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]
  have hword : ∀ k, k < 3 →
      K.ofLane (UInt64.ofBitVec (forRange 2 (fun h words ↦
        storeWords (columnAcc (bitFoldNew weights).nibbles cols chunks k h) h words)
          (fun _ ↦ 0) p)) = limbOf T k := by
    intro k hk
    apply K.ext
    exact eq_of_lane_eq 8 8 fun i hi ↦ hlimb k hk i hi
  simp only [foldColumns, eOfWords]
  rw [hword 0 (by decide), hword 1 (by decide), hword 2 (by decide)]
  rfl

end

end ProverAsm.Mle
