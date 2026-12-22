module

public import ProverAsm.Model.KeccakGkr.Clmul.Products
public import ProverAsm.Lanes.Basic
import ProverAsm.Heavy
public meta import Spec.Prover.KeccakLayer

/-!
# The embedding of a block position's packs: `avx2::embed`

The tier's `kernels::embed` is `avx2::embed` (`kernels.rs:488`) over `embed_vectors`
(`kernels.rs:446`): the 32 packs of eight words, sixteen to a `ymm` register, each pack's three
embedding bytes looked up a nibble at a time in the `NIBBLES` tables (`pshufb`), the bytes shifted
into place within 16-bit lanes, and the two 16-bit halves of each embedding interleaved
(`vpunpck{l,h}wd`). `embedVectors` is its model on Kraken's vector values, the operations as
Kraken's semantics states them (`shuffleBytes`, `mapLanes`, `unpack`, `ofLanes`).

`embedR_eq`: pack `q` of the model is `embedMask` of the pack's sixteen bits, the statement's
embedding, as `kernels::embed_portable` computes it.
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier ProverAsm.Lanes

@[expose] public section

/-! ## The tables -/

/-- The embedding of nibble `n` of a pack with value `v`: the embeddings of instances
`4 n .. 4 n + 3` at its set bits. -/
def nibbleEmb (n v : ℕ) : ℕ :=
  (List.range 4).foldl (fun e t ↦ if v.testBit t then e ^^^ rmfeEmbed.getD (4 * n + t) 0 else e) 0

/-- `NIBBLES[i][v]` (`kernels.rs:216`): byte `i / 4` of the embedding of nibble `i % 4` with value
`v`. -/
def nibbleByte (i v : ℕ) : ℕ := (nibbleEmb (i % 4) v >>> (8 * (i / 4))) % 256

/-- `NIBBLES[i]` as a 128-bit value, entry `v` its byte `v`. -/
def nibTable (i : ℕ) : BitVec 128 :=
  BitVec.ofLanes .W128 .W8 fun j ↦ BitVec.ofNat 8 (nibbleByte i j.val)

/-! ## The model -/

/-- `vpsrlw` by `c`, as Kraken states it. -/
def srl16 (c : ℕ) (a : BitVec 256) : BitVec 256 :=
  a.mapLanes .W16 fun x ↦ if c < 16 then x >>> c else 0

/-- `vpsllw` by `c`, as Kraken states it. -/
def sll16 (c : ℕ) (a : BitVec 256) : BitVec 256 :=
  a.mapLanes .W16 fun x ↦ if c < 16 then x <<< c else 0

/-- `vbroadcasti128`. -/
def bcast (t : BitVec 128) : BitVec 256 := BitVec.ofLanes .W256 .W128 fun _ ↦ t

/-- `_mm256_set1_epi8(x)`. -/
def splat8 (x : BitVec 8) : BitVec 256 := BitVec.ofLanes .W256 .W8 fun _ ↦ x

/-- `_mm256_set1_epi16(x)`. -/
def splat16 (x : BitVec 16) : BitVec 256 := BitVec.ofLanes .W256 .W16 fun _ ↦ x

/-- `_mm256_loadu_si256` of four words. -/
def load4 (words : ℕ → BitVec 64) (p : ℕ) : BitVec 256 :=
  BitVec.ofLanes .W256 .W64 fun j ↦ words (p + j.val)

/-- `look(k, high)` (`kernels.rs:462`): byte `k` of the embedding of each byte, read as a pack's
low byte (`high = 0`) or its high one, from its two nibbles. -/
def look (nib0 nib1 : BitVec 256) (k h : ℕ) : BitVec 256 :=
  (bcast (nibTable (4 * k + 2 * h))).shuffleBytes nib0 ^^^
    (bcast (nibTable (4 * k + 2 * h + 1))).shuffleBytes nib1

/-- The low and the high nibbles of the words `4 half .. 4 half + 3` (`kernels.rs:457`), and
`look(k, h)` on them. -/
def lkReg (words : ℕ → BitVec 64) (half k h : ℕ) : BitVec 256 :=
  let v := load4 words (4 * half)
  look (v &&& splat8 0x0f#8) (srl16 4 v &&& splat8 0x0f#8) k h

/-- `low` (`kernels.rs:468`): bytes `0` and `1` of each pack's embedding. -/
def lowReg (words : ℕ → BitVec 64) (half : ℕ) : BitVec 256 :=
  let lk := lkReg words half
  ((lk 0 0 ^^^ srl16 8 (lk 0 1)) &&& splat16 0x00ff#16) |||
    ((sll16 8 (lk 1 0) ^^^ lk 1 1) &&& splat16 0xff00#16)

/-- `high` (`kernels.rs:475`): byte `2` of each pack's embedding. -/
def highReg (words : ℕ → BitVec 64) (half : ℕ) : BitVec 256 :=
  let lk := lkReg words half
  (lk 2 0 ^^^ srl16 8 (lk 2 1)) &&& splat16 0x00ff#16

/-- One half of `embed_vectors`' loop (`kernels.rs:454`): `first` and `second`, the embeddings'
16-bit halves interleaved. -/
def embedHalf (words : ℕ → BitVec 64) (half : ℕ) : BitVec 256 × BitVec 256 :=
  (BitVec.unpack .W16 false (lowReg words half) (highReg words half),
    BitVec.unpack .W16 true (lowReg words half) (highReg words half))

/-- **`embed_vectors`** (`kernels.rs:446`): register `i < 8`, `out[4 half + c]` the low or high
128 bits (`c / 2`) of `first` or `second` (`c % 2`). -/
def embedVectors (words : ℕ → BitVec 64) (i : ℕ) : BitVec 128 :=
  let fs := embedHalf words (i / 4)
  (if i % 4 % 2 = 0 then fs.1 else fs.2).lane 128 (i % 4 / 2)

/-- **`avx2::embed`** (`kernels.rs:488`): pack `q`, dword `q % 4` of register `q / 4`. -/
def embedR (words : ℕ → BitVec 64) (q : ℕ) : BitVec 32 := (embedVectors words (q / 4)).lane 32 (q % 4)

/-! ## Bits and bytes -/

theorem lane_and {w : ℕ} (a b : BitVec w) (c i : ℕ) : (a &&& b).lane c i = a.lane c i &&& b.lane c i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_lane, BitVec.getLsbD_and, hk, decide_true, Bool.true_and]

theorem lane_or {w : ℕ} (a b : BitVec w) (c i : ℕ) : (a ||| b).lane c i = a.lane c i ||| b.lane c i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getLsbD_lane, BitVec.getLsbD_or, hk, decide_true, Bool.true_and]

theorem toNat_lane {w : ℕ} (x : BitVec w) (c i : ℕ) :
    (x.lane c i).toNat = x.toNat / 2 ^ (c * i) % 2 ^ c := by
  rw [BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- A 16-bit lane is its two bytes. -/
theorem lane16_bytes (x : BitVec 256) (p : ℕ) :
    x.lane 16 p = x.lane 8 (2 * p + 1) ++ x.lane 8 (2 * p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add, toNat_lane, toNat_lane, toNat_lane,
    show 8 * (2 * p + 1) = 16 * p + 8 by ring, show 8 * (2 * p) = 16 * p by ring, pow_add,
    ← Nat.div_div_eq_div_mul]
  omega

theorem byte0_append (x y : BitVec 8) : (x ++ y).lane 8 0 = y := by
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  rw [toNat_lane, BitVec.toNat_append_eq_mul_add]; simp only [Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]; omega

theorem byte1_append (x y : BitVec 8) : (x ++ y).lane 8 1 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  rw [toNat_lane, BitVec.toNat_append_eq_mul_add]; simp only [Nat.mul_one]; omega

/-- Byte `2 p + b` of a map of 16-bit lanes. -/
theorem byte_mapLanes16 (f : BitVec 16 → BitVec 16) (a : BitVec 256) {p : ℕ} (hp : p < 16)
    {b : ℕ} (hb : b < 2) :
    (a.mapLanes .W16 f).lane 8 (2 * p + b) = (f (a.lane 16 p)).lane 8 b := by
  rw [← lane_lane (a.mapLanes .W16 f) 8 2 p b hb]
  exact congrArg (BitVec.lane 8 b) (lane_mapLanes .W16 f a (by decide) p (by simpa using hp))

theorem byte_splat8 (x : BitVec 8) {j : ℕ} (hj : j < 32) : (splat8 x).lane 8 j = x :=
  lane_ofLanes .W256 .W8 _ _ j (by simpa using hj)

theorem byte_splat16 (x : BitVec 16) {p b : ℕ} (hp : p < 16) (hb : b < 2) :
    (splat16 x).lane 8 (2 * p + b) = x.lane 8 b := by
  rw [← lane_lane (splat16 x) 8 2 p b hb]
  exact congrArg (BitVec.lane 8 b) (lane_ofLanes .W256 .W16 _ _ p (by simpa using hp))

/-- Bytes of a broadcast table: byte `m` of the table in either half. -/
theorem byte_bcast (t : BitVec 128) {h m : ℕ} (hh : h < 2) (hm : m < 16) :
    (bcast t).lane 8 (16 * h + m) = t.lane 8 m := by
  rw [← lane_lane (bcast t) 8 16 h m hm]
  exact congrArg (BitVec.lane 8 m) (lane_ofLanes .W256 .W128 _ _ h (by simpa using hh))

theorem byte_nibTable (i : ℕ) {m : ℕ} (hm : m < 16) :
    (nibTable i).lane 8 m = BitVec.ofNat 8 (nibbleByte i m) :=
  lane_ofLanes .W128 .W8 _ _ m (by simpa using hm)

/-- **A lookup**: byte `j` of `pshufb` of a broadcast table by an index below `16`. -/
theorem byte_shuffle (i : ℕ) (idx : BitVec 256) {j : ℕ} (hj : j < 32)
    (hidx : (idx.lane 8 j).toNat < 16) :
    ((bcast (nibTable i)).shuffleBytes idx).lane 8 j =
      BitVec.ofNat 8 (nibbleByte i (idx.lane 8 j).toNat) := by
  rw [lane_shuffleBytes (w := .W256) _ idx j (by simpa using hj)]
  have hmsb : (idx.lane 8 j).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
  simp only [hmsb, Bool.false_eq_true, ite_false]
  rw [Nat.mod_eq_of_lt hidx, byte_bcast _ (by omega) hidx, byte_nibTable _ hidx]

/-- The two bytes of a 16-bit shift right by `4`, each masked to its low nibble. -/
theorem shr4_bytes (x y : BitVec 8) :
    (((x ++ y) >>> 4).lane 8 0 &&& 0x0f#8).toNat = y.toNat / 16 ∧
      (((x ++ y) >>> 4).lane 8 1 &&& 0x0f#8).toNat = x.toNat / 16 := by
  have := x.isLt; have := y.isLt
  constructor <;>
  · rw [BitVec.toNat_and, show (0x0f#8).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      toNat_lane, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_append_eq_mul_add]
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one]
    omega

theorem shr8_bytes (x y : BitVec 8) :
    ((x ++ y) >>> 8).lane 8 0 = x ∧ ((x ++ y) >>> 8).lane 8 1 = 0#8 := by
  have := x.isLt; have := y.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
  · rw [toNat_lane, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_append_eq_mul_add]
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    omega

theorem shl8_bytes (x y : BitVec 8) :
    ((x ++ y) <<< 8).lane 8 0 = 0#8 ∧ ((x ++ y) <<< 8).lane 8 1 = y := by
  have := x.isLt; have := y.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
  · rw [toNat_lane, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_append_eq_mul_add]
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
    omega

theorem and0f_byte (y : BitVec 8) : (y &&& 0x0f#8).toNat = y.toNat % 16 := by
  rw [BitVec.toNat_and, show (0x0f#8).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A 32-bit value from its four bytes. -/
theorem toNat_bytes32 (x : BitVec 32) :
    x.toNat = (x.lane 8 0).toNat + 256 * (x.lane 8 1).toNat + 65536 * (x.lane 8 2).toNat +
      16777216 * (x.lane 8 3).toNat := by
  have := x.isLt
  simp only [toNat_lane, Nat.reducePow, Nat.reduceMul, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-! ## A register's bytes -/

section Half

variable (words : ℕ → BitVec 64) (half : ℕ)

/-- Byte `j` of the loaded words. -/
theorem lane16_load4 {p : ℕ} (hp : p < 16) :
    (load4 words (4 * half)).lane 16 p = (words (4 * half + p / 4)).lane 16 (p % 4) := by
  conv_lhs => rw [show p = 4 * (p / 4) + p % 4 by omega]
  rw [← lane_lane (load4 words (4 * half)) 16 4 (p / 4) (p % 4) (Nat.mod_lt _ (by norm_num))]
  exact congrArg (BitVec.lane 16 (p % 4))
    (lane_ofLanes .W256 .W64 (fun j ↦ words (4 * half + j.val)) _ (p / 4) (by simp; omega))

/-- The register's byte `j`, as a number. -/
noncomputable abbrev yb (j : ℕ) : ℕ := ((load4 words (4 * half)).lane 8 j).toNat

theorem yb_lt (j : ℕ) : yb words half j < 256 := ((load4 words (4 * half)).lane 8 j).isLt

/-- Byte `j` of the low nibbles and of the high nibbles. -/
theorem nib_bytes {j : ℕ} (hj : j < 32) :
    ((load4 words (4 * half) &&& splat8 0x0f#8).lane 8 j).toNat = yb words half j % 16 ∧
      ((srl16 4 (load4 words (4 * half)) &&& splat8 0x0f#8).lane 8 j).toNat =
        yb words half j / 16 := by
  constructor
  · rw [lane_and, byte_splat8 _ hj, and0f_byte]
  · rw [lane_and, byte_splat8 _ hj, srl16, show j = 2 * (j / 2) + j % 2 by omega,
      byte_mapLanes16 _ _ (by omega) (Nat.mod_lt _ (by norm_num))]
    simp only [show (4 : ℕ) < 16 by norm_num, ite_true]
    rw [lane16_bytes, yb]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
    · rw [(shr4_bytes _ _).1, Nat.add_zero]
    · rw [(shr4_bytes _ _).2]

/-- Byte `j` of `look(k, h)`. -/
theorem byte_look (k h : ℕ) {j : ℕ} (hj : j < 32) :
    (lkReg words half k h).lane 8 j =
      BitVec.ofNat 8 (nibbleByte (4 * k + 2 * h) (yb words half j % 16)) ^^^
        BitVec.ofNat 8 (nibbleByte (4 * k + 2 * h + 1) (yb words half j / 16)) := by
  have h0 := (nib_bytes words half hj).1
  have h1 := (nib_bytes words half hj).2
  have := yb_lt words half j
  rw [lkReg, look, lane_xor, byte_shuffle _ _ hj (by omega), byte_shuffle _ _ hj (by omega), h0, h1]

/-- `x` and `0xff`, `0` and `0x00`. -/
theorem and_ff (x : BitVec 8) : x &&& (0x00ff#16).lane 8 0 = x := by
  rw [show (0x00ff#16).lane 8 0 = BitVec.allOnes 8 by decide, BitVec.and_allOnes]

theorem and_00 (x : BitVec 8) : x &&& (0x00ff#16).lane 8 1 = 0#8 := by
  rw [show (0x00ff#16).lane 8 1 = 0#8 by decide, BitVec.and_zero]

theorem and_ff' (x : BitVec 8) : x &&& (0xff00#16).lane 8 1 = x := by
  rw [show (0xff00#16).lane 8 1 = BitVec.allOnes 8 by decide, BitVec.and_allOnes]

theorem and_00' (x : BitVec 8) : x &&& (0xff00#16).lane 8 0 = 0#8 := by
  rw [show (0xff00#16).lane 8 0 = 0#8 by decide, BitVec.and_zero]

theorem byte_srl8 (x : BitVec 256) {p : ℕ} (hp : p < 16) :
    (srl16 8 x).lane 8 (2 * p) = x.lane 8 (2 * p + 1) ∧ (srl16 8 x).lane 8 (2 * p + 1) = 0#8 := by
  have h0 := byte_mapLanes16 (fun x ↦ if 8 < 16 then x >>> 8 else 0) x hp (b := 0) (by norm_num)
  have h1 := byte_mapLanes16 (fun x ↦ if 8 < 16 then x >>> 8 else 0) x hp (b := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  rw [srl16, h0, h1]
  simp only [show (8 : ℕ) < 16 by norm_num, ite_true, lane16_bytes]
  exact ⟨(shr8_bytes _ _).1, (shr8_bytes _ _).2⟩

theorem byte_sll8 (x : BitVec 256) {p : ℕ} (hp : p < 16) :
    (sll16 8 x).lane 8 (2 * p) = 0#8 ∧ (sll16 8 x).lane 8 (2 * p + 1) = x.lane 8 (2 * p) := by
  have h0 := byte_mapLanes16 (fun x ↦ if 8 < 16 then x <<< 8 else 0) x hp (b := 0) (by norm_num)
  have h1 := byte_mapLanes16 (fun x ↦ if 8 < 16 then x <<< 8 else 0) x hp (b := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  rw [sll16, h0, h1]
  simp only [show (8 : ℕ) < 16 by norm_num, ite_true, lane16_bytes]
  exact ⟨(shl8_bytes _ _).1, (shl8_bytes _ _).2⟩

/-- Byte `k < 3` of a pack's embedding from the nibble tables: `look(k, 0)` at its low byte and
`look(k, 1)` at its high one. -/
noncomputable def embByte (k p : ℕ) : BitVec 8 :=
  (BitVec.ofNat 8 (nibbleByte (4 * k) (yb words half (2 * p) % 16)) ^^^
    BitVec.ofNat 8 (nibbleByte (4 * k + 1) (yb words half (2 * p) / 16))) ^^^
  (BitVec.ofNat 8 (nibbleByte (4 * k + 2) (yb words half (2 * p + 1) % 16)) ^^^
    BitVec.ofNat 8 (nibbleByte (4 * k + 2 + 1) (yb words half (2 * p + 1) / 16)))

/-- The bytes of `low` and `high` at pack `p`. -/
theorem low_high_bytes {p : ℕ} (hp : p < 16) :
    (lowReg words half).lane 8 (2 * p) = embByte words half 0 p ∧
      (lowReg words half).lane 8 (2 * p + 1) = embByte words half 1 p ∧
      (highReg words half).lane 8 (2 * p) = embByte words half 2 p ∧
      (highReg words half).lane 8 (2 * p + 1) = 0#8 := by
  have hl := fun k h ↦ byte_look words half k h (j := 2 * p) (by omega)
  have hh := fun k h ↦ byte_look words half k h (j := 2 * p + 1) (by omega)
  have s00 : (splat16 0x00ff#16).lane 8 (2 * p) = (0x00ff#16).lane 8 0 := by
    have := byte_splat16 0x00ff#16 hp (b := 0) (by norm_num); rwa [Nat.add_zero] at this
  have s01 := byte_splat16 0x00ff#16 hp (b := 1) (by norm_num)
  have s10 : (splat16 0xff00#16).lane 8 (2 * p) = (0xff00#16).lane 8 0 := by
    have := byte_splat16 0xff00#16 hp (b := 0) (by norm_num); rwa [Nat.add_zero] at this
  have s11 := byte_splat16 0xff00#16 hp (b := 1) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowReg, lane_or, lane_and, lane_and, lane_xor, lane_xor, (byte_srl8 _ hp).1,
      (byte_sll8 _ hp).1, s00, s10, and_ff, and_00', BitVec.or_zero, hl, hh, embByte]
  · rw [lowReg, lane_or, lane_and, lane_and, lane_xor, lane_xor, (byte_srl8 _ hp).2,
      (byte_sll8 _ hp).2, s01, s11, and_00, and_ff', BitVec.zero_or, hl, hh, embByte]
  · rw [highReg, lane_and, lane_xor, (byte_srl8 _ hp).1, s00, and_ff, hl, hh, embByte]
  · rw [highReg, lane_and, s01, and_00]

end Half

/-! ## The interleave -/

/-- 16-bit lane `l` of `vpunpck{l,h}wd low, high`. -/
theorem lane16_unpack (high? : Bool) (a b : BitVec 256) {l : ℕ} (hl : l < 16) :
    (BitVec.unpack .W16 high? a b).lane 16 l =
      (if l % 2 = 0 then a else b).lane 16 (8 * (l / 8) + (if high? then 4 else 0) + l % 8 / 2) := by
  rw [BitVec.unpack, lane_ofLanes .W256 .W16 _ _ l (by simpa using hl)]
  simp only [LaneWidth.bits, beq_iff_eq]

/-! ## The embedding as nibble lookups -/

/-- The low byte table's byte `k` from its two nibbles. -/
theorem embedLow_bytes : ∀ x < 256, ∀ k < 3,
    (embedLow.getD x 0 >>> (8 * k)) % 256 =
      nibbleByte (4 * k) (x % 16) ^^^ nibbleByte (4 * k + 1) (x / 16) := by
  heavy_decide

/-- The high byte table's byte `k` from its two nibbles. -/
theorem embedHigh_bytes : ∀ x < 256, ∀ k < 3,
    (embedHigh.getD x 0 >>> (8 * k)) % 256 =
      nibbleByte (4 * k + 2) (x % 16) ^^^ nibbleByte (4 * k + 3) (x / 16) := by
  heavy_decide

theorem nibbleByte_lt (i v : ℕ) : nibbleByte i v < 256 := Nat.mod_lt _ (by norm_num)

/-- Byte `k < 3` of the embedding of the pack with bytes `lo`, `hi`. -/
theorem embedMask_byte {lo hi : ℕ} (hlo : lo < 256) (hhi : hi < 256) {k : ℕ} (hk : k < 3) :
    (embedMask (lo + 256 * hi) >>> (8 * k)) % 256 =
      (nibbleByte (4 * k) (lo % 16) ^^^ nibbleByte (4 * k + 1) (lo / 16)) ^^^
        (nibbleByte (4 * k + 2) (hi % 16) ^^^ nibbleByte (4 * k + 2 + 1) (hi / 16)) := by
  rw [embedMask, show (lo + 256 * hi) % 256 = lo by omega,
    show (lo + 256 * hi) / 256 % 256 = hi by omega, Nat.shiftRight_xor_distrib,
    show (256 : ℕ) = 2 ^ 8 from rfl, Nat.xor_mod_two_pow, ← show (256 : ℕ) = 2 ^ 8 from rfl,
    embedLow_bytes lo hlo k hk, embedHigh_bytes hi hhi k hk]

theorem toNat_embByte (words : ℕ → BitVec 64) (half : ℕ) {k p : ℕ} (hk : k < 3) :
    (embByte words half k p).toNat =
      (embedMask (yb words half (2 * p) + 256 * yb words half (2 * p + 1)) >>> (8 * k)) % 256 := by
  rw [embedMask_byte (yb_lt _ _ _) (yb_lt _ _ _) hk, embByte]
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nibbleByte_lt _ _)]

/-! ## The packs -/

/-- A 32-bit lane is its two 16-bit lanes. -/
theorem lane32_halves (x : BitVec 256) (m : ℕ) :
    x.lane 32 m = x.lane 16 (2 * m + 1) ++ x.lane 16 (2 * m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add, toNat_lane, toNat_lane, toNat_lane,
    show 16 * (2 * m + 1) = 32 * m + 16 by ring, show 16 * (2 * m) = 32 * m by ring, pow_add,
    ← Nat.div_div_eq_div_mul]
  omega

/-- **Pack `q` of `embed`**: the 16-bit lanes of `high` and `low` at the pack's place in its
half. -/
theorem embedR_halves (words : ℕ → BitVec 64) (q : ℕ) :
    embedR words q = (highReg words (q / 16)).lane 16 (q % 16) ++ (lowReg words (q / 16)).lane 16 (q % 16) := by
  have hc : q / 4 / 4 = q / 16 := by omega
  rw [embedR, embedVectors, hc, lane_lane _ 32 4 _ _ (Nat.mod_lt _ (by norm_num)), lane32_halves]
  have hm : 4 * (q / 4 % 4 / 2) + q % 4 < 8 := by omega
  split_ifs with h
  · rw [embedHalf, lane16_unpack false _ _ (by omega), lane16_unpack false _ _ (by omega)]
    have i1 : 8 * ((2 * (4 * (q / 4 % 4 / 2) + q % 4) + 1) / 8) + 0 +
        (2 * (4 * (q / 4 % 4 / 2) + q % 4) + 1) % 8 / 2 = q % 16 := by omega
    have i0 : 8 * (2 * (4 * (q / 4 % 4 / 2) + q % 4) / 8) + 0 +
        2 * (4 * (q / 4 % 4 / 2) + q % 4) % 8 / 2 = q % 16 := by omega
    simp only [show (2 * (4 * (q / 4 % 4 / 2) + q % 4) + 1) % 2 = 1 by omega,
      show (2 * (4 * (q / 4 % 4 / 2) + q % 4)) % 2 = 0 by omega, Bool.false_eq_true, ite_true,
      ite_false, Nat.one_ne_zero, i0, i1]
  · rw [embedHalf, lane16_unpack true _ _ (by omega), lane16_unpack true _ _ (by omega)]
    have i1 : 8 * ((2 * (4 * (q / 4 % 4 / 2) + q % 4) + 1) / 8) + 4 +
        (2 * (4 * (q / 4 % 4 / 2) + q % 4) + 1) % 8 / 2 = q % 16 := by omega
    have i0 : 8 * (2 * (4 * (q / 4 % 4 / 2) + q % 4) / 8) + 4 +
        2 * (4 * (q / 4 % 4 / 2) + q % 4) % 8 / 2 = q % 16 := by omega
    simp only [show (2 * (4 * (q / 4 % 4 / 2) + q % 4) + 1) % 2 = 1 by omega,
      show (2 * (4 * (q / 4 % 4 / 2) + q % 4)) % 2 = 0 by omega, ite_true, ite_false,
      Nat.one_ne_zero, i0, i1]

/-- **`avx2::embed` is the statement's embedding**: pack `q` is `embedMask` of the pack's
sixteen bits, bits `16 (q mod 4) ..` of word `q / 4`. -/
theorem embedR_eq (words : ℕ → BitVec 64) (q : ℕ) :
    embedR words q = BitVec.ofNat 32 (embedMask ((words (q / 4)).lane 16 (q % 4)).toNat) := by
  have hp : q % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hpack : ((words (q / 4)).lane 16 (q % 4)).toNat =
      yb words (q / 16) (2 * (q % 16)) + 256 * yb words (q / 16) (2 * (q % 16) + 1) := by
    rw [show (words (q / 4)).lane 16 (q % 4) = (load4 words (4 * (q / 16))).lane 16 (q % 16) by
        rw [lane16_load4 words (q / 16) hp, show 4 * (q / 16) + q % 16 / 4 = q / 4 by omega,
          show q % 16 % 4 = q % 4 by omega],
      lane16_bytes, BitVec.toNat_append_eq_mul_add]
    simp only [yb]; ring
  obtain ⟨b0, b1, b2, b3⟩ := low_high_bytes words (q / 16) hp
  have hE := embedMask_lt (yb words (q / 16) (2 * (q % 16)) + 256 * yb words (q / 16) (2 * (q % 16) + 1))
  have e0 := toNat_embByte words (q / 16) (k := 0) (p := q % 16) (by norm_num)
  have e1 := toNat_embByte words (q / 16) (k := 1) (p := q % 16) (by norm_num)
  have e2 := toNat_embByte words (q / 16) (k := 2) (p := q % 16) (by norm_num)
  apply BitVec.eq_of_toNat_eq
  rw [embedR_halves words q, BitVec.toNat_append_eq_mul_add, lane16_bytes, lane16_bytes,
    BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add, b0, b1, b2, b3, e0, e1, e2,
    BitVec.toNat_ofNat, hpack]
  simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.zero_mod, Nat.reducePow,
    Nat.mul_zero, Nat.mul_one, Nat.reduceMul]
  omega

/-- **`products_clmul` on `avx2::embed`'s packs**: χ's product of the packs' embeddings, with no
hypothesis on the packs. -/
theorem products_embedR (wa wb wc : ℕ → BitVec 64) {q : ℕ} (hq : q < 32) :
    (products (embedR wa) (embedR wb) (embedR wc) q).toNat =
      chiProduct (embedMask ((wa (q / 4)).lane 16 (q % 4)).toNat)
        (embedMask ((wb (q / 4)).lane 16 (q % 4)).toNat)
        (embedMask ((wc (q / 4)).lane 16 (q % 4)).toNat) := by
  rw [products_eq _ _ _ hq, embedR_eq wa q, embedR_eq wb q, embedR_eq wc q]
  have h : ∀ m, (BitVec.ofNat 32 (embedMask m)).toNat = embedMask m := fun m ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((embedMask_lt m).trans (by norm_num))]
  rw [productAt_eq_chiProduct (by rw [h]; exact embedMask_lt _) (by rw [h]; exact embedMask_lt _)
    (by rw [h]; exact embedMask_lt _), h, h, h]

end

end ProverAsm.Model.KeccakGkr.Clmul
