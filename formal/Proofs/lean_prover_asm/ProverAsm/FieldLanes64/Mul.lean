module

public import ProverAsm.Lanes.ClmulQwords
public import ProverAsm.Field.Reduce
import ProverAsm.Heavy
public meta import Kraken.X64.SIMD
public meta import Spec.Field

/-!
# The prover's `F64` products in vector registers

The pinned tier (`x86v3clmul`: AVX2 and VPCLMULQDQ, no AVX-512) multiplies four `K` lanes in a
`ymm` register by `F64x4::mul` (`crates/prover/primitives/src/field/x4.rs`): the products of the
even qwords (`vpclmulqdq $0x00`) and of the odd ones (`$0x11`), then
`gf2_64x3::x86_64::reduce_halves256`, which pairs the products' low and high words
(`vpunpck{l,h}qdq`) and reduces them by `reduce_lanes256`. `reduce_lanes128` is the same
reduction on an `xmm` register. Here, on a vector of either width (`w`):

- `reduceLanes lo hi`: `reduce_lanes{128,256}`, qword `i` of `hi · x^64 + lo` reduced:
  `lo ^ z ^ g(spill) ^ z << 3` with `z = hi ^ hi << 1`, `g(spill)` looked up by `pshufb` in
  `G_SPILL_256` (`gSpillTable`) at `hi`'s top nibble (`hi >> 60`);
- `reduceHalves even odd`: `reduce_halves256`;
- `mul a b`: `F64x4::mul`, and its two-lane form on an `xmm` register.

Qword `i` of `reduceLanes lo hi` is `reduceLane` of the qwords (`lane_reduceLanes`), which is
`gf2_64::reduce` (`reduceLane_eq`); so qword `i` of `mul a b` is `K`'s product of the qwords `i`
(`lane_mul`), the lane-wise reference `k.map(|k| k * l)` of x4.rs's tests.
-/

namespace ProverAsm.FieldLanes64

open LeanVM.Parameters ProverAsm.Lanes

@[expose] public section

/-! ## The definitions, as in the Rust -/

/-- `g(spill)` for a top nibble `n` of a high word: `spill = n ^ n >> 1 ^ n >> 3`, the bits that
`hi · (x^4 + x^3 + x + 1)` moves past `x^63`, and `g(spill) = spill · (x^4 + x^3 + x + 1)`. -/
def gSpill (n : BitVec 64) : BitVec 64 :=
  let spill := n ^^^ (n >>> 1) ^^^ (n >>> 3)
  spill ^^^ (spill <<< 1) ^^^ (spill <<< 3) ^^^ (spill <<< 4)

/-- One 128-bit block of `G_SPILL_256`: byte `n` is `g(spill)` of the nibble `n` (`gSpill_lane`). -/
def gSpillBlock : BitVec 128 := 0xc3d8eef59982b4af6c77415a362d1b00#128

/-- `G_SPILL_256`, as many blocks as the register holds: `reduce_lanes128` loads its first 16
bytes, `reduce_lanes256` all 32, both copies of `gSpillBlock`. -/
def gSpillTable (w : AvxWidth) : BitVec w.bits :=
  BitVec.ofLanes w .W128 (fun _ ↦ gSpillBlock) (by cases w <;> decide)

/-- `reduce_lanes128`, `reduce_lanes256`: qword `i` is the reduction of `hi[i] · x^64 + lo[i]`. -/
def reduceLanes {w : AvxWidth} (lo hi : BitVec w.bits) : BitVec w.bits :=
  let gSpill := BitVec.shuffleBytes (gSpillTable w) (hi.mapLanes .W64 (· >>> 60))
  let z := hi ^^^ hi.mapLanes .W64 (· <<< 1)
  (lo ^^^ z) ^^^ (gSpill ^^^ z.mapLanes .W64 (· <<< 3))

/-- `reduce_halves256`: qword `i` is the reduction of lane `i`'s product, `even` holding those of
the even lanes and `odd` those of the odd ones, one per 128-bit block. -/
def reduceHalves {w : AvxWidth} (even odd : BitVec w.bits) : BitVec w.bits :=
  reduceLanes (BitVec.unpack .W64 false even odd) (BitVec.unpack .W64 true even odd)

/-- `F64x4::mul` (`w = W256`), and its two-lane form (`w = W128`). -/
def mul {w : AvxWidth} (a b : BitVec w.bits) : BitVec w.bits :=
  reduceHalves (a.clmulQwords b 0x00#8) (a.clmulQwords b 0x11#8)

/-- `reduce_lanes`' qword: the reduction of `hi · x^64 + lo`. -/
def reduceLane (lo hi : BitVec 64) : BitVec 64 :=
  let z := hi ^^^ (hi <<< 1)
  (lo ^^^ z) ^^^ (gSpill (hi >>> 60) ^^^ (z <<< 3))

/-! ## One qword -/

/-- **`reduce_lanes`' qword is `gf2_64::reduce`.** -/
theorem reduceLane_eq (lo hi : BitVec 64) : reduceLane lo hi = Field.reduceHalves lo hi := by
  simp only [reduceLane, gSpill, Field.reduceHalves, BitVec.shiftLeft_xor_distrib,
    ← BitVec.shiftRight_add, ← BitVec.shiftLeft_add]
  ac_rfl

/-- `G_SPILL_256`'s bytes: byte `0` of `gSpill n` is byte `n` of the block, the others zero. -/
theorem gSpill_lane : ∀ n : Fin 16, ∀ b : Fin 8,
    (gSpill (BitVec.ofNat 64 n)).lane 8 b = if b.val = 0 then gSpillBlock.lane 8 n else 0#8 := by
  heavy_decide

/-- Byte `r` of block `q` of the table is byte `r` of `gSpillBlock`. -/
theorem lane_gSpillTable {w : AvxWidth} (q r : Nat) (hq : q < w.bits / 128) (hr : r < 16) :
    (gSpillTable w).lane 8 (16 * q + r) = gSpillBlock.lane 8 r := by
  rw [← lane_lane _ 8 16 q r hr, gSpillTable]
  exact congrArg (BitVec.lane 8 r) (lane_ofLanes w .W128 _ _ q hq)

/-- The bytes of a top nibble `y >> 60`: the nibble, then zeros. -/
theorem lane_shiftRight_60 (y : BitVec 64) (b : Nat) (hb : b < 8) :
    ((y >>> 60).lane 8 b).msb = false ∧
      ((y >>> 60).lane 8 b).toNat % 16 = if b = 0 then (y >>> 60).toNat else 0 := by
  have hy : (y >>> 60).toNat < 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := y.isLt
    omega
  have hv : ((y >>> 60).lane 8 b).toNat = if b = 0 then (y >>> 60).toNat else 0 := by
    rw [BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    split
    · subst_vars
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt (by omega)
    · have h16 : 16 ≤ 2 ^ (8 * b) := Nat.pow_le_pow_right (n := 2) (by omega)
        (show 4 ≤ 8 * b by omega)
      rw [Nat.div_eq_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · rw [BitVec.msb_eq_decide, hv]
    split <;> simp; omega
  · rw [hv]
    split
    · exact Nat.mod_eq_of_lt hy
    · rfl

/-- Byte `j` of a qword lane is byte `j mod 8` of qword `j / 8`. -/
theorem lane_8_of_lane_64 {w : Nat} (v : BitVec w) (i b : Nat) (hb : b < 8) :
    (v.lane 64 i).lane 8 b = v.lane 8 (8 * i + b) :=
  lane_lane v 8 8 i b hb

/-- **The table lookup's qword `i`** is `g(spill)` of qword `i`'s top nibble. -/
theorem lane_gSpill {w : AvxWidth} (hi : BitVec w.bits) (i : Nat) (hi' : i < w.bits / 64) :
    (BitVec.shuffleBytes (gSpillTable w) (hi.mapLanes .W64 (· >>> 60))).lane 64 i =
      gSpill (hi.lane 64 i >>> 60) := by
  apply eq_of_lane_eq 8 8
  intro b hb
  have hj : 8 * i + b < w.bits / 8 := by cases w <;> simp only [AvxWidth.bits] at hi' ⊢ <;> omega
  have hq : (8 * i + b) / 16 < w.bits / 128 := by
    cases w <;> simp only [AvxWidth.bits] at hi' ⊢ <;> omega
  have hm : (hi.mapLanes .W64 (· >>> 60)).lane 8 (8 * i + b) = (hi.lane 64 i >>> 60).lane 8 b := by
    rw [← lane_8_of_lane_64 _ i b hb]
    exact congrArg (BitVec.lane 8 b) (lane_mapLanes .W64 _ hi _ i hi')
  obtain ⟨hmsb, hnat⟩ := lane_shiftRight_60 (hi.lane 64 i) b hb
  have hn : (hi.lane 64 i >>> 60).toNat < 16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (hi.lane 64 i).isLt
    omega
  rw [lane_8_of_lane_64 _ i b hb, lane_shuffleBytes _ _ _ hj, hm, hmsb, hnat]
  simp only [Bool.false_eq_true, ite_false]
  rw [lane_gSpillTable _ _ hq (by split <;> omega)]
  have hg := gSpill_lane ⟨_, hn⟩ ⟨b, hb⟩
  rw [show BitVec.ofNat 64 (hi.lane 64 i >>> 60).toNat = hi.lane 64 i >>> 60 from
    BitVec.ofNat_toNat 64 _] at hg
  rw [hg]
  by_cases hb0 : b = 0
  · simp [hb0]
  · simp only [hb0, ite_false]
    decide

/-- **Qword `i` of `reduce_lanes`** is the reduction of the qwords `i`. -/
theorem lane_reduceLanes {w : AvxWidth} (lo hi : BitVec w.bits) (i : Nat) (hi' : i < w.bits / 64) :
    (reduceLanes lo hi).lane 64 i = reduceLane (lo.lane 64 i) (hi.lane 64 i) := by
  simp only [reduceLanes, reduceLane, lane_xor, lane_gSpill hi i hi',
    lane_mapLanes .W64 _ _ _ i hi', LaneWidth.bits]

/-- Qword `i` of the products of the even qwords (`$0x00`) and of the odd ones (`$0x11`): the low
(`h = 0`) or high (`h = 1`) word of lane `2 · (i / 2) + j`'s product, `j = 0` for the even. -/
theorem lane_clmulQwords_64 {w : AvxWidth} (a b : BitVec w.bits) (imm : BitVec 8) (blk h : Nat)
    (hblk : blk < w.bits / 128) (hh : h < 2) :
    (a.clmulQwords b imm).lane 64 (2 * blk + h) =
      (BitVec.clmul (a.lane 64 (2 * blk + if imm.getLsbD 0 then 1 else 0))
        (b.lane 64 (2 * blk + if imm.getLsbD 4 then 1 else 0))).lane 64 h := by
  rw [← lane_clmulQwords a b imm blk hblk]
  exact (lane_lane _ 64 2 blk h hh).symm

/-- **Qword `i` of `F64x4::mul`** (and of its two-lane form) is the reduced product of the
qwords `i`. -/
theorem lane_mul_eq_reduce {w : AvxWidth} (a b : BitVec w.bits) (i : Nat) (hi : i < w.bits / 64) :
    (mul a b).lane 64 i = Field.reduce (BitVec.clmul (a.lane 64 i) (b.lane 64 i)) := by
  have hblk : i / 2 < w.bits / 128 := by cases w <;> simp only [AvxWidth.bits] at hi ⊢ <;> omega
  -- The products of the even lanes (`$0x00`) and of the odd ones (`$0x11`), word by word.
  have hE0 : (a.clmulQwords b 0x00#8).lane 64 (2 * (i / 2)) =
      (BitVec.clmul (a.lane 64 (2 * (i / 2))) (b.lane 64 (2 * (i / 2)))).lane 64 0 :=
    lane_clmulQwords_64 a b _ _ 0 hblk (by omega)
  have hE1 : (a.clmulQwords b 0x00#8).lane 64 (2 * (i / 2) + 1) =
      (BitVec.clmul (a.lane 64 (2 * (i / 2))) (b.lane 64 (2 * (i / 2)))).lane 64 1 :=
    lane_clmulQwords_64 a b _ _ 1 hblk (by omega)
  have hO0 : (a.clmulQwords b 0x11#8).lane 64 (2 * (i / 2)) =
      (BitVec.clmul (a.lane 64 (2 * (i / 2) + 1)) (b.lane 64 (2 * (i / 2) + 1))).lane 64 0 :=
    lane_clmulQwords_64 a b _ _ 0 hblk (by omega)
  have hO1 : (a.clmulQwords b 0x11#8).lane 64 (2 * (i / 2) + 1) =
      (BitVec.clmul (a.lane 64 (2 * (i / 2) + 1)) (b.lane 64 (2 * (i / 2) + 1))).lane 64 1 :=
    lane_clmulQwords_64 a b _ _ 1 hblk (by omega)
  rw [mul, reduceHalves, lane_reduceLanes _ _ i hi, lane_unpack _ _ _ _ i hi,
    lane_unpack _ _ _ _ i hi, reduceLane_eq, Field.reduce, ← Field.lane_zero, ← Field.lane_one]
  simp only [Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp only [h, ite_true]
    rw [hE0, hE1, show 2 * (i / 2) = i by omega]
  · simp only [h, Nat.one_ne_zero, ite_false]
    rw [hO0, hO1, show 2 * (i / 2) + 1 = i by omega]

/-- **`F64x4::mul` is `K`'s product in each lane**: qword `i` of `mul a b` is the lane of the
product of the `K` words of the qwords `i` of `a` and `b`, the lane-wise reference
`k.map(|k| k * l)`. -/
theorem lane_mul {w : AvxWidth} (a b : BitVec w.bits) (i : Nat) (hi : i < w.bits / 64) :
    (mul a b).lane 64 i =
      (K.ofLane (UInt64.ofBitVec (a.lane 64 i)) * K.ofLane (UInt64.ofBitVec (b.lane 64 i))).lane.toBitVec := by
  rw [lane_mul_eq_reduce a b i hi]
  exact Field.reduce_clmul (K.ofLane (UInt64.ofBitVec (a.lane 64 i)))
    (K.ofLane (UInt64.ofBitVec (b.lane 64 i)))

/-- `F64x4::mul`'s four lanes. -/
theorem lane_mul_w256 (a b : BitVec 256) (i : Nat) (hi : i < 4) :
    (mul (w := .W256) a b).lane 64 i =
      (K.ofLane (UInt64.ofBitVec (a.lane 64 i)) * K.ofLane (UInt64.ofBitVec (b.lane 64 i))).lane.toBitVec :=
  lane_mul (w := .W256) a b i hi

/-- The two-lane form's two lanes. -/
theorem lane_mul_w128 (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    (mul (w := .W128) a b).lane 64 i =
      (K.ofLane (UInt64.ofBitVec (a.lane 64 i)) * K.ofLane (UInt64.ofBitVec (b.lane 64 i))).lane.toBitVec :=
  lane_mul (w := .W128) a b i hi

end

end ProverAsm.FieldLanes64
