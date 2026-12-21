module

public import ProverAsm.Lanes.ClmulQwords
public import ProverAsm.Field.Reduce
import ProverAsm.Heavy
public meta import Kraken.X64.SIMD
public meta import Spec.Field

/-!
# The four-lane reduction of `gf2_64x3.rs`

`x86_64::reduce_lanes256` reduces four 128-bit products at once, each qword lane on its own: lane
`i` of the result is `lo ^ g(hi) ^ g(spill)` for the low and high words `lo`, `hi` of lane `i`'s
product, with `g(y) = y ^ y << 1 ^ y << 3 ^ y << 4` computed as `z ^ z << 3` for `z = y ^ y << 1`,
and `g(spill)`, for the bits `spill` that `g(hi)` pushes past `x^63`, one byte looked up by `hi`'s
top nibble in `G_SPILL_256` (`vpshufb`). `x86_64::reduce_halves256` first gathers the low and high
words of the even lanes' and the odd lanes' products (`vpunpcklqdq`, `vpunpckhqdq`).

Both are the statement's `K.reduce` lane by lane (`reduceLanes256_lane`), so `reduce_halves256` is
`gf2_64.rs`'s `reduce` of each lane's product (`reduceHalves256_lane`). The table is checked on its
32 bytes (`gSpill256_lookup`); the rest is proved on symbolic words.
-/

namespace ProverAsm.FieldLanes

open LeanVM.Parameters ProverAsm.Lanes

@[expose] public section

/-! ## The definitions, as in the Rust -/

/-- `G_SPILL_256` (`gf2_64x3.rs:803`), as `vmovdqu` loads it: byte `i` is `g(spill)` for the nibble `n = i % 16`, with
`spill = n ^ n >> 1 ^ n >> 3`. -/
def gSpill256 : BitVec 256 :=
  0xc3d8eef59982b4af6c77415a362d1b00c3d8eef59982b4af6c77415a362d1b00#256

/-- `reduce_lanes256(lo, hi)` (`gf2_64x3.rs:861`): qword `i` is lane `i`'s product `hi[i] · x^64 + lo[i]` reduced. -/
def reduceLanes256 (lo hi : BitVec 256) : BitVec 256 :=
  let gSpill := BitVec.shuffleBytes (w := .W256) gSpill256
    (BitVec.mapLanes (simdW := .W256) .W64 (· >>> 60) hi)
  let z := hi ^^^ BitVec.mapLanes (simdW := .W256) .W64 (· <<< 1) hi
  (lo ^^^ z) ^^^ (gSpill ^^^ BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) z)

/-- `reduce_halves256(even, odd)` (`gf2_64x3.rs:881`): block `j` of `even` holds lane `2 j`'s 128-bit product, block
`j` of `odd` lane `2 j + 1`'s; qword `i` of the result is lane `i`'s product reduced. -/
def reduceHalves256 (even odd : BitVec 256) : BitVec 256 :=
  reduceLanes256 (BitVec.unpack (w := .W256) .W64 false even odd)
    (BitVec.unpack (w := .W256) .W64 true even odd)

/-! ## The table -/

private theorem gSpill256_table : ∀ h : Fin 2, ∀ n : Fin 16,
    (gSpill256.lane 8 (16 * h.val + n.val)).setWidth 64 =
      (K.tailLow (UInt64.ofNat (n.val >>> 3 ^^^ n.val >>> 1 ^^^ n.val))).toBitVec := by
  heavy_decide

/-- **The table**: byte `n` of either block is `g(spill)` of the nibble `n`. -/
theorem gSpill256_lookup (h n : Nat) (hh : h < 2) (hn : n < 16) :
    (gSpill256.lane 8 (16 * h + n)).setWidth 64 =
      (K.tailLow (UInt64.ofNat (n >>> 3 ^^^ n >>> 1 ^^^ n))).toBitVec :=
  gSpill256_table ⟨h, hh⟩ ⟨n, hn⟩

private theorem gSpill256_zero_table : ∀ h : Fin 2, gSpill256.lane 8 (16 * h.val) = 0#8 := by
  heavy_decide

/-- Byte `0` of either block of the table is zero. -/
theorem gSpill256_zero (h : Nat) (hh : h < 2) : gSpill256.lane 8 (16 * h) = 0#8 :=
  gSpill256_zero_table ⟨h, hh⟩

/-! ## The scalar folds -/

/-- `K.tailHigh` reads the top nibble `N` of its word: it is `N >> 3 ^ N >> 1 ^ N`. -/
theorem tailHigh_eq (x : BitVec 64) :
    K.tailHigh (UInt64.ofBitVec x) =
      UInt64.ofNat ((x >>> 60).toNat >>> 3 ^^^ (x >>> 60).toNat >>> 1 ^^^ (x >>> 60).toNat) := by
  have hN : x.toNat >>> 60 < 2 ^ 4 := by
    have := x.isLt
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have h3 : x.toNat >>> 60 >>> 3 < 2 ^ 4 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hN
  have h1 : x.toNat >>> 60 >>> 1 < 2 ^ 4 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hN
  apply UInt64.toNat_inj.mp
  rw [BitVec.toNat_ushiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h3 h1) hN)
      (by decide))]
  simp only [K.tailHigh, UInt64.toNat_xor, UInt64.toNat_shiftRight]
  rw [← Nat.shiftRight_add, ← Nat.shiftRight_add]
  rfl

/-- `g(y) = z ^ z << 3` for `z = y ^ y << 1`. -/
theorem tailLow_toBitVec (y : UInt64) :
    (K.tailLow y).toBitVec =
      (y.toBitVec ^^^ y.toBitVec <<< 1) ^^^ (y.toBitVec ^^^ y.toBitVec <<< 1) <<< 3 := by
  simp only [K.tailLow, UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft]
  simp [BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

/-! ## The lookup -/

/-- Byte `t` of qword `i` of `hi >> 60`, qword by qword: the top nibble of `hi[i]` for `t = 0`,
else zero. -/
theorem lane_mapLanes_shift60 (hi : BitVec 256) (i t : Nat) (hi4 : i < 4) (ht : t < 8) :
    (BitVec.mapLanes (simdW := .W256) .W64 (· >>> 60) hi).lane 8 (8 * i + t) =
      if t = 0 then ((hi.lane 64 i) >>> 60).setWidth 8 else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro s hs
  rw [getLsbD_lane, decide_eq_true hs, Bool.true_and,
    getLsbD_eq_lane _ (8 * (8 * i + t) + s) (c := 64) (by decide),
    show (8 * (8 * i + t) + s) / 64 = i by omega, show (8 * (8 * i + t) + s) % 64 = 8 * t + s by omega,
    lane_mapLanes (simdW := .W256) .W64 _ _ _ i hi4, BitVec.getLsbD_ushiftRight, getLsbD_lane]
  by_cases ht0 : t = 0
  · subst ht0
    simp [getLsbD_lane, hs]
  · simp only [ht0, ↓reduceIte]
    simp [show ¬ 60 + (8 * t + s) < 64 by omega]

/-- **`vpshufb` of `G_SPILL_256` by `hi >> 60`**: qword `i` is the table's byte at `hi[i]`'s top
nibble. -/
theorem lane_shuffleBytes_gSpill (hi : BitVec 256) (i : Nat) (hi4 : i < 4) :
    (BitVec.shuffleBytes (w := .W256) gSpill256
        (BitVec.mapLanes (simdW := .W256) .W64 (· >>> 60) hi)).lane 64 i =
      (gSpill256.lane 8 (16 * (i / 2) + ((hi.lane 64 i) >>> 60).toNat)).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane, decide_eq_true hk, Bool.true_and,
    getLsbD_eq_lane _ (64 * i + k) (c := 8) (by decide),
    show (64 * i + k) / 8 = 8 * i + k / 8 by omega, show (64 * i + k) % 8 = k % 8 by omega,
    lane_shuffleBytes (w := .W256) _ _ _ (by show _ < 32; omega), lane_mapLanes_shift60 hi i (k / 8) hi4 (by omega),
    BitVec.getLsbD_setWidth]
  by_cases hk8 : k < 8
  · have hlt : ((hi.lane 64 i) >>> 60).toNat < 16 := by
      have := (hi.lane 64 i).isLt
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    have hmsb : (((hi.lane 64 i) >>> 60).setWidth 8).msb = false := by
      simp [BitVec.msb_eq_getLsbD_last]
    have htoNat : (((hi.lane 64 i) >>> 60).setWidth 8).toNat % 16 = ((hi.lane 64 i) >>> 60).toNat := by
      rw [BitVec.toNat_setWidth]
      omega
    rw [show k / 8 = 0 by omega]
    simp only [↓reduceIte]
    rw [hmsb, htoNat, Nat.mod_eq_of_lt hk8, show (8 * i + 0) / 16 = i / 2 by omega]
    simp [hk8, hk]
  · simp only [show k / 8 ≠ 0 by omega, ↓reduceIte]
    rw [show (8 * i + k / 8) / 16 = i / 2 by omega]
    simp [gSpill256_zero (i / 2) (by omega), BitVec.getLsbD_of_ge _ k (by omega : 8 ≤ k)]

/-! ## The reductions -/

/-- **`reduce_lanes256` is the statement's `K.reduce`, lane by lane.** -/
theorem reduceLanes256_lane (lo hi : BitVec 256) (i : Nat) (hi4 : i < 4) :
    (reduceLanes256 lo hi).lane 64 i =
      (K.reduce (UInt64.ofBitVec (hi.lane 64 i)) (UInt64.ofBitVec (lo.lane 64 i))).toBitVec := by
  have hlt : ((hi.lane 64 i) >>> 60).toNat < 16 := by
    have := (hi.lane 64 i).isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  simp only [reduceLanes256, lane_xor, lane_mapLanes (simdW := .W256) .W64 _ _ _ i hi4, lane_shuffleBytes_gSpill hi i hi4]
  rw [gSpill256_lookup (i / 2) _ (by omega) hlt, ← tailHigh_eq, K.reduce, UInt64.toBitVec_xor,
    UInt64.toBitVec_xor]
  generalize (K.tailLow (K.tailHigh (UInt64.ofBitVec (hi.lane 64 i)))).toBitVec = T
  rw [tailLow_toBitVec, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofBitVec]
  ac_rfl

/-- **`reduce_halves256` is `reduce` of each lane's product**: qword `i` is `gf2_64.rs`'s `reduce`
of block `i / 2` of `even` for an even lane, of `odd` for an odd one. -/
theorem reduceHalves256_lane (even odd : BitVec 256) (i : Nat) (hi4 : i < 4) :
    (reduceHalves256 even odd).lane 64 i =
      ProverAsm.Field.reduce ((if i % 2 = 0 then even else odd).lane 128 (i / 2)) := by
  rw [reduceHalves256, reduceLanes256_lane _ _ i hi4, lane_unpack (w := .W256) _ _ _ _ i hi4,
    lane_unpack (w := .W256) _ _ _ _ i hi4, ProverAsm.Field.reduce_eq, ← ProverAsm.Field.lane_one,
    ← ProverAsm.Field.lane_zero, lane_lane_128 _ _ 0 (by decide), lane_lane_128 _ _ 1 (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

end

end ProverAsm.FieldLanes
