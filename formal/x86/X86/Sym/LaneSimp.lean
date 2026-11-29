module

public import X86.Sym.Basic
public import X86.Sym.Lanes

/-!
# 64-bit lanes of symbolic vectors

A lane of a vector instruction's value is the scalar operation on lanes of its operands: lanes survive the
zero-extension of a VEX write (`lane_vext`) and the low bits an operation reads (`lane_vlow`), the lanes of
`VSym.lanes4` are its scalars (`lane_lanes4_*`), a lane of `clmulLanes` is half of one carry-less product
(`extractLsb'_clmulLanes_at`), a lane of an `ofLanes` its lane (`extractLsb'_ofLanes64_at`).
-/

namespace BitVec

public section

theorem extractLsb'_extractLsb' {n : Nat} (x : BitVec n) (a b c d : Nat) (h : b + d ≤ c) :
    (x.extractLsb' a c).extractLsb' b d = x.extractLsb' (a + b) d := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_extractLsb', hi, decide_true, Bool.true_and, show b + i < c by omega]
  rw [Nat.add_assoc]

/-- A lane of a vector widened with zeros. -/
theorem extractLsb'_setWidth_wide {n : Nat} (x : BitVec n) (m s d : Nat) (h : n ≤ m) :
    (x.setWidth m).extractLsb' s d = x.extractLsb' s d := by
  apply eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_extractLsb', getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hs : s + i < m
  · simp [hs]
  · simp only [hs, decide_false, Bool.false_and]
    rw [getLsbD_of_ge _ _ (by omega)]

/-- A lane of the low bits. -/
theorem extractLsb'_take {n : Nat} (x : BitVec n) (k s d : Nat) (h : s + d ≤ k) :
    (x.take k).extractLsb' s d = x.extractLsb' s d := by
  unfold BitVec.take
  rw [extractLsb'_extractLsb' _ _ _ _ _ h, Nat.zero_add]

/-- A 64-bit lane of 128-bit lanes `ofLanes` builds: half of one of them. -/
theorem extractLsb'_ofLanes128 {n : Nat} (f : Nat → BitVec 128) (l q : Nat) (hl : l < n / 128) (hq : q < 2) :
    (BitVec.ofLanes n 128 f).extractLsb' (128 * l + 64 * q) 64 = (f l).extractLsb' (64 * q) 64 := by
  have := lane_ofLanes (w := n) f (i := l) (by decide) hl
  unfold BitVec.lane at this
  rw [← extractLsb'_extractLsb' (BitVec.ofLanes n 128 f) (128 * l) (64 * q) 128 64 (by omega), this]

/-- A 64-bit lane of 64-bit lanes `ofLanes` builds. -/
theorem extractLsb'_ofLanes64 {n : Nat} (f : Nat → BitVec 64) (i : Nat) (hi : i < n / 64) :
    (BitVec.ofLanes n 64 f).extractLsb' (64 * i) 64 = f i := by
  have := lane_ofLanes (w := n) f (i := i) (by decide) hi
  unfold BitVec.lane at this
  exact this

/-- **A lane of `clmulLanes`**: half of the carry-less product of the lanes the immediate picks. -/
theorem extractLsb'_clmulLanes {n : Nat} (a b : BitVec n) (imm : BitVec 8) (l q : Nat) (hl : l < n / 128)
    (hq : q < 2) :
    (BitVec.clmulLanes a b imm).extractLsb' (128 * l + 64 * q) 64 =
      (BitVec.clmul (a.lane 64 (2 * l + (imm.getLsbD 0).toNat))
        (b.lane 64 (2 * l + (imm.getLsbD 4).toNat))).extractLsb' (64 * q) 64 := by
  unfold BitVec.clmulLanes
  exact extractLsb'_ofLanes128 _ l q hl hq

/-- `extractLsb'_clmulLanes` at a lane's bit offset `s`, as simp meets it. -/
theorem extractLsb'_clmulLanes_at {n : Nat} (a b : BitVec n) (imm : BitVec 8) (s : Nat) (hs : s % 64 = 0)
    (hn : s + 64 ≤ n) (hn' : n % 128 = 0) :
    (BitVec.clmulLanes a b imm).extractLsb' s 64 =
      (BitVec.clmul (a.lane 64 (2 * (s / 128) + (imm.getLsbD 0).toNat))
        (b.lane 64 (2 * (s / 128) + (imm.getLsbD 4).toNat))).extractLsb' (s % 128) 64 := by
  have hs' : s % 128 % 64 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 128)]; exact hs
  have h1 : 128 * (s / 128) + 64 * (s % 128 / 64) = s := by
    have := Nat.div_add_mod s 128; have := Nat.div_add_mod (s % 128) 64; omega
  have h2 : 64 * (s % 128 / 64) = s % 128 := by have := Nat.div_add_mod (s % 128) 64; omega
  have h := extractLsb'_clmulLanes a b imm (s / 128) (s % 128 / 64) (by omega) (by omega)
  rw [h1, h2] at h
  exact h

/-- `extractLsb'_ofLanes64` at a lane's bit offset `s`. -/
theorem extractLsb'_ofLanes64_at {n : Nat} (f : Nat → BitVec 64) (s : Nat) (hs : s % 64 = 0) (hn : s + 64 ≤ n) :
    (BitVec.ofLanes n 64 f).extractLsb' s 64 = f (s / 64) := by
  have h := extractLsb'_ofLanes64 (n := n) f (s / 64) (by omega)
  rw [show 64 * (s / 64) = s by omega] at h
  exact h

/-- The bits of an 8-bit immediate. -/
theorem getLsbD_ofNat8_toNat (imm i : Nat) (hi : i < 8) :
    ((BitVec.ofNat 8 imm).getLsbD i).toNat = imm / 2 ^ i % 2 := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : imm / 2 ^ i % 2 = 1 <;> simp [h] <;> omega

theorem toNat_lanes4 (a b c d : BitVec 64) :
    ((d ++ c ++ (b ++ a)).setWidth 512).toNat = a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat + 2 ^ 192 * d.toNat := by
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append_eq_mul_add, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_append_eq_mul_add]
  omega

/-- The lanes of four lanes, as `VSym.lanes4` evaluates. -/
theorem extractLsb'_lanes4_0 (a b c d : BitVec 64) : ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 0 64 = a := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem extractLsb'_lanes4_64 (a b c d : BitVec 64) : ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 64 64 = b := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem extractLsb'_lanes4_128 (a b c d : BitVec 64) :
    ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 128 64 = c := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem extractLsb'_lanes4_192 (a b c d : BitVec 64) :
    ((d ++ c ++ (b ++ a)).setWidth 512).extractLsb' 192 64 = d := by
  apply eq_of_toNat_eq
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  rw [extractLsb'_toNat, toNat_lanes4, Nat.shiftRight_eq_div_pow]; omega

theorem extractLsb'_not {n : Nat} (x : BitVec n) (s d : Nat) (h : s + d ≤ n) :
    (~~~x).extractLsb' s d = ~~~(x.extractLsb' s d) := by
  apply eq_of_getLsbD_eq; intro i hi
  simp [hi, show s + i < n by omega]

/-- `extractLsb'_ofLanes128` at a lane's bit offset `s`. -/
theorem extractLsb'_ofLanes128_at {n : Nat} (f : Nat → BitVec 128) (s : Nat) (hs : s % 64 = 0)
    (hn : s + 64 ≤ n) (hn' : n % 128 = 0) :
    (BitVec.ofLanes n 128 f).extractLsb' s 64 = (f (s / 128)).extractLsb' (s % 128) 64 := by
  have hs' : s % 128 % 64 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 128)]; exact hs
  have h1 : 128 * (s / 128) + 64 * (s % 128 / 64) = s := by
    have := Nat.div_add_mod s 128; have := Nat.div_add_mod (s % 128) 64; omega
  have h2 : 64 * (s % 128 / 64) = s % 128 := by have := Nat.div_add_mod (s % 128) 64; omega
  have h := extractLsb'_ofLanes128 (n := n) f (s / 128) (s % 128 / 64) (by omega) (by omega)
  rw [h1, h2] at h
  exact h

theorem packedBinOp64_unfold (op : BitVec 64 → BitVec 64 → BitVec 64) {w : Nat} (a b : BitVec w) (h : 64 ≤ w) :
    BitVec.packedBinOp 64 op a b =
      (BitVec.append (BitVec.packedBinOp 64 op (a.drop 64) (b.drop 64)) (op (a.take 64) (b.take 64))).setWidth w := by
  rw [BitVec.packedBinOp.eq_1]
  simp only [show ¬(64 = 0 ∨ w < 64) by omega, dite_false]

theorem extractLsb'_append_lo {m : Nat} (x : BitVec m) (y : BitVec 64) : (BitVec.append x y).extractLsb' 0 64 = y := by
  apply eq_of_getLsbD_eq; intro t ht
  simp only [getLsbD_extractLsb', ht, decide_true, Bool.true_and, Nat.zero_add]
  show (x ++ y).getLsbD _ = _
  rw [getLsbD_append]
  simp [ht]

theorem extractLsb'_append_hi {m : Nat} (x : BitVec m) (y : BitVec 64) (s : Nat) :
    (BitVec.append x y).extractLsb' (64 + s) 64 = x.extractLsb' s 64 := by
  apply eq_of_getLsbD_eq; intro t ht
  simp only [getLsbD_extractLsb', ht, decide_true, Bool.true_and]
  show (x ++ y).getLsbD _ = _
  rw [getLsbD_append]
  simp only [show ¬(64 + s + t < 64) by omega, ↓reduceIte]
  congr 1; omega

/-- A lane of `packedBinOp` of 64-bit lanes (`VPADDQ`): the operation on the operands' lanes. -/
theorem extractLsb'_packedBinOp64 (op : BitVec 64 → BitVec 64 → BitVec 64) :
    ∀ (i w : Nat) (a b : BitVec w), 64 * (i + 1) ≤ w →
      (BitVec.packedBinOp 64 op a b).extractLsb' (64 * i) 64 =
        op (a.extractLsb' (64 * i) 64) (b.extractLsb' (64 * i) 64)
  | 0, w, a, b, h => by
    rw [packedBinOp64_unfold op a b (by omega), extractLsb'_setWidth_wide _ _ _ _ (by omega), Nat.mul_zero,
      extractLsb'_append_lo]
    rfl
  | i + 1, w, a, b, h => by
    rw [packedBinOp64_unfold op a b (by omega), extractLsb'_setWidth_wide _ _ _ _ (by omega),
      show 64 * (i + 1) = 64 + 64 * i by omega, extractLsb'_append_hi,
      extractLsb'_packedBinOp64 op i (w - 64) (a.drop 64) (b.drop 64) (by omega)]
    unfold BitVec.drop
    rw [extractLsb'_extractLsb' _ _ _ _ _ (by omega), extractLsb'_extractLsb' _ _ _ _ _ (by omega)]

/-- `extractLsb'_packedBinOp64` at a lane's bit offset `s`. -/
theorem extractLsb'_packedBinOp64_at (op : BitVec 64 → BitVec 64 → BitVec 64) {w : Nat} (a b : BitVec w) (s : Nat)
    (hs : s % 64 = 0) (hw : s + 64 ≤ w) :
    (BitVec.packedBinOp 64 op a b).extractLsb' s 64 = op (a.extractLsb' s 64) (b.extractLsb' s 64) := by
  have h := extractLsb'_packedBinOp64 op (s / 64) w a b (by omega)
  rw [show 64 * (s / 64) = s by omega] at h
  exact h

/-- A lane of `shiftBytesLeft a 8` (`VPSLLDQ $8`): the low lane of the block moved up, zero below. -/
theorem extractLsb'_shiftBytesLeft8 {n : Nat} (a : BitVec n) (s : Nat) (hs : s % 64 = 0) (hn : s + 64 ≤ n) :
    (a.shiftBytesLeft 8).extractLsb' s 64 = if s % 128 = 64 then a.extractLsb' (s - 64) 64 else 0#64 := by
  unfold BitVec.shiftBytesLeft
  simp only [BitVec.lane]
  apply eq_of_getLsbD_eq; intro t ht
  have hb : (s + t) / 8 < n / 8 := by omega
  have := lane_ofLanes (w := n) (c := 8)
    (fun i => if i % 16 ≥ 8 then a.extractLsb' (8 * (i - 8)) 8 else 0#8) (i := (s + t) / 8) (by decide) hb
  have hbit := congrArg (fun v => v.getLsbD ((s + t) % 8)) this
  simp only [BitVec.lane, getLsbD_extractLsb'] at hbit
  simp only [getLsbD_extractLsb', ht, decide_true, Bool.true_and]
  have he : 8 * ((s + t) / 8) + (s + t) % 8 = s + t := Nat.div_add_mod _ _
  rw [he] at hbit
  simp only [show (s + t) % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and] at hbit
  rw [hbit]
  by_cases h : s % 128 = 64
  · have : (s + t) / 8 % 16 ≥ 8 := by omega
    simp only [this, ↓reduceIte, h, getLsbD_extractLsb', ht, decide_true, Bool.true_and,
      show (s + t) % 8 < 8 from Nat.mod_lt _ (by decide)]
    congr 1; omega
  · have : ¬(s + t) / 8 % 16 ≥ 8 := by omega
    simp [this, h]

/-- A 64-bit lane of 32-bit lanes `ofLanes` builds: two of them. -/
theorem extractLsb'_ofLanes32_at {n : Nat} (f : Nat → BitVec 32) (s : Nat) (hs : s % 64 = 0) (hn : s + 64 ≤ n) :
    (BitVec.ofLanes n 32 f).extractLsb' s 64 = f (s / 32 + 1) ++ f (s / 32) := by
  apply eq_of_getLsbD_eq; intro t ht
  have hb : (s + t) / 32 < n / 32 := by omega
  have := lane_ofLanes (w := n) (c := 32) f (i := (s + t) / 32) (by decide) hb
  have hbit := congrArg (fun v => v.getLsbD ((s + t) % 32)) this
  simp only [BitVec.lane, getLsbD_extractLsb'] at hbit
  have he : 32 * ((s + t) / 32) + (s + t) % 32 = s + t := Nat.div_add_mod _ _
  rw [he] at hbit
  simp only [show (s + t) % 32 < 32 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and] at hbit
  simp only [getLsbD_extractLsb', ht, decide_true, Bool.true_and, hbit, getLsbD_append]
  by_cases hl : t < 32
  · simp only [hl, ↓reduceIte]
    congr 2 <;> omega
  · simp only [hl, ↓reduceIte]
    congr 2 <;> omega

/-- Two adjacent 32-bit lanes are a 64-bit lane. -/
theorem extractLsb'_append32 {n : Nat} (x : BitVec n) (j : Nat) :
    x.extractLsb' (32 * (j + 1)) 32 ++ x.extractLsb' (32 * j) 32 = x.extractLsb' (32 * j) 64 := by
  apply eq_of_getLsbD_eq; intro t ht
  simp only [getLsbD_append, getLsbD_extractLsb', ht, decide_true, Bool.true_and]
  by_cases hl : t < 32
  · simp [hl]
  · simp only [hl, ↓reduceIte, show t - 32 < 32 by omega, decide_true, Bool.true_and]
    congr 1; omega

/-- `extractLsb'_append32` at literal offsets, as simp meets them. -/
theorem extractLsb'_append32_at {n : Nat} (x : BitVec n) (s t : Nat) (h : t = s + 32) :
    x.extractLsb' t 32 ++ x.extractLsb' s 32 = x.extractLsb' s 64 := by
  apply eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_append, getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases hl : i < 32
  · simp [hl]
  · simp only [hl, ↓reduceIte, show i - 32 < 32 by omega, decide_true, Bool.true_and]
    congr 1; omega

/-- Doubling a word is shifting it left by one. -/
theorem add_self_eq_shiftLeft (v : BitVec 64) : v + v = v <<< 1 := by
  apply eq_of_toNat_eq
  rw [toNat_add, toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- A 128-bit vector as its two lanes: `shuffleBytes` reads its index operand as a whole, so a proof states it by
its lanes, which lane rewriting then simplifies. -/
theorem shuffleBytes_lanes (t m : BitVec 128) :
    t.shuffleBytes m = t.shuffleBytes (m.extractLsb' 64 64 ++ m.extractLsb' 0 64) := by
  congr 1
  apply eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_append, getLsbD_extractLsb']
  by_cases hl : i < 64
  · simp [hl]
  · simp only [hl, ↓reduceIte, show i - 64 < 64 by omega, decide_true, Bool.true_and]
    congr 1; omega

theorem extractLsb'_append64_lo (x y : BitVec 64) : (x ++ y).extractLsb' 0 64 = y := by
  apply eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_extractLsb', getLsbD_append, hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

theorem extractLsb'_append64_hi (x y : BitVec 64) : (x ++ y).extractLsb' 64 64 = x := by
  apply eq_of_getLsbD_eq; intro i hi
  simp only [getLsbD_extractLsb', getLsbD_append, hi, decide_true, Bool.true_and, show ¬(64 + i < 64) by omega,
    ↓reduceIte]
  congr 1; omega

theorem xor_left_comm' {n : Nat} (x y z : BitVec n) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]

/-- Two vectors of 128 bits are equal when their two 64-bit lanes are. -/
theorem eq_of_lanes128 {x y : BitVec 128} (h0 : x.extractLsb' 0 64 = y.extractLsb' 0 64)
    (h1 : x.extractLsb' 64 64 = y.extractLsb' 64 64) : x = y := by
  apply eq_of_getLsbD_eq; intro t ht
  by_cases hl : t < 64
  · have := congrArg (fun v => v.getLsbD t) h0
    simpa [getLsbD_extractLsb', hl] using this
  · have := congrArg (fun v => v.getLsbD (t - 64)) h1
    simp only [getLsbD_extractLsb', show t - 64 < 64 by omega, decide_true, Bool.true_and] at this
    rwa [show 64 + (t - 64) = t by omega] at this

theorem lane_eq_extractLsb' {n : Nat} (x : BitVec n) (i : Nat) : x.lane 64 i = x.extractLsb' (64 * i) 64 := rfl

end

end BitVec

namespace X86

public section

theorem lane_vext (w : AvxWidth) (x : w.type) (s : Nat) : (vext w x).extractLsb' s 64 = x.extractLsb' s 64 :=
  BitVec.extractLsb'_setWidth_wide _ _ _ _ (by cases w <;> decide)

theorem lane_vlow (w : AvxWidth) (x : BitVec 512) (s : Nat) (h : s + 64 ≤ w.bits) :
    (vlow w x).extractLsb' s 64 = x.extractLsb' s 64 :=
  BitVec.extractLsb'_take _ _ _ _ h

/-- The low 128 bits of a 128-bit load, as a vector load writes it under zero lanes. -/
theorem vlow_W128_append {n : Nat} (y : BitVec n) (x : BitVec 128) : vlow .W128 ((y ++ x).setWidth 512) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 128 := hi
  simp only [vlow, BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi', show i < 512 by omega]

end

/-- Rewrites 64-bit lanes of vector values to scalar operations on lanes, reducing literal lane offsets and
immediates. -/
macro "lane_simp" : tactic => `(tactic| (
  simp (disch := decide) only [lane_vext, lane_vlow, vlow_W128_append, BitVec.extractLsb'_xor, BitVec.extractLsb'_or,
    BitVec.extractLsb'_and, BitVec.extractLsb'_clmulLanes_at, BitVec.lane_eq_extractLsb',
    BitVec.extractLsb'_ofLanes64_at, BitVec.extractLsb'_ofLanes128_at, BitVec.getLsbD_ofNat8_toNat,
    BitVec.unpackLanes, BitVec.mapLanes, BitVec.extractLsb'_shiftBytesLeft8, BitVec.extractLsb'_packedBinOp64_at,
    BitVec.shuffleDwords, BitVec.extractLsb'_ofLanes32_at, BitVec.take, BitVec.extractLsb'_append32_at,
    BitVec.add_self_eq_shiftLeft, BitVec.lane, BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_hi,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reducePow, Nat.reduceShiftRight, Nat.reduceLT,
    Nat.reduceEqDiff, Nat.reduceSub, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true, Nat.reduceBEq, Nat.zero_add,
    Nat.add_zero, BitVec.toNat_ofNat]
  repeat (first
    | rw [BitVec.extractLsb'_lanes4_0] | rw [BitVec.extractLsb'_lanes4_64] | rw [BitVec.extractLsb'_lanes4_128]
    | rw [BitVec.extractLsb'_lanes4_192])))

end X86
