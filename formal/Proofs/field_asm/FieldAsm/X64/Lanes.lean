module

public import FieldAsm.Common.Clmul

/-!
# Lanes of vector registers

A 128-bit register as two quadwords, `q2 hi lo`, and Kraken's lane-wise operations on it.

The fragments' reduction, a lookup in the spill table and three shifts, is `reduceBV`.
-/

@[expose] public section

namespace FieldAsm.X64

open FieldAsm.Statement.X64

private theorem getLsbD_foldl_lanes {w c : Nat} (f : Nat → BitVec c) (i : Nat) (hc : 0 < c) :
    ∀ n, ((List.range n).foldl (fun acc k => acc ||| ((f k).setWidth w <<< (c * k))) 0#w).getLsbD i =
      (decide (i < w) && decide (i < c * n) && (f (i / c)).getLsbD (i % c))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      getLsbD_foldl_lanes f i hc n, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : i < c * n
    · simp [h1, show i < c * (n + 1) by rw [Nat.mul_succ]; omega]
    · by_cases h2 : i < c * (n + 1)
      · have hq : i / c = n := by
          rw [Nat.div_eq_iff hc]; rw [Nat.mul_succ] at h2; constructor <;> grind
        have hr : i % c = i - c * n := by
          rw [Nat.mod_def, hq, Nat.mul_comm]
        simp only [h1, h2, hq, hr, decide_true, decide_false, Bool.and_true,
          Bool.not_false]
        by_cases hw : i < w
        · simp [hw, show i - c * n < w by omega]
        · simp [hw]
      · have hlt : ¬ i - c * n < c := by rw [Nat.mul_succ] at h2; omega
        simp [h1, h2, BitVec.getLsbD_of_ge (f n) (i - c * n) (by omega)]

/-- Bit `i` of a vector built lane by lane: bit `i % c` of lane `i / c`. -/
theorem getLsbD_ofLanes {w c : Nat} (f : Nat → BitVec c) (i : Nat) (hc : 0 < c) (hw : w % c = 0) :
    (BitVec.ofLanes w c f).getLsbD i = (decide (i < w) && (f (i / c)).getLsbD (i % c)) := by
  rw [BitVec.ofLanes, getLsbD_foldl_lanes f i hc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hw)]
  by_cases h : i < w <;> simp [h]

/-- Bit `j` of lane `k`. -/
theorem getLsbD_lane {w : Nat} (c k : Nat) (v : BitVec w) (j : Nat) :
    (v.lane c k).getLsbD j = (decide (j < c) && v.getLsbD (c * k + j)) := by
  simp [BitVec.lane, BitVec.getLsbD_extractLsb', Nat.add_comm]

/-- Bit `i` of a vector built lane by lane, as `getElem`. -/
theorem getElem_ofLanes {w c : Nat} (f : Nat → BitVec c) (i : Nat) (hi : i < w) (hc : 0 < c)
    (hw : w % c = 0) : (BitVec.ofLanes w c f)[i] = (f (i / c))[i % c]'(Nat.mod_lt _ hc) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_ofLanes f i hc hw]
  simp [hi, BitVec.getLsbD_eq_getElem (Nat.mod_lt _ hc)]

/-- Bit `j` of lane `k`, as `getElem`. -/
theorem getElem_lane {w : Nat} (c k : Nat) (v : BitVec w) (j : Nat) (hj : j < c) :
    (v.lane c k)[j] = v.getLsbD (c * k + j) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_lane]
  simp [hj]

/-- An xmm value from its quadwords: `hi` above `lo`. -/
def q2 (hi lo : BitVec 64) : BitVec 128 := hi ++ lo

/-- Bit `i` of `q2 h l`: of `l` below `64`, of `h` up to `128`. -/
private theorem getLsbD_q2 (h l : BitVec 64) (i : Nat) :
    (q2 h l).getLsbD i = if i < 64 then l.getLsbD i else (decide (i < 128) && h.getLsbD (i - 64)) := by
  simp only [q2, BitVec.getLsbD_append]
  split
  · rfl
  · by_cases hi : i < 128
    · simp [hi]
    · simp [hi, BitVec.getLsbD_of_ge h (i - 64) (by omega)]

/-- Bit `i` of `q2 h l`, as `getElem`. -/
theorem getElem_q2 (h l : BitVec 64) (i : Nat) (hi : i < 128) :
    (q2 h l)[i] = if hl : i < 64 then l[i] else h[i - 64] := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_q2]
  split
  · simp [BitVec.getLsbD_eq_getElem, *]
  · simp [hi, ← BitVec.getLsbD_eq_getElem]

/-- XOR acts quadword by quadword. -/
theorem q2_xor (a b c d : BitVec 64) : q2 a b ^^^ q2 c d = q2 (a ^^^ c) (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, getLsbD_q2]
  split <;> simp [hi]

/-- `VPSHUFD $0x4e` swaps the quadwords. -/
theorem shuffleDwords_swap (h l : BitVec 64) : (q2 h l).shuffleDwords 0x4e#8 = q2 l h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.shuffleDwords, BitVec.ofLanes, BitVec.lane, List.range_succ, List.range_zero,
    List.nil_append,
    getLsbD_q2]
  by_cases h1 : i < 32 <;> by_cases h2 : i < 64 <;> by_cases h3 : i < 96 <;>
    simp (disch := omega) [h1, h2, h3, hi, getElem_q2]
  all_goals first | omega | (split <;> first | rfl | omega | (congr 1; omega))

/-- The low quadword of `q2 h l` is `l`. -/
theorem low_q2 (h l : BitVec 64) : low (q2 h l) = l := BitVec.setWidth_append_eq_right

/-- The high quadword of `q2 h l` is `h`. -/
theorem high_q2 (h l : BitVec 64) : high (q2 h l) = h := BitVec.extractLsb'_append_eq_left

/-- A 128-bit word is its two quadwords. -/
theorem q2_high_low (v : BitVec 128) : q2 (high v) (low v) = v := by
  ext i hi
  rw [getElem_q2]
  split
  · simp [low, *]
  · simp [high, show 64 + (i - 64) = i by omega, BitVec.getLsbD_eq_getElem hi]

/-- `VPCLMULQDQ`: bits `0` and `4` of the immediate pick each operand's quadword. -/
private theorem clmulLanes_q2 (ah al bh bl : BitVec 64) (imm : BitVec 8) :
    BitVec.clmulLanes (q2 ah al) (q2 bh bl) imm =
      BitVec.clmul (if imm.getLsbD 0 then ah else al) (if imm.getLsbD 4 then bh else bl) := by
  have hh (h l : BitVec 64) : (q2 h l).extractLsb' 64 64 = h := high_q2 h l
  have hl (h l : BitVec 64) : (q2 h l).take 64 = l := BitVec.extractLsb'_append_eq_right
  simp [BitVec.clmulLanes, BitVec.ofLanes, BitVec.lane, hh, hl]

/-- `VPCLMULQDQ $0x00`: the product of the low quadwords. -/
theorem clmulLanes_lo (ah al bh bl : BitVec 64) :
    BitVec.clmulLanes (q2 ah al) (q2 bh bl) 0#8 =
      q2 (high (BitVec.clmul al bl)) (low (BitVec.clmul al bl)) := by
  simp [clmulLanes_q2, q2_high_low]

/-- `VPCLMULQDQ $0x11`: the product of the high quadwords. -/
theorem clmulLanes_hi (ah al bh bl : BitVec 64) :
    BitVec.clmulLanes (q2 ah al) (q2 bh bl) 17#8 =
      q2 (high (BitVec.clmul ah bh)) (low (BitVec.clmul ah bh)) := by
  simp [clmulLanes_q2, q2_high_low]

/-- `VPCLMULQDQ $0x01`: the first operand's high quadword times the second's low one. -/
theorem clmulLanes_hl (ah al bh bl : BitVec 64) :
    BitVec.clmulLanes (q2 ah al) (q2 bh bl) 1#8 =
      q2 (high (BitVec.clmul ah bl)) (low (BitVec.clmul ah bl)) := by
  simp [clmulLanes_q2, q2_high_low]

/-- `VPUNPCKLQDQ`: the low quadwords, the first operand's below. -/
theorem unpackQwords_lo (ah al bh bl : BitVec 64) :
    BitVec.unpackQwords (q2 ah al) (q2 bh bl) false = q2 bl al := by
  ext i hi
  simp only [BitVec.unpackQwords, getElem_ofLanes _ _ hi (by decide : 0 < 64) rfl, getElem_q2]
  by_cases h : i < 64
  · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, getElem_lane, getLsbD_q2]
  · have h1 : i / 64 = 1 := by omega
    have h2 : i % 64 = i - 64 := by omega
    simp [h, h1, h2, getElem_lane, getLsbD_q2, show i - 64 < 64 by omega]

/-- `VPUNPCKHQDQ`: the high quadwords, the first operand's below. -/
theorem unpackQwords_hi (ah al bh bl : BitVec 64) :
    BitVec.unpackQwords (q2 ah al) (q2 bh bl) true = q2 bh ah := by
  ext i hi
  simp only [BitVec.unpackQwords, getElem_ofLanes _ _ hi (by decide : 0 < 64) rfl, getElem_q2]
  by_cases h : i < 64
  · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, getElem_lane, getElem_q2,
      show ¬ 64 + i < 64 by omega, show 64 + i < 128 by omega]
  · have h1 : i / 64 = 1 := by omega
    have h2 : i % 64 = i - 64 := by omega
    simp [h, h1, h2, getElem_lane, getElem_q2,
      show ¬ 64 + (i - 64) < 64 by omega, show 64 + (i - 64) < 128 by omega]

/-- A quadword map acts on each quadword. -/
theorem mapLanes_q2 (f : BitVec 64 → BitVec 64) (h l : BitVec 64) :
    (q2 h l).mapLanes 64 f = q2 (f h) (f l) := by
  have hl : (q2 h l).lane 64 0 = l := BitVec.extractLsb'_append_eq_right
  have hh : (q2 h l).lane 64 1 = h := high_q2 h l
  ext i hi
  simp only [BitVec.mapLanes, getElem_ofLanes _ _ hi (by decide : 0 < 64) rfl, getElem_q2]
  by_cases h' : i < 64
  · simp [h', Nat.div_eq_of_lt h', Nat.mod_eq_of_lt h', hl]
  · have h1 : i / 64 = 1 := by omega
    have h2 : i % 64 = i - 64 := by omega
    simp [h', h1, h2, hh]

/-- `VPTERNLOGQ $0x96` is the three-way XOR. -/
theorem ternaryLogic_xor3 {w : Nat} (a b c : BitVec w) :
    BitVec.ternaryLogic a b c 150#8 = a ^^^ b ^^^ c := by
  ext i hi
  simp [BitVec.ternaryLogic, List.range_succ]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

/-- A value below `16` has no bit from `4` up. -/
private theorem getLsbD_of_lt_16 (n : BitVec 64) (hn : n.toNat < 16) (k : Nat) (hk : 4 ≤ k) :
    n.getLsbD k = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hk : 2 ^ 4 ≤ 2 ^ k))

/-- The index bytes of `q2 m n`, for `m` and `n` below `16`: `n`, then `m` at byte `8`, else `0`. -/
private theorem lane8_q2 (m n : BitVec 64) (hm : m.toNat < 16) (hn : n.toNat < 16) (k : Nat) (hk : k < 16) :
    (q2 m n).lane 8 k = if k = 0 then n.setWidth 8 else if k = 8 then m.setWidth 8 else 0#8 := by
  ext j hj
  rw [getElem_lane _ _ _ _ hj, getLsbD_q2]
  by_cases h0 : k = 0
  · subst h0; simp [show j < 64 by omega]
  · by_cases h8 : k = 8
    · subst h8; simp [show 64 + j < 128 by omega]
    · simp only [h0, h8, ite_false, BitVec.getElem_zero]
      split
      · exact getLsbD_of_lt_16 n hn _ (by omega)
      · simp only [Bool.and_eq_false_iff]; right
        exact getLsbD_of_lt_16 m hm _ (by omega)

/-- `VPSHUFB` as a table lookup: each quadword below `16` picks a table byte, the rest pick byte `0`. -/
theorem shuffleBytes_lookup (t : BitVec 128) (m n : BitVec 64) (hm : m.toNat < 16)
    (hn : n.toNat < 16) (ht : t.lane 8 0 = 0#8) :
    t.shuffleBytes (q2 m n) = q2 ((t.lane 8 m.toNat).setWidth 64) ((t.lane 8 n.toNat).setWidth 64) := by
  ext i hi
  rw [BitVec.shuffleBytes, getElem_ofLanes _ _ hi (by decide : 0 < 8) rfl, getElem_q2]
  simp only [lane8_q2 m n hm hn (i / 8) (by omega)]
  have small (x : BitVec 64) (hx : x.toNat < 16) :
      (x.setWidth 8).msb = false ∧ (x.setWidth 8).toNat % 16 = x.toNat := by
    refine ⟨?_, ?_⟩
    · have := getLsbD_of_lt_16 x hx 7 (by omega)
      rw [BitVec.msb_eq_getLsbD_last]; simpa using this
    · simp [BitVec.toNat_setWidth]; omega
  have hq : i / 8 / 16 = 0 := by omega
  by_cases h1 : i < 8
  · simp [show i / 8 = 0 by omega, (small n hn).1, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt hn,
      show i < 64 by omega, h1]
  by_cases h2 : i < 64
  · have hz : (BitVec.lane 8 0 t)[i % 8] = false := by rw [ht]; simp
    simp [show i / 8 ≠ 0 by omega, show i / 8 ≠ 8 by omega, hq, h2, hz,
      BitVec.getLsbD_of_ge (BitVec.lane 8 n.toNat t) i (by omega)]
  by_cases h3 : i < 72
  · simp [show i / 8 = 8 by omega, (small m hm).1, h2, Nat.mod_eq_of_lt hm,
      show i % 8 = i - 64 by omega, show i - 64 < 8 by omega]
  · have hz : (BitVec.lane 8 0 t)[i % 8] = false := by rw [ht]; simp
    simp [show i / 8 ≠ 0 by omega, show i / 8 ≠ 8 by omega, hq, h2, hz,
      BitVec.getLsbD_of_ge (BitVec.lane 8 m.toNat t) (i - 64) (by omega)]

/-- Byte `0` of the spill table is `0`. -/
private theorem spill_lane_zero : spill.lane 8 0 = 0#8 := by decide

/-- Entry `k` of the spill table reduces what `k * x^60 * (x^4 + x^3 + x + 1)` carries past `x^63`. -/
private theorem spill_entry :
    ∀ k : Fin 16, (spill.lane 8 k.val).setWidth 64 =
      let n := BitVec.ofNat 64 k.val
      let s := n >>> 3 ^^^ n >>> 1 ^^^ n
      s ^^^ s <<< 1 ^^^ s <<< 3 ^^^ s <<< 4 := by
  decide

/-- The fragments' reduction through the spill table is `reduceBV`. -/
theorem spill_fold_eq_reduceBV (hi lo : BitVec 64) :
    ((spill.lane 8 (hi >>> 60).toNat).setWidth 64 ^^^ lo ^^^ (hi ^^^ hi <<< 1)) ^^^
      (hi ^^^ hi <<< 1) <<< 3 = reduceBV hi lo := by
  have hn : (hi >>> 60).toNat < 16 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := hi.isLt
    omega
  have he := spill_entry ⟨_, hn⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at he
  rw [he, ← BitVec.shiftRight_add, ← BitVec.shiftRight_add]
  simp only [reduceBV, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

/-- `VPSHUFB` of the spill table by top nibbles: a lookup per quadword. -/
theorem shuffle_spill (m n : BitVec 64) :
    spill.shuffleBytes (q2 (m >>> 60) (n >>> 60)) =
      q2 ((spill.lane 8 (m >>> 60).toNat).setWidth 64) ((spill.lane 8 (n >>> 60).toNat).setWidth 64) := by
  have top (h : BitVec 64) : (h >>> 60).toNat < 16 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := h.isLt
    omega
  exact shuffleBytes_lookup spill _ _ (top m) (top n) spill_lane_zero

/-- A vector built lane by lane reads only its lanes. -/
theorem ofLanes_congr {w c : Nat} (hc : 0 < c) (hw : w % c = 0) {f g : Nat → BitVec c}
    (h : ∀ i < w / c, f i = g i) : BitVec.ofLanes w c f = BitVec.ofLanes w c g := by
  ext i hi
  rw [getElem_ofLanes _ _ hi hc hw, getElem_ofLanes _ _ hi hc hw,
    h _ ((Nat.div_lt_iff_lt_mul hc).2 (by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hw)]; exact hi))]

/-- Two quadwords built lane by lane. -/
theorem ofLanes_q2 (g : Nat → BitVec 64) : BitVec.ofLanes 128 64 g = q2 (g 1) (g 0) := by
  ext i hi
  rw [getElem_ofLanes _ _ hi (by decide) rfl, getElem_q2 _ _ _ hi]
  by_cases h : i < 64
  · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  · simp [h, show i / 64 = 1 by omega, show i % 64 = i - 64 by omega]

/-- Two quadwords added lane by lane. -/
theorem addLanes_q2 (h l h' l' : BitVec 64) :
    (BitVec.ofLanes 128 64 fun i ↦ (q2 h l).lane 64 i + (q2 h' l').lane 64 i) = q2 (h + h') (l + l') := by
  have hl (h l : BitVec 64) : (q2 h l).lane 64 0 = l := BitVec.extractLsb'_append_eq_right
  have hh (h l : BitVec 64) : (q2 h l).lane 64 1 = h := high_q2 h l
  rw [ofLanes_q2, hl, hl, hh, hh]

/-- A quadword doubled is shifted left by one. -/
theorem add_self_eq_shiftLeft (x : BitVec 64) : x + x = x <<< 1 := by
  bv_omega

end FieldAsm.X64
