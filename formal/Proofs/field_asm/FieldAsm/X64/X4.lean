module

public import FieldAsm.X64.E4
public import FieldAsm.X64.DotBase
import all Kraken.Mem

/-!
# The AVX2 fragments

`e2_mul_unreduced_avx2.s` and `e2_reduce_avx2.s` are the two-block forms of the four-block products.

`dot_base_avx2.s` is the mixed inner product with 256-bit registers, each block of eight in two halves.

A VEX write of a ymm register clears bits 256 to 511, so each proof reads the two low blocks.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- Two 256-bit values with the same blocks are equal. -/
theorem eq_of_blocks2 {v w : BitVec 256} (h0 : v.lane 128 0 = w.lane 128 0) (h1 : v.lane 128 1 = w.lane 128 1) :
    v = w := by
  have h (j : Nat) (hj : j < 2) : v.lane 128 j = w.lane 128 j := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h0
    · exact h1
  ext i hi
  have hb := congrArg (fun x ↦ x.getLsbD (i % 128)) (h (i / 128) (by omega))
  simp only [getLsbD_lane] at hb
  have he : 128 * (i / 128) + i % 128 = i := Nat.div_add_mod i 128
  simpa [he, Nat.mod_lt i (show 0 < 128 by decide), BitVec.getLsbD_eq_getElem hi] using hb

/-- `0` indexes a block of a 256-bit value, a side condition `simp` reads. -/
theorem two_blocks_lo : (0 : Nat) < 256 / 128 := by decide

/-- `1` indexes a block of a 256-bit value, a side condition `simp` reads. -/
theorem two_blocks_hi : (1 : Nat) < 256 / 128 := by decide

/-- Block `0` of `a ++ b` is `b`. -/
theorem block_append_lo (a b : BitVec 128) : (a ++ b).lane 128 0 = b := BitVec.extractLsb'_append_eq_right

/-- Block `1` of `a ++ b` is `a`. -/
theorem block_append_hi (a b : BitVec 128) : (a ++ b).lane 128 1 = a := BitVec.extractLsb'_append_eq_left

/-- `lows2 v = pair a b` puts `a` in the low quadword of block `0` and `b` in that of block `1`. -/
theorem blocks_of_lows2 {v : BitVec 256} {a b : K} (h : lows2 v = pair a b) :
    ∃ u0 u1 : BitVec 64, v.lane 128 0 = q2 u0 (bits a) ∧ v.lane 128 1 = q2 u1 (bits b) := by
  have e0 : v.extractLsb' 0 64 = bits a := (low_q2 _ _).symm.trans ((congrArg low h).trans (low_q2 _ _))
  have e1 : v.extractLsb' 128 64 = bits b := (high_q2 _ _).symm.trans ((congrArg high h).trans (high_q2 _ _))
  refine ⟨high (v.lane 128 0), high (v.lane 128 1), ?_, ?_⟩
  · rw [← e0, ← low_block v 0, q2_high_low]
  · rw [← e1, ← low_block v 1, q2_high_low]

-- Opaque `clmulK` keeps `field_cancel`'s `ac_nf` from unfolding the carry-less products, which recurses too deep.
attribute [local irreducible] clmulK in
/-- `e2_mul_unreduced_avx2.s` computes two `E` products before the reductions of `K`, one per block. -/
theorem e2_mul_unreduced_avx2 : E2MulUnreduced Code.X64.e2MulUnreducedAvx2 e2MulUnreducedWrites := by
  intro _ x0 x1 y0 y1 s h0 h1 h2 h5 h6 h7
  obtain ⟨_, _, h0, h0'⟩ := blocks_of_lows2 h0
  obtain ⟨_, _, h1, h1'⟩ := blocks_of_lows2 h1
  obtain ⟨_, _, h2, h2'⟩ := blocks_of_lows2 h2
  obtain ⟨_, _, h5, h5'⟩ := blocks_of_lows2 h5
  obtain ⟨_, _, h6, h6'⟩ := blocks_of_lows2 h6
  obtain ⟨_, _, h7, h7'⟩ := blocks_of_lows2 h7
  simp only [ymm] at h0 h1 h2 h5 h6 h7 h0' h1' h2' h5' h6' h7'
  simp only [Runs, Code.X64.e2MulUnreducedAvx2]
  repeat field_step
  refine wp_nil ⟨?_, ?_, ?_, by field_keeps⟩
  all_goals
    refine eq_of_blocks2 ?_ ?_
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_xor, block_clmulLanes, two_blocks_lo,
      two_blocks_hi, block_append_lo, block_append_hi, h0, h1, h2, h5, h6, h7, h0', h1', h2', h5', h6', h7']
    field_eval []
  all_goals simp only [← q2_xor, q2_high_low, clmul_xor_left, clmul_xor_right, clmul_bits, unreducedE]
  all_goals field_cancel

/-- Block `0` of `a ++ b` as two quadwords. -/
theorem block_append_lo_q2 (a b : BitVec 128) : (a ++ b).lane 128 0 = q2 (high b) (low b) := by
  rw [block_append_lo, q2_high_low]

/-- Block `1` of `a ++ b` as two quadwords. -/
theorem block_append_hi_q2 (a b : BitVec 128) : (a ++ b).lane 128 1 = q2 (high a) (low a) := by
  rw [block_append_hi, q2_high_low]

/-- The spill table fills both blocks. -/
theorem block_spill4 (j : Nat) (hj : j < 256 / 128) : spill4.lane 128 j = spill := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide

/-- `lows2 v = pair a b` when the low quadword of block `0` holds `a` and that of block `1` holds `b`. -/
theorem lows2_eq_pair {v : BitVec 256} {a b : K} (h0 : low (v.lane 128 0) = bits a)
    (h1 : low (v.lane 128 1) = bits b) : lows2 v = pair a b := by
  rw [low_block] at h0 h1
  simp only [lows2, pair]
  rw [← h0, ← h1]

/-- The reduction through the spill table, in the order the AVX2 reduction adds its terms. -/
theorem spill_fold_eq_reduceBV' (hi lo : BitVec 64) :
    lo ^^^ (hi ^^^ hi <<< 1) ^^^ (spill.lane 8 (hi >>> 60).toNat).setWidth 64 ^^^ (hi ^^^ hi <<< 1) <<< 3 =
      reduceBV hi lo := by
  rw [← spill_fold_eq_reduceBV]
  ac_rfl

/-- `K`'s reductions of two `E` values, `d0` in `ymm9`, `d1` in `ymm8`, `d2` in `ymm10`, into `ymm0` and `ymm1`. -/
private def E2Reduce (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (a0 a1 b0 b1 c0 c1 : BitVec 128) (s : MachineData),
    ymm s .mm9 = a1 ++ a0 → ymm s .mm8 = b1 ++ b0 → ymm s .mm10 = c1 ++ c0 → ymm s .mm4 = spill4 →
    Runs code s fun s' ↦
      ymm s' .mm0 = pair (reduceK a1) (reduceK b1) ++ pair (reduceK a0) (reduceK b0) ∧
        lows2 (ymm s' .mm1) = pair (reduceK c0) (reduceK c1) ∧ Keeps writes s s'

/-- The registers the reduction writes. -/
private abbrev e2ReduceWrites : List RegMm := [.mm0, .mm1, .mm2, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11]

/-- `e2_reduce_avx2.s` reduces two `E` values' coefficients, one value per block. -/
private theorem e2_reduce_avx2 : E2Reduce Code.X64.e2ReduceAvx2 e2ReduceWrites := by
  intro _ a0 a1 b0 b1 c0 c1 s h9 h8 h10 h4
  simp only [ymm] at h9 h8 h10 h4
  simp only [Runs, Code.X64.e2ReduceAvx2]
  repeat field_step
  refine wp_nil ⟨eq_of_blocks2 ?_ ?_, lows2_eq_pair ?_ ?_, by field_keeps⟩
  all_goals
    simp only [ymm, get_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, block_xor, block_unpackQwords,
      block_mapLanes, block_shuffleBytes, block_addLanes, two_blocks_lo, two_blocks_hi, block_spill4, h9, h8, h10,
      h4, block_append_lo_q2, block_append_hi_q2]
    field_eval []
    simp only [addLanes_q2]
    simp only [add_self_eq_shiftLeft, q2_xor, mapLanes_q2]
    simp only [spill_fold_eq_reduceBV', pair_eq_q2, bits_reduceK, low_q2, high_q2]

/-- `e2MulAvx2` computes two `E` products, one per block. -/
theorem e2_mul_avx2 : E2Mul Code.X64.e2MulAvx2 e2MulWrites := by
  intro _ x0 x1 y0 y1 s h0 h1 h2 h5 h6 h7 h4
  simp only [Runs, Code.X64.e2MulAvx2]
  refine wp_runs (e2_mul_unreduced_avx2 x0 x1 y0 y1 s h0 h1 h2 h5 h6 h7) fun s1 ⟨d0, d1, d2, f1⟩ => ?_
  have h4' : ymm s1 .mm4 = spill4 := by
    simp only [ymm, RegZmms.get, AvxReg.base, f1.2.2.2.2 .mm4 (by simp)]
    exact h4
  refine Program.wp_mono (fun s2 ⟨r0, r1, f2⟩ => ⟨?_, ?_, Keeps.trans f1 f2 (by decide) (by decide)⟩)
    (fun _ _ h => h) (e2_reduce_avx2 _ _ _ _ _ _ s1 d0 d1 d2 h4')
  · rw [r0]
    simp only [reduceK_unreducedE, pair01, E.limb, ite_true, ite_false, Fin.reduceEq]
  · rw [r1]
    simp only [reduceK_unreducedE, E.limb, ite_false, Fin.reduceEq]

/-- The bytes at `a` over `n1 + n2`: those over `n1`, then those at `a + n1`. -/
theorem loadBytes_add {m : Mem 64} (a : BitVec 64) (n1 n2 : Nat) :
    m.loadBytes a (n1 + n2) = (m.loadBytes a n1).bind fun l1 =>
      (m.loadBytes (a + BitVec.ofNat 64 n1) n2).bind fun l2 => some (l1 ++ l2) := by
  have e : (fun i => m.get? (a + BitVec.ofNat 64 (n1 + i))) =
      fun i => m.get? (a + BitVec.ofNat 64 n1 + BitVec.ofNat 64 i) := by
    funext i
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  simp only [Mem.loadBytes, List.range_add, List.map_append, List.mapM_append, List.map_map]
  simp only [Function.comp_def, e]
  rfl

/-- Loaded bytes are as many as asked. -/
theorem length_of_loadBytes {m : Mem 64} {a : BitVec 64} {n : Nat} {l : List UInt8}
    (h : m.loadBytes a n = some l) : l.length = n := by
  have key : ∀ (xs : List (Option UInt8)) (l : List UInt8), xs.mapM id = some l → l.length = xs.length := by
    intro xs
    induction xs with
    | nil => intro l h; simp at h; simp [← h]
    | cons x xs ih =>
      intro l h
      cases x with
      | none => simp at h
      | some b =>
        cases hx : xs.mapM id with
        | none => simp [hx] at h
        | some l' => simp [hx] at h; subst h; simp [ih l' hx]
  simpa using key _ l h

/-- Little-endian bytes, joined: the first ones low. -/
theorem ofBytes_append (l1 l2 : List UInt8) :
    Int.ofBytes (l1 ++ l2) = Int.ofBytes l1 + 256 ^ l1.length * Int.ofBytes l2 := by
  induction l1 with
  | nil => simp [Int.ofBytes]
  | cons b l ih =>
    simp only [Int.ofBytes, List.foldr_cons, List.cons_append, List.length_cons] at ih ⊢
    rw [ih, Int.pow_succ]
    grind

/-- Little-endian bytes are a value below `256` to their count. -/
theorem ofBytes_bounds (l : List UInt8) : 0 ≤ Int.ofBytes l ∧ Int.ofBytes l < 256 ^ l.length := by
  induction l with
  | nil => simp [Int.ofBytes]
  | cons b l ih =>
    simp only [Int.ofBytes, List.foldr_cons, List.length_cons, Int.pow_succ] at ih ⊢
    have := b.toNat_lt
    omega

/-- The 64 bytes at `a` hold `v`: its low half at `a` and its high half at `a + 32`. -/
theorem holds_halves {m : Mem 64} {a : BitVec 64} {v : BitVec 512} (h : Holds m a v) :
    Mem.loadInt m a 32 = some ((v.extractLsb' 0 256).toNat : Int) ∧
      Mem.loadInt m (a + BitVec.ofNat 64 32) 32 = some ((v.extractLsb' 256 256).toNat : Int) := by
  simp only [Holds, Mem.loadInt, show (64 : Nat) = 32 + 32 from rfl, loadBytes_add] at h
  cases h1 : m.loadBytes a 32 with
  | none => simp [h1] at h
  | some l1 =>
    cases h2 : m.loadBytes (a + BitVec.ofNat 64 32) 32 with
    | none => simp [h1, h2] at h
    | some l2 =>
      simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq, ofBytes_append,
        length_of_loadBytes h1] at h
      have b1 := ofBytes_bounds l1
      have b2 := ofBytes_bounds l2
      rw [length_of_loadBytes h1] at b1
      rw [length_of_loadBytes h2] at b2
      refine ⟨?_, ?_⟩
      · simp only [Mem.loadInt, h1, Option.map_some, Option.some.injEq]
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
        simp only [Nat.reducePow, Int.reducePow] at h b1 b2 ⊢
        omega
      · simp only [Mem.loadInt, h2, Option.map_some, Option.some.injEq]
        simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
        simp only [Nat.reducePow, Int.reducePow] at h b1 b2 ⊢
        omega

/-- The sum of the two low blocks, where the AVX2 loop accumulates. -/
def pairSum (v : BitVec 512) : BitVec 128 := v.lane 128 1 ^^^ v.lane 128 0

/-- Block `j` of the low half. -/
theorem lane_lo_half (v : BitVec 512) (j : Nat) (hj : j < 2) : (v.extractLsb' 0 256).lane 128 j = v.lane 128 j := by
  ext i hi
  simp [BitVec.lane, show 128 * j + i < 256 by omega]

/-- Block `j` of the high half. -/
theorem lane_hi_half (v : BitVec 512) (j : Nat) (hj : j < 2) :
    (v.extractLsb' 256 256).lane 128 j = v.lane 128 (j + 2) := by
  ext i hi
  simp only [BitVec.lane, BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  simp [show 128 * j + i < 256 by omega, Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm _ 256]

/-- Block `j` of a ymm register, for `j < 2`, is block `j` of its zmm register. -/
theorem ymm_lane (z : RegZmms) (r : RegMm) (j : Nat) (hj : j < 2) :
    (z.get (.ymm r)).lane 128 j = (z.get (.zmm r)).lane 128 j := by
  ext i hi
  simp [RegZmms.get, AvxReg.base, BitVec.take, BitVec.lane, show 128 * j + i < 256 by omega]

/-- The AVX2 fold: the high block of a 256-bit value moved to the low one. -/
theorem permuteBlocks_swap (a : BitVec 256) : (BitVec.permuteBlocks a a 1#8).lane 128 0 = a.lane 128 1 := by
  rw [BitVec.permuteBlocks, lane_ofLanes (by decide) _ _ (by decide)]
  ext i hi
  rw [getElem_ofLanes _ _ hi (by decide) rfl]
  simp [show i / 128 = 0 by omega, show i % 128 = i by omega]

/-- The fold leaves each accumulator's pair sum in its low block. -/
theorem wp_dotBaseFold2 : DotBaseFoldWp Code.X64.dotBaseAvx2 37 pairSum := by
  intro _ ρ Q E' s hq
  simp only [dotBaseFold, Code.X64.dotBaseAvx2, List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_nil,
    relabel]
  repeat field_step
  refine wp_nil (hq _ ?_ ?_ ?_ (by field_keeps))
  all_goals
    simp only [xmm, zmm, get_setAvxReg, get_xmm_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, pairSum,
      BitVec.reduceExtractLsb', permuteBlocks_swap, ymm_lane _ _ 1 (by decide)]
    rw [xmm_eq_lane]
    exact BitVec.xor_comm _ _

/-- `VPCLMULQDQ` on the low halves is the low half of the 512-bit one. -/
theorem clmul_lo_half (a b : BitVec 512) (imm : BitVec 8) :
    BitVec.clmulLanes (a.extractLsb' 0 256) (b.extractLsb' 0 256) imm =
      (BitVec.clmulLanes a b imm).extractLsb' 0 256 := by
  refine eq_of_blocks2 ?_ ?_ <;>
    simp only [block_clmulLanes, two_blocks_lo, two_blocks_hi, lane_lo_half _ _ (by decide : (0 : Nat) < 2),
      lane_lo_half _ _ (by decide : (1 : Nat) < 2), show (0 : Nat) < 512 / 128 by decide,
      show (1 : Nat) < 512 / 128 by decide]

/-- `VPCLMULQDQ` on the high halves is the high half of the 512-bit one. -/
theorem clmul_hi_half (a b : BitVec 512) (imm : BitVec 8) :
    BitVec.clmulLanes (a.extractLsb' 256 256) (b.extractLsb' 256 256) imm =
      (BitVec.clmulLanes a b imm).extractLsb' 256 256 := by
  refine eq_of_blocks2 ?_ ?_ <;>
    simp only [block_clmulLanes, two_blocks_lo, two_blocks_hi, lane_hi_half _ _ (by decide : (0 : Nat) < 2),
      lane_hi_half _ _ (by decide : (1 : Nat) < 2), show (0 + 2 : Nat) < 512 / 128 by decide,
      show (1 + 2 : Nat) < 512 / 128 by decide]

/-- Block `j` of a 256-bit value zero-extended, for `j < 2`. -/
theorem lane_zeroExtend (y : BitVec 256) (j : Nat) (hj : j < 2) : (y.zeroExtend 512).lane 128 j = y.lane 128 j := by
  ext i hi
  simp [BitVec.lane, show 128 * j + i < 256 by omega, show 128 * j + i < 512 by omega]

/-- Adding both halves of `x` to an accumulator `y`, the low half of `v`, adds `x`'s block sum to `v`'s pair sum. -/
theorem pairSum_acc {y : BitVec 256} {v : BitVec 512} (h0 : y.lane 128 0 = v.lane 128 0)
    (h1 : y.lane 128 1 = v.lane 128 1) (x : BitVec 512) :
    pairSum ((y ^^^ x.extractLsb' 0 256 ^^^ x.extractLsb' 256 256).zeroExtend 512) = pairSum v ^^^ blockSum x := by
  simp only [pairSum, blockSum_def, lane_zeroExtend _ _ (by decide : (0 : Nat) < 2),
    lane_zeroExtend _ _ (by decide : (1 : Nat) < 2), block_xor, h0, h1, lane_lo_half _ _ (by decide : (0 : Nat) < 2),
    lane_lo_half _ _ (by decide : (1 : Nat) < 2), lane_hi_half _ _ (by decide : (0 : Nat) < 2),
    lane_hi_half _ _ (by decide : (1 : Nat) < 2), Nat.reduceAdd]
  ac_rfl

/-- A pass of the AVX2 body adds a block to the pair sums, each half in turn. -/
theorem wp_dotBaseBody2 : DotBaseBodyWp Code.X64.dotBaseAvx2 37 pairSum := by
  intro _ ρ Q E' w k s hk h0 h1 h2 hq
  obtain ⟨hk0, hk1⟩ := holds_halves hk
  obtain ⟨h00, h01⟩ := holds_halves h0
  obtain ⟨h10, h11⟩ := holds_halves h1
  obtain ⟨h20, h21⟩ := holds_halves h2
  simp only [dotBaseBody, Code.X64.dotBaseAvx2, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil, relabel]
  replace hk1 : Mem.loadInt s.dmem (s.regs.get64 .rsi + 32) 32 = _ := hk1
  replace h01 : Mem.loadInt s.dmem (s.regs.get64 .rdi + 32) 32 = _ := h01
  rw [BitVec.add_assoc] at h11 h21
  replace h11 : Mem.loadInt s.dmem (s.regs.get64 .rdi + 96) 32 = _ := h11
  replace h21 : Mem.loadInt s.dmem (s.regs.get64 .rdi + 160) 32 = _ := h21
  field_step
  load_step [hk0, show AvxWidth.W256.bytes = 32 from rfl]
  load_step [h00, show AvxWidth.W256.bytes = 32 from rfl]
  load_step [h10, show AvxWidth.W256.bytes = 32 from rfl]
  load_step [h20, show AvxWidth.W256.bytes = 32 from rfl]
  repeat field_step
  load_step [hk1, show AvxWidth.W256.bytes = 32 from rfl]
  load_step [h01, show AvxWidth.W256.bytes = 32 from rfl]
  load_step [h11, show AvxWidth.W256.bytes = 32 from rfl]
  load_step [h21, show AvxWidth.W256.bytes = 32 from rfl]
  repeat field_step
  repeat reg_step
  refine wp_jcc (jne_of ?_ (hq _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
  · simp only [StatusFlags.from_result, get64_set64, reduceCtorEq, ite_true, ite_false]
    rfl
  any_goals
    simp only [zmm, get_zmm_setAvxReg_ymm, reduceCtorEq, ite_true, ite_false, weightRow,
      BitVec.reduceExtractLsb', clmul_lo_half, clmul_hi_half, clmul_evens_lo, clmul_evens_hi, clmul_odds_lo,
      clmul_odds_hi, clmul_plane_lo, clmul_plane_hi, ← BitVec.extractLsb'_xor]
    rw [pairSum_acc (ymm_lane _ _ 0 (by decide)) (ymm_lane _ _ 1 (by decide)), blockSum_evens_odds]
    rfl
  any_goals
    simp only [get64_set64, reduceCtorEq, ite_true, ite_false, Int64.toBitVec_ofNat, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_eq] <;> exact BitVec.add_comm _ _
  refine keepsGprs_of (by field_keeps) fun r hr => ?_
  simp only [dotBaseGprs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3⟩ := hr
  simp only [get64_set64, Ne.symm h1, Ne.symm h2, Ne.symm h3, ite_false]

/-- A zeroed accumulator's pair sum is zero. -/
theorem pairSum_zero : pairSum 0 = 0 := by simp [pairSum, BitVec.lane]

/-- `dot_base_avx2.s` computes the mixed inner product's three coefficients, before the reductions of `K`. -/
theorem dot_base_avx2 : DotBase Code.X64.dotBaseAvx2 dotBaseGprs dotBaseWrites :=
  dotBase_of pairSum_zero (.inr rfl) (by decide) rfl rfl wp_dotBaseBody2 wp_dotBaseFold2

end FieldAsm.X64
