module

public import X86.Pilot.ReduceMap
public import X86.Sym.LaneSimp

/-!
# Lanes of 256-bit vectors

What a vector kernel's proof reads lane by lane: the 64-bit lanes of XOR, shifts, `VPADDQ` and `lanes4`, the
`G_SPILL` byte lookup (`VPSHUFB` of the broadcast table at a top nibble, `shuf_lane`), and the vector reduction as
`ReduceMap.red64` (`red_vec`). From `NttButterfly`, shared by every kernel that reduces with `G_SPILL`.
-/

namespace X86.Pilot.VecLanes

open X86.Sym
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-! ## Lanes -/

theorem foldl_or_getLsbD {w : Nat} (g : Nat → BitVec w) (l : List Nat) (acc : BitVec w) (p : Nat) :
    (l.foldl (fun a i => a ||| g i) acc).getLsbD p = (acc.getLsbD p || l.any fun i => (g i).getLsbD p) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, Bool.or_assoc]

theorem lane_term {w c : Nat} (f : Nat → BitVec c) {p : Nat} (hc : 0 < c) (hp : p < w) (i : Nat) :
    ((f i).setWidth w <<< (c * i)).getLsbD p = (decide (i = p / c) && (f (p / c)).getLsbD (p % c)) := by
  have hd := Nat.div_add_mod p c
  have hm := Nat.mod_lt p hc
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h : i = p / c
  · subst h
    have e : p - c * (p / c) = p % c := by omega
    simp [hp, e, show c * (p / c) ≤ p by omega, show p % c < w by omega]
  · simp only [h, decide_false, Bool.false_and]
    by_cases hle : c * i ≤ p
    · have hi : i ≤ p / c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; exact hle)
      have hi' : (i + 1) * c ≤ p := (Nat.le_div_iff_mul_le hc).mp (by omega)
      rw [Nat.succ_mul, Nat.mul_comm] at hi'
      rw [BitVec.getLsbD_of_ge (f i) (p - c * i) (by omega)]
      simp
    · simp [show p < c * i by omega]

theorem getLsbD_ofLanes {w c : Nat} (f : Nat → BitVec c) {p : Nat} (hc : 0 < c) (hp : p < w)
    (hpc : p / c < w / c) : (BitVec.ofLanes w c f).getLsbD p = (f (p / c)).getLsbD (p % c) := by
  unfold BitVec.ofLanes
  rw [foldl_or_getLsbD]
  simp only [BitVec.getLsbD_zero, Bool.false_or, lane_term f hc hp]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, -, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · intro h
    exact ⟨p / c, List.mem_range.mpr hpc, by simp [h]⟩

/-- `G_SPILL[n]`. -/
def gB (n : Nat) : Nat := let s := n ^^^ (n >>> 1) ^^^ (n >>> 3); (s ^^^ (s <<< 1) ^^^ (s <<< 3) ^^^ (s <<< 4)) % 256

theorem gB_zero : gB 0 = 0 := by decide
theorem gB_lt (n : Nat) : gB n < 256 := Nat.mod_lt _ (by decide)

/-- A byte of `x >>> 60`: its top nibble, then zero. -/
theorem shr60_byte (x : BitVec 64) (b : Nat) :
    (x >>> 60).extractLsb' (8 * b) 8 = if b = 0 then BitVec.ofNat 8 (x >>> 60).toNat else 0#8 := by
  have hx := x.isLt
  have hn : (x >>> 60).toNat < 16 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  split
  · subst_vars; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
  · have h16 : 16 ≤ 2 ^ (8 * b) := Nat.le_trans (by decide : 16 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt (by omega)]
    rfl

theorem shuf_lane (T H : BitVec 256) (hT : ∀ i < 32, T.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (gB (i % 16)))
    {k : Nat} (hk : k < 4) :
    (T.shuffleBytes (H.mapLanes 64 fun v => if 60 < 64 then v >>> 60 else 0#64)).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB (H.extractLsb' (64 * k) 64 >>> 60).toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and]
  unfold BitVec.shuffleBytes
  rw [getLsbD_ofLanes _ (by decide) (by omega) (by omega)]
  have hi : (64 * k + j) / 8 = 8 * k + j / 8 := by omega
  have hr : (64 * k + j) % 8 = j % 8 := by omega
  rw [hi, hr]
  -- The index byte.
  have hidx : (H.mapLanes 64 fun v => if 60 < 64 then v >>> 60 else 0#64).lane 8 (8 * k + j / 8) =
      if j / 8 = 0 then BitVec.ofNat 8 (H.extractLsb' (64 * k) 64 >>> 60).toNat else 0#8 := by
    rw [BitVec.lane, show 8 * (8 * k + j / 8) = 64 * k + 8 * (j / 8) by omega,
      ← BitVec.extractLsb'_extractLsb' _ _ _ 64 _ (by omega)]
    unfold BitVec.mapLanes
    rw [BitVec.extractLsb'_ofLanes64_at _ _ (by omega) (by omega), show 64 * k / 64 = k by omega]
    simp only [BitVec.lane, Nat.reduceLT, ↓reduceIte]
    rw [shr60_byte]
  have hn : (H.extractLsb' (64 * k) 64 >>> 60).toNat < 16 := by
    have := (H.extractLsb' (64 * k) 64).isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  simp only []
  rw [hidx]
  generalize (H.extractLsb' (64 * k) 64 >>> 60).toNat = n at hn ⊢
  by_cases hb : j / 8 = 0
  · simp only [hb, ↓reduceIte, Nat.add_zero]
    have hm : (BitVec.ofNat 8 n).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
    rw [hm, BitVec.toNat_ofNat]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.lane]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 8 by omega), hT _ (by omega),
      show (16 * ((8 * k) / 16) + n % 16) % 16 = n by omega, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      Nat.mod_eq_of_lt (show j < 8 by omega)]
    simp [show j < 8 by omega, hj]
  · simp only [hb, ↓reduceIte, BitVec.msb_zero, Bool.false_eq_true, BitVec.toNat_zero, Nat.zero_mod, Nat.add_zero,
      BitVec.lane]
    rw [hT _ (by omega), show 16 * ((8 * k + j / 8) / 16) % 16 = 0 by omega, gB_zero, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, Nat.zero_testBit,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (gB_lt _) (Nat.pow_le_pow_right (by decide) (by omega) :
        2 ^ 8 ≤ 2 ^ j))]
    simp

theorem gtab : ∀ m < 16, BitVec.ofNat 64 (gB m) =
    let s := BitVec.ofNat 64 m >>> 3 ^^^ BitVec.ofNat 64 m >>> 1 ^^^ BitVec.ofNat 64 m
    s ^^^ s <<< 1 ^^^ s <<< 3 ^^^ s <<< 4 := by decide +kernel

theorem shr_shr (h : BitVec 64) (a : Nat) : h >>> (60 + a) = (h >>> 60) >>> a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

theorem red_vec (lo h : BitVec 64) :
    red64 lo h = lo ^^^ (BitVec.ofNat 64 (gB (h >>> 60).toNat) ^^^ ((h + h) ^^^ h) <<< 3 ^^^ ((h + h) ^^^ h)) := by
  have hn : (h >>> 60).toNat < 16 := by
    have := h.isLt; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hg := gtab _ hn
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hg
  dsimp only at hg
  rw [hg, X86.Pilot.ReduceMap.add_self_shl]
  unfold red64
  rw [show (63 : Nat) = 60 + 3 from rfl, show (61 : Nat) = 60 + 1 from rfl, shr_shr, shr_shr]
  simp only [BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

def G0 : Nat := 7815787534036572928
def G1 : Nat := 14112292170975327407

section
variable [Labels] (env : Env)

omit [Labels] in
theorem w256 {k : Nat} (hk : k < 4) : 64 * k + 64 ≤ AvxWidth.W256.bits := by simp [AvxWidth.bits]; omega

theorem xor_lane (x y : VSym) {k : Nat} (hk : k < 4) :
    ((VSym.bin .xor .W256 x y).eval env).extractLsb' (64 * k) 64 =
      (x.eval env).extractLsb' (64 * k) 64 ^^^ (y.eval env).extractLsb' (64 * k) 64 := by
  simp only [VSym.eval, VBin.apply, lane_vext, BitVec.extractLsb'_xor]
  rw [lane_vlow _ _ _ (w256 hk), lane_vlow _ _ _ (w256 hk)]

theorem low_lane (x : VSym) {k : Nat} (hk : k < 4) :
    ((VSym.un .low .W256 x).eval env).extractLsb' (64 * k) 64 = (x.eval env).extractLsb' (64 * k) 64 := by
  simp only [VSym.eval, VUn.apply, lane_vext]
  rw [lane_vlow _ _ _ (w256 hk)]

theorem shl_lane (x : VSym) {k : Nat} (hk : k < 4) :
    ((VSym.un (.shlq 3) .W256 x).eval env).extractLsb' (64 * k) 64 = (x.eval env).extractLsb' (64 * k) 64 <<< 3 := by
  simp only [VSym.eval, VUn.apply, lane_vext, BitVec.mapLanes]
  rw [BitVec.extractLsb'_ofLanes64_at _ _ (by omega) (by simp [AvxWidth.bits]; omega)]
  simp only [Nat.reduceLT, ↓reduceIte, BitVec.lane, show 64 * (64 * k / 64) = 64 * k by omega]
  rw [lane_vlow _ _ _ (w256 hk)]

theorem add_lane (x : VSym) {k : Nat} (hk : k < 4) :
    ((VSym.bin .addq .W256 x x).eval env).extractLsb' (64 * k) 64 =
      (x.eval env).extractLsb' (64 * k) 64 + (x.eval env).extractLsb' (64 * k) 64 := by
  simp only [VSym.eval, VBin.apply, lane_vext]
  rw [BitVec.extractLsb'_packedBinOp64_at _ _ _ _ (by omega) (by simp [AvxWidth.bits]; omega),
    lane_vlow _ _ _ (w256 hk)]

theorem lanes4_lane (b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((VSym.lanes4 b0 b1 b2 b3).eval env).extractLsb' (64 * k) 64 = ([b0, b1, b2, b3].getD k (.lit 0)).eval env := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [VSym.eval, BitVec.zeroExtend_eq_setWidth, List.getD_cons_zero, List.getD_cons_succ]
  all_goals lane_simp

end

theorem gT_bytes : ∀ i < 32, (vlow .W256 ((BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0 ++
    (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512)).extractLsb' (8 * i) 8 =
      BitVec.ofNat 8 (gB (i % 16)) := by decide +kernel

def z2 : BitVec 512 :=
  ((BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0) ++ (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512

theorem bc_ok : VUn.apply .broadcast128 .W256
    (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512) = z2 := by
  decide +kernel

/-- A byte past a range's first `n` is not among them. -/
theorem notIn_self {T : BitVec 64} {N n o w i : Nat} (hT : NoWrap T N) (hn : n ≤ o) (ho : o + w ≤ N) (hi : i < w) :
    ¬InRange T n (T + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold NoWrap at hT
  range_omega

/-- A byte below a part of a range is not in it. -/
theorem notIn_below {T : BitVec 64} {N n o o' w i : Nat} (hT : NoWrap T N) (h : o + w ≤ o') (ho : o' + n ≤ N)
    (hi : i < w) : ¬InRange (T + BitVec.ofNat 64 o') n (T + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold NoWrap at hT
  range_omega

theorem addr8 (T : BitVec 64) (o j : Nat) :
    T + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * j) = T + BitVec.ofNat 64 (o + 8 * j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte past a part of a range is not in it. -/
theorem notIn_above {T : BitVec 64} {N n o o' w i : Nat} (hT : NoWrap T N) (h : o' + n ≤ o) (ho : o + w ≤ N)
    (hi : i < w) : ¬InRange (T + BitVec.ofNat 64 o') n (T + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold NoWrap at hT
  range_omega

/-- A part of a range, possibly empty, lies in it. -/
theorem inRange_part {T p : BitVec 64} {N n o : Nat} (hT : NoWrap T N) (h : InRange (T + BitVec.ofNat 64 o) n p)
    (hle : o + n ≤ N) : InRange T N p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd h (Nat.not_lt_zero _)
  · exact h.widen hle hT hn

end

end X86.Pilot.VecLanes
