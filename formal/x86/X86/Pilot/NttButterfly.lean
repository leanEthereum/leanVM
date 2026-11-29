module

public import X86.Pilot.XmulXAt
public import X86.Sym.LaneSimp
public import X86.Code.F.Ntt_butterfly
public meta import X86.Code.F.Ntt_butterfly
public meta import X86.Sym

/-!
# Pilot: `ntt::butterfly`, an AVX2 loop and a scalar tail

`butterfly(top, bot, t)` (`crates/stable_prover/pcs/src/ntt.rs`, `zip_rows` with `forward`): `u' = u + v t; v' = v + u'`
on every word pair, eight words at a time (`F64x8`), then the rest one by one. LTO passes `top` in RDI:RSI, `bot` in
RDX:RCX, `t` in R8. The eight-word step reduces each lane with `G_SPILL`'s byte lookup (`VPSHUFB`), the scalar one
with shifts; both are the `F64` product (`red_vec`). The vector turn's stores are decided equal to templates
(`topV`, `botV`) whose lanes are evaluated once over abstract lanes (`top_lane`).
-/

namespace X86.Pilot.NttButterfly

open X86.Sym X86.Code.F.Ntt_butterfly
open X86.Pilot.XmulXAt (mulF64 pS prod_lane0 prod_lane1)
open X86.Pilot.ReduceMap (red64 vS add_self_shl mul8_shl)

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
def tw : VSym := .lanes4 (.var 0) (.var 0) (.var 0) (.var 0)
def gT : VSym := .lanes4 (.lit G0) (.lit G1) (.lit G0) (.lit G1)
def P0 (b : VSym) : VSym := .bin (.clmul 0) .W256 b tw
def P1 (b : VSym) : VSym := .bin (.clmul 17) .W256 b tw
def hiV (b : VSym) : VSym := .bin (.unpack 64 true) .W256 (P0 b) (P1 b)
def loV (b : VSym) : VSym := .bin (.unpack 64 false) .W256 (P0 b) (P1 b)
def zV (b : VSym) : VSym := .bin .xor .W256 (.bin .addq .W256 (hiV b) (hiV b)) (hiV b)
def gV (b : VSym) : VSym := .bin .shuffleBytes .W256 gT (.un (.shrq 60) .W256 (hiV b))
def redV (first : Bool) (b : VSym) : VSym :=
  if first then .bin .xor .W256 (.bin .xor .W256 (.un (.shlq 3) .W256 (zV b)) (gV b)) (zV b)
  else .bin .xor .W256 (.bin .xor .W256 (gV b) (.un (.shlq 3) .W256 (zV b))) (zV b)
def topV (first : Bool) (a b : VSym) : VSym := .bin .xor .W256 (.bin .xor .W256 (loV b) a) (redV first b)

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

theorem hi_lane (b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((hiV (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      (BitVec.clmul (([b0, b1, b2, b3].getD k (.lit 0)).eval env) (env.vars 0)).extractLsb' 64 64 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [hiV, P0, P1, tw, VSym.eval, VBin.apply, List.getD_cons_zero, List.getD_cons_succ]
  all_goals lane_simp
  all_goals rfl

theorem lo_lane (b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((loV (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      (BitVec.clmul (([b0, b1, b2, b3].getD k (.lit 0)).eval env) (env.vars 0)).extractLsb' 0 64 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [loV, P0, P1, tw, VSym.eval, VBin.apply, List.getD_cons_zero, List.getD_cons_succ]
  all_goals lane_simp
  all_goals rfl
end

theorem gT_bytes : ∀ i < 32, (vlow .W256 ((BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0 ++
    (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512)).extractLsb' (8 * i) 8 =
      BitVec.ofNat 8 (gB (i % 16)) := by decide +kernel

section
variable [Labels] (env : Env)

theorem gV_lane (b : VSym) {k : Nat} (hk : k < 4) :
    ((gV b).eval env).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB (((hiV b).eval env).extractLsb' (64 * k) 64 >>> 60).toNat) := by
  simp only [gV, VSym.eval, VBin.apply, VUn.apply, lane_vext, vlow_vext]
  rw [show gT.eval env = (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0 ++
    (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512 from rfl, shuf_lane _ _ gT_bytes hk,
    lane_vlow _ _ _ (w256 hk)]

theorem top_lane (first : Bool) (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((VSym.un .low .W256 (topV first (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3))).eval env).extractLsb' (64 * k) 64 =
      ([a0, a1, a2, a3].getD k (.lit 0)).eval env ^^^
        mulF64 (([b0, b1, b2, b3].getD k (.lit 0)).eval env) (env.vars 0) := by
  rw [low_lane _ _ hk, topV, xor_lane _ _ _ hk, xor_lane _ _ _ hk, lo_lane _ _ _ _ _ hk, lanes4_lane _ _ _ _ _ hk]
  have hz : ((zV (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      ((BitVec.clmul (([b0, b1, b2, b3].getD k (.lit 0)).eval env) (env.vars 0)).extractLsb' 64 64 +
        (BitVec.clmul (([b0, b1, b2, b3].getD k (.lit 0)).eval env) (env.vars 0)).extractLsb' 64 64) ^^^
        (BitVec.clmul (([b0, b1, b2, b3].getD k (.lit 0)).eval env) (env.vars 0)).extractLsb' 64 64 := by
    rw [zV, xor_lane _ _ _ hk, add_lane _ _ hk, hi_lane _ _ _ _ _ hk]
  have hg := gV_lane env (.lanes4 b0 b1 b2 b3) hk
  rw [hi_lane _ _ _ _ _ hk] at hg
  unfold mulF64
  rw [red_vec]
  cases first
  all_goals simp only [redV, Bool.false_eq_true, ↓reduceIte]
  all_goals rw [xor_lane _ _ _ hk, xor_lane _ _ _ hk, shl_lane _ _ hk, hg, hz]
  all_goals ac_rfl
end

/-- The bottom half's eight-word step: `v + u'`. -/
def botV (first : Bool) (a b : VSym) : VSym := .bin .xor .W256 (topV first a b) b

/-- Four words from offset `o` of region `r`. -/
def ld (r o : Nat) : VSym := .lanes4 (.load r o 8) (.load r (o + 8) 8) (.load r (o + 16) 8) (.load r (o + 24) 8)

theorem ld_getD (r o : Nat) {k : Nat} (hk : k < 4) :
    [Sym.load r o 8, .load r (o + 8) 8, .load r (o + 16) 8, .load r (o + 24) 8].getD k (.lit 0) =
      .load r (o + 8 * k) 8 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals rfl

section
variable [Labels] (env : Env)

theorem bot_lane (first : Bool) (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((VSym.un .low .W256 (botV first (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3))).eval env).extractLsb' (64 * k) 64 =
      ([b0, b1, b2, b3].getD k (.lit 0)).eval env ^^^ (([a0, a1, a2, a3].getD k (.lit 0)).eval env ^^^
        mulF64 (([b0, b1, b2, b3].getD k (.lit 0)).eval env) (env.vars 0)) := by
  rw [low_lane _ _ hk, botV, xor_lane _ _ _ hk, ← low_lane _ _ hk, top_lane _ _ _ _ _ _ _ _ _ _ hk,
    lanes4_lane _ _ _ _ _ hk, BitVec.xor_comm]

end

/-- The scalar step's `u'`, as the tail computes it: `u` folded into the reduction. -/
def uT (u b : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.vlane (pS b (.var 0)) 0) u)
    (.bin .add .W64 (vS (.vlane (pS b (.var 0)) 1)) (vS (.vlane (pS b (.var 0)) 1))))
    (.bin .xor .W64 (.bin .shl .W64 (vS (.vlane (pS b (.var 0)) 1)) (.lit 4))
      (.bin .mul .W64 (vS (.vlane (pS b (.var 0)) 1)) (.lit 8)))) (vS (.vlane (pS b (.var 0)) 1))

theorem vS_eval [Labels] (E : Env) (hi : Sym) :
    (vS hi).eval E = (hi.eval E >>> 60 ^^^ hi.eval E) ^^^ (hi.eval E >>> 61 ^^^ hi.eval E >>> 63) := by
  simp only [vS, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl, show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl]
  rfl

theorem uT_eval [Labels] (E : Env) (u b : Sym) : (uT u b).eval E = u.eval E ^^^ mulF64 (b.eval E) (E.vars 0) := by
  rw [show (uT u b).eval E = (((Sym.vlane (pS b (.var 0)) 0).eval E ^^^ u.eval E ^^^
    ((vS (.vlane (pS b (.var 0)) 1)).eval E + (vS (.vlane (pS b (.var 0)) 1)).eval E)) ^^^
    ((vS (.vlane (pS b (.var 0)) 1)).eval E <<< 4 ^^^ (vS (.vlane (pS b (.var 0)) 1)).eval E * 8#64)) ^^^
    (vS (.vlane (pS b (.var 0)) 1)).eval E from by
      simp only [uT, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]]
  rw [vS_eval, prod_lane0, prod_lane1, add_self_shl, mul8_shl]
  unfold mulF64 red64
  rw [show (Sym.var 0).eval E = E.vars 0 from rfl]
  generalize BitVec.clmul (b.eval E) (E.vars 0) = P
  dsimp only
  rw [show ∀ h : BitVec 64, h >>> 63 ^^^ h >>> 61 ^^^ h >>> 60 = h >>> 60 ^^^ (h >>> 61 ^^^ h >>> 63) from
    fun _ => by ac_rfl]
  ac_rfl

/-! ## The walks -/

def tblL : Label := ".LCPI245_1"
/-- `len / 8`, the slices' whole chunks. -/
def n8T : Sym := .bin .shr .W64 (.reg .rsi) (.lit 3)
def n8B : Sym := .bin .shr .W64 (.reg .rcx) (.lit 3)
def minS : Sym := .ite (.not (.cmp .ult .W64 n8T n8B)) n8B n8T
/-- `bot.len() % 8`. -/
def raxS : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rcx)) (.lit 7)
def rTS : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .rsi)) (.lit 7)
/-- The tail's count. -/
def nrS : Sym := .ite (.cmp .ult .W64 rTS (.reg .rax)) rTS (.reg .rax)
def mask : Nat := 1152921504606846968
def v0S : VSym := .lanes4 (.var 0) (.lit 0) (.lit 0) (.lit 0)
def tAddr : Sym := .bin .add .W64 (.reg .rdi) (.reg .r9)
def bAddr : Sym := .bin .add .W64 (.reg .rdx) (.reg .r9)
def tS : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rdx) (.lit 8))
def bS : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdx) (.lit 8))

/-- At the entry: `G_SPILL` (region 0). -/
def SE : SState := init [16] [] [(tblL, 0)]
/-- A block: eight words of `top` (region 0) and of `bot` (region 1). -/
def SV : SState := ((((init [64, 64] []).withAlias tAddr 0 0).withAlias bAddr 1 0).setVReg .mm0 (some v0S)
  |>.setVReg .mm1 (some tw)).setVReg .mm2 (some gT)
/-- Before the tail: the push and the return address (region 0). -/
def ST : SState := (init [16] [(.rsp, .ptr 0 8)]).setVReg .mm0 (some v0S)
/-- A tail word: the stack (region 0), the `top` word (1), the `bot` word (2). -/
def SR : SState := (((init [16, 8, 8] [(.rsp, .ptr 0 0)]).withAlias tS 1 0).withAlias bS 2 0).setVReg .mm0 (some v0S)

sym_walk wE := run code jumps [16, 54] 0 SE
sym_walk wV := run code jumps [16, 54] 16 SV
sym_walk wT := run code jumps [68] 54 ST
sym_walk wR := run code jumps [68] 68 SR

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

theorem wE_ok : (wE.S0.reg .rax == some raxS && wE.S0.reg .rdi == some (.reg .rdi) &&
    wE.S0.reg .rsi == some (.reg .rsi) && wE.S0.reg .rdx == some (.reg .rdx) && wE.S0.reg .rcx == some (.reg .rcx) &&
    wE.S0.reg .rsp == some (.reg .rsp) && wE.S0.vreg .mm0 == some (.lanes4 (.reg .r8) (.lit 0) (.lit 0) (.lit 0)) &&
    csOk wE.S0 && wE.S0.mem == [] &&
    wE.S1.reg .rax == some raxS && wE.S1.reg .rdi == some (.reg .rdi) && wE.S1.reg .rsi == some (.reg .rsi) &&
    wE.S1.reg .rdx == some (.reg .rdx) && wE.S1.reg .rcx == some (.reg .rcx) &&
    wE.S1.reg .r8 == some (.bin .shl .W64 minS (.lit 6)) && wE.S1.reg .r9 == some (.lit 0) &&
    wE.S1.reg .rsp == some (.reg .rsp) && wE.S1.vreg .mm0 == some (.lanes4 (.reg .r8) (.lit 0) (.lit 0) (.lit 0)) &&
    wE.S1.vreg .mm1 == some (.lanes4 (.reg .r8) (.reg .r8) (.reg .r8) (.reg .r8)) &&
    wE.S1.vreg .mm2 == some (.un .broadcast128 .W256 (.lanes4 (.load 0 0 8) (.load 0 8 8) (.lit 0) (.lit 0))) &&
    csOk wE.S1 && wE.S1.mem == []) = true := by decide +kernel

/-- The stores of a block, decided against the templates. -/
def vStores (S : SState) : Bool :=
  (List.range 8).all fun j =>
    loadSym S.mem 0 (8 * j) 8 == .vlane (.un .low .W256 (topV (decide (j < 4)) (ld 0 (32 * (j / 4)))
      (ld 1 (32 * (j / 4))))) (j % 4) &&
    loadSym S.mem 1 (8 * j) 8 == .vlane (.un .low .W256 (botV (decide (j < 4)) (ld 0 (32 * (j / 4)))
      (ld 1 (32 * (j / 4))))) (j % 4)

def vKeep (S : SState) : Bool :=
  S.reg .rdi == some (.reg .rdi) && S.reg .rsi == some (.reg .rsi) && S.reg .rdx == some (.reg .rdx) &&
    S.reg .rcx == some (.reg .rcx) && S.reg .rax == some (.reg .rax) && S.reg .r8 == some (.reg .r8) &&
    S.reg .rsp == some (.reg .rsp) && S.vreg .mm0 == some v0S && S.vreg .mm1 == some tw && S.vreg .mm2 == some gT &&
    csOk S && writesWithin S [(0, 0, 64), (1, 0, 64)] && S.regions == [64, 64]

theorem wV_ok : (vKeep wV.S0 && wV.S0.reg .r9 == some (.bin .add .W64 (.lit 64) (.reg .r9))) = true := by
  decide +kernel
theorem wV_st : vStores wV.S0 = true := by decide +kernel

theorem wT_ok : (wT.S0.reg .rsp == some (.ptr 0 16) && csOk wT.S0 && wT.S0.mem == [] &&
    wT.S1.reg .rax == some nrS && wT.S1.reg .rdx == some (.lit 0) &&
    wT.S1.reg .rsi == some (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .and .W64 (.reg .rsi) (.lit mask)) (.lit 8))) &&
    wT.S1.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .and .W64 (.reg .rcx) (.lit mask)) (.lit 8))) &&
    wT.S1.reg .rsp == some (.ptr 0 0) && kept5.all (fun q => wT.S1.reg q == some (.reg q)) &&
    wT.S1.vreg .mm0 == some v0S && loadSym wT.S1.mem 0 0 8 == .reg .rbx && writesWithin wT.S1 [(0, 0, 8)] &&
    wT.S1.regions == [16]) = true := by decide +kernel

def rStores (S : SState) : Bool :=
  loadSym S.mem 1 0 8 == uT (.load 1 0 8) (.load 2 0 8) &&
    loadSym S.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (uT (.load 1 0 8) (.load 2 0 8)) &&
    writesWithin S [(1, 0, 8), (2, 0, 8)] && S.regions == [16, 8, 8] && kept5.all (fun q => S.reg q == some (.reg q))

theorem wR_ok : (rStores wR.S0 && rStores wR.S1 && wR.S0.reg .rax == some (.reg .rax) &&
    wR.S0.reg .rcx == some (.reg .rcx) && wR.S0.reg .rsi == some (.reg .rsi) &&
    wR.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && wR.S0.reg .rsp == some (.ptr 0 0) &&
    wR.S0.vreg .mm0 == some v0S &&
    wR.S1.reg .rsp == some (.ptr 0 16) && wR.S1.reg .rbx == some (.load 0 0 8)) = true := by decide +kernel


/-! ## Arithmetic -/

theorem and7 (x : BitVec 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (x.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  rw [show (7 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shr3 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 3) = BitVec.ofNat 64 (x.toNat / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  rw [show ∀ (y : BitVec 64) (n : Nat), y.ushiftRight n = y >>> n from fun _ _ => rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem mask_bits : ∀ i < 64, (1152921504606846968 : Nat).testBit i = decide (3 ≤ i ∧ i < 60) := by decide

theorem nat_mask (n : Nat) (hn : n < 2 ^ 60) : n &&& 1152921504606846968 = 8 * (n / 8) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 8 * (n / 8) = (n >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h3 : i < 3
  · rw [mask_bits i (by omega)]; simp [show ¬3 ≤ i by omega]
  · by_cases h60 : i < 60
    · rw [mask_bits i (by omega), show 3 + (i - 3) = i by omega]; simp [show 3 ≤ i by omega, h60]
    · have hb : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [show 3 + (i - 3) = i by omega, hb]
      simp

theorem mask_and (x : BitVec 64) (hx : x.toNat < 2 ^ 60) :
    BinOp.apply .and .W64 x (BitVec.ofNat 64 1152921504606846968) = BitVec.ofNat 64 (8 * (x.toNat / 8)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1152921504606846968 : Nat) % 2 ^ 64 = 1152921504606846968 from rfl, nat_mask _ hx]
  omega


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

/-! ## The contract -/

/-- `forward`'s `u'` and `v'`. -/
def fwdU (a b t : BitVec 64) : BitVec 64 := a ^^^ mulF64 b t
def fwdV (a b t : BitVec 64) : BitVec 64 := b ^^^ fwdU a b t

def z0 (t : BitVec 64) : BitVec 512 :=
  ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ t)).zeroExtend 512
def z1 (t : BitVec 64) : BitVec 512 := ((t ++ t) ++ (t ++ t)).zeroExtend 512
def z2 : BitVec 512 :=
  ((BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0) ++ (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512

theorem bc_ok : VUn.apply .broadcast128 .W256
    (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512) = z2 := by
  decide +kernel

def TOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def BOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def nTOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def nBOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def tOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8
/-- The blocks of eight both rows have. -/
def nbOf (m : MachineData) : Nat := min (nTOf m / 8) (nBOf m / 8)
/-- The pairs of the rows' rests. -/
def nrOf (m : MachineData) : Nat := min (nTOf m % 8) (nBOf m % 8)
/-- Where the rows' rests start. -/
def oTOf (m : MachineData) : Nat := 8 * (nTOf m / 8)
def oBOf (m : MachineData) : Nat := 8 * (nBOf m / 8)
/-- The push's slot, below the return address. -/
def Fk (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 8
def tW (d : DataMem) (m : MachineData) (i : Nat) : BitVec 64 := word d (TOf m + BitVec.ofNat 64 (8 * i))
def bW (d : DataMem) (m : MachineData) (i : Nat) : BitVec 64 := word d (BOf m + BitVec.ofNat 64 (8 * i))

/-- The blocks' words below `n` done. -/
def VDone (m : MachineData) (d : DataMem) (n : Nat) : Prop :=
  ∀ i < n, tW d m i = fwdU (tW m.dmem m i) (bW m.dmem m i) (tOf m) ∧
    bW d m i = fwdV (tW m.dmem m i) (bW m.dmem m i) (tOf m)

/-- The rests' first `n` pairs done. -/
def TDone (m : MachineData) (d : DataMem) (n : Nat) : Prop :=
  ∀ j < n, tW d m (oTOf m + j) = fwdU (tW m.dmem m (oTOf m + j)) (bW m.dmem m (oBOf m + j)) (tOf m) ∧
    bW d m (oBOf m + j) = fwdV (tW m.dmem m (oTOf m + j)) (bW m.dmem m (oBOf m + j)) (tOf m)

theorem fk_add (m : MachineData) : Fk m + BitVec.ofNat 64 8 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [Host]

def tbl : BitVec 64 := (Labels.label tblL).toBitVec

/-- The precondition: the rows data memory (lengths below `2^60`, as Rust slices of words), apart, not wrapping; the
push's slot and the return address likewise, apart from the rows; `G_SPILL` at its label. -/
structure Pre (m : MachineData) : Prop where
  nTlt : nTOf m < 2 ^ 60
  nBlt : nBOf m < 2 ^ 60
  tMap : Mapped m.dmem (TOf m) (8 * nTOf m)
  tNw : NoWrap (TOf m) (8 * nTOf m)
  bMap : Mapped m.dmem (BOf m) (8 * nBOf m)
  bNw : NoWrap (BOf m) (8 * nBOf m)
  tb : Apart (TOf m) (8 * nTOf m) (BOf m) (8 * nBOf m)
  kLo : 8 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Fk m) 16
  kNw : NoWrap (Fk m) 16
  tk : Apart (TOf m) (8 * nTOf m) (Fk m) 16
  bk : Apart (BOf m) (8 * nBOf m) (Fk m) 16
  gMap : Mapped m.dmem tbl 16
  gNw : NoWrap tbl 16
  g0 : word m.dmem tbl = BitVec.ofNat 64 G0
  g1 : word m.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1

/-- The postcondition: `forward` on every pair of the blocks and of the rests; every byte but the rows' and the push's
as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  VDone m m'.dmem (8 * nbOf m) ∧ TDone m m'.dmem (nrOf m) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (TOf m) (8 * nTOf m) p ∨ InRange (BOf m) (8 * nBOf m) p ∨
      InRange (Fk m) 8 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At a block, `q` done. -/
structure VH (k : Nat) (m : MachineData) (q : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 16)
  lt : q < nbOf m
  rdi : st.data.regs.get64 .rdi = TOf m
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdx : st.data.regs.get64 .rdx = BOf m
  rcx : st.data.regs.get64 .rcx = m.regs.get64 .rcx
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (nBOf m % 8)
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (64 * nbOf m)
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (64 * q)
  rsp : rspOf st.data = rspOf m
  v0 : st.data.zmms.get512 .mm0 = z0 (tOf m)
  v1 : st.data.zmms.get512 .mm1 = z1 (tOf m)
  v2 : st.data.zmms.get512 .mm2 = z2
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (TOf m) (64 * q) p ∨ InRange (BOf m) (64 * q) p)
  done : VDone m st.data.dmem (8 * q)
  kept : Kept m.dmem st.data.dmem

/-- Past the blocks. -/
structure AtT (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  rdi : st.data.regs.get64 .rdi = TOf m
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdx : st.data.regs.get64 .rdx = BOf m
  rcx : st.data.regs.get64 .rcx = m.regs.get64 .rcx
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (nBOf m % 8)
  rsp : rspOf st.data = rspOf m
  v0 : st.data.zmms.get512 .mm0 = z0 (tOf m)
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : SameOutside m.dmem st.data.dmem
    (fun p => InRange (TOf m) (64 * nbOf m) p ∨ InRange (BOf m) (64 * nbOf m) p)
  done : VDone m st.data.dmem (8 * nbOf m)
  kept : Kept m.dmem st.data.dmem

/-- At a pair of the rests, `j` done. -/
structure TH (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 68)
  lt : j < nrOf m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (nrOf m)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 j
  rsi : st.data.regs.get64 .rsi = TOf m + BitVec.ofNat 64 (8 * oTOf m)
  rcx : st.data.regs.get64 .rcx = BOf m + BitVec.ofNat 64 (8 * oBOf m)
  rsp : rspOf st.data = Fk m
  sbx : word st.data.dmem (Fk m) = m.regs.get64 .rbx
  ret : word st.data.dmem (Fk m + BitVec.ofNat 64 8) = word m.dmem (rspOf m)
  v0 : st.data.zmms.get512 .mm0 = z0 (tOf m)
  cs : ∀ r ∈ kept5, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (TOf m) (64 * nbOf m) p ∨
    InRange (BOf m) (64 * nbOf m) p ∨ InRange (TOf m + BitVec.ofNat 64 (8 * oTOf m)) (8 * j) p ∨
    InRange (BOf m + BitVec.ofNat 64 (8 * oBOf m)) (8 * j) p ∨ InRange (Fk m) 8 p)
  vdone : VDone m st.data.dmem (8 * nbOf m)
  tdone : TDone m st.data.dmem j
  kept : Kept m.dmem st.data.dmem

theorem eval_lanes4 (E : Env) (a b c d : Sym) :
    (VSym.lanes4 a b c d).eval E = ((d.eval E ++ c.eval E) ++ (b.eval E ++ a.eval E)).zeroExtend 512 := by
  rw [VSym.eval]

theorem eval_r8 {E : Env} {t : BitVec 64} (h : E.regs .r8 = t) :
    (VSym.lanes4 (.reg .r8) (.lit 0) (.lit 0) (.lit 0)).eval E = z0 t := by
  rw [eval_lanes4, show (Sym.reg .r8).eval E = E.regs .r8 from rfl, h]
  rfl

theorem eval_r8x4 {E : Env} {t : BitVec 64} (h : E.regs .r8 = t) :
    (VSym.lanes4 (.reg .r8) (.reg .r8) (.reg .r8) (.reg .r8)).eval E = z1 t := by
  rw [eval_lanes4, show (Sym.reg .r8).eval E = E.regs .r8 from rfl, h]
  rfl

theorem eval_v0S {E : Env} {t : BitVec 64} (h : E.vars 0 = t) : v0S.eval E = z0 t := by
  rw [v0S, eval_lanes4, show (Sym.var 0).eval E = E.vars 0 from rfl, h]
  rfl

theorem eval_tw {E : Env} {t : BitVec 64} (h : E.vars 0 = t) : tw.eval E = z1 t := by
  rw [tw, eval_lanes4, show (Sym.var 0).eval E = E.vars 0 from rfl, h]
  rfl

theorem eval_gT (E : Env) : gT.eval E = z2 := by
  rw [gT, eval_lanes4]
  rfl

omit [Host] in
theorem sizes (m : MachineData) : 8 * nbOf m ≤ oTOf m ∧ 8 * nbOf m ≤ oBOf m ∧ oTOf m + nrOf m ≤ nTOf m ∧
    oBOf m + nrOf m ≤ nBOf m := by
  unfold nbOf oTOf oBOf nrOf
  omega

theorem minS_eval {m : MachineData} {E : Env} (hsi : E.regs .rsi = m.regs.get64 .rsi) (hcx : E.regs .rcx = m.regs.get64 .rcx) :
    minS.eval E = BitVec.ofNat 64 (nbOf m) := by
  have hT : n8T.eval E = BitVec.ofNat 64 (nTOf m / 8) := by
    show BinOp.apply .shr .W64 (E.regs .rsi) (BitVec.ofNat 64 3) = _
    rw [hsi, shr3]; rfl
  have hB : n8B.eval E = BitVec.ofNat 64 (nBOf m / 8) := by
    show BinOp.apply .shr .W64 (E.regs .rcx) (BitVec.ofNat 64 3) = _
    rw [hcx, shr3]; rfl
  have hlT : nTOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have hlB : nBOf m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  show (if (SBool.not (SBool.cmp .ult .W64 n8T n8B)).eval E then n8B.eval E else n8T.eval E) = _
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hT, hB, BitVec.toNat_ofNat]
  unfold nbOf
  simp only [Width.bits]
  by_cases h : nTOf m / 8 < nBOf m / 8
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [h, Nat.min_eq_right (by omega : nBOf m / 8 ≤ nTOf m / 8)]

/-- **The entry**: past the blocks when there are none, else at the first. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => AtT k m st ∨ VH k m 0 st) ⟨m, Host.addrOf k⟩ := by
  let E := Env.ofMachine m [(tbl, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.gMap, hpre.gNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m := match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hdi0⟩, hsi0⟩, hdx0⟩, hcx0⟩, hsp0⟩, hv00⟩, hcs0⟩, hm0⟩, hax1⟩, hdi1⟩, hsi1⟩,
    hdx1⟩, hcx1⟩, h81⟩, h91⟩, hsp1⟩, hv01⟩, hv11⟩, hv21⟩, hcs1⟩, hm1⟩ := hok
  have hmin := minS_eval (m := m) (E := E) rfl rfl
  have hrax : raxS.eval E = BitVec.ofNat 64 (nBOf m % 8) := and7 _
  have hlT : nTOf m < 2 ^ 60 := hpre.nTlt
  have hnb : 64 * nbOf m < 2 ^ 64 := by unfold nbOf; omega
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0)).eval E = b →
      (b = true ↔ nbOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, hmin] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have h0 := (hz _ hc.1).mp rfl
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', hm'.regs .rdi _ hdi0, hm'.regs .rsi _ hsi0, hm'.regs .rdx _ hdx0, hm'.regs .rcx _ hcx0,
      (hm'.regs .rax _ hax0).trans hrax, hm'.regs .rsp _ hsp0, (hm'.vregs .mm0 _ hv00).trans (eval_r8 rfl),
      hm'.calleeSaved hcs0, hm'.df,
      fun p _ => by rw [hd], fun i hi => absurd hi (by omega), hd ▸ Kept.refl _⟩
  · have h0 : nbOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', by omega, hm'.regs .rdi _ hdi1, hm'.regs .rsi _ hsi1, hm'.regs .rdx _ hdx1, hm'.regs .rcx _ hcx1,
      (hm'.regs .rax _ hax1).trans hrax, ?_, (hm'.regs .r9 _ h91).trans (by rw [Nat.mul_zero]; rfl), hm'.regs .rsp _ hsp1,
      (hm'.vregs .mm0 _ hv01).trans (eval_r8 rfl), (hm'.vregs .mm1 _ hv11).trans (eval_r8x4 rfl), ?_,
      hm'.calleeSaved hcs1, hm'.df, fun p _ => by rw [hd],
      fun i hi => absurd hi (by omega), hd ▸ Kept.refl _⟩
    · rw [hm'.regs .r8 _ h81]
      show BinOp.apply .shl .W64 (minS.eval E) (BitVec.ofNat 64 6) = _
      rw [hmin]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      unfold nbOf at hnb ⊢
      omega
    · rw [hm'.vregs .mm2 _ hv21, show (VSym.un .broadcast128 .W256 (.lanes4 (.load 0 0 8) (.load 0 8 8) (.lit 0)
        (.lit 0))).eval E = VUn.apply .broadcast128 .W256 (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++
        (E.load 0 8 8 ++ E.load 0 0 8)).zeroExtend 512) by rw [VSym.eval, eval_lanes4]; rfl]
      rw [load_eq (r := 0) rfl hpre.gMap (by decide), load_eq (r := 0) rfl hpre.gMap (by decide), BitVec.add_zero,
        hpre.g0, hpre.g1, bc_ok]

/-- A block's environment: `top`'s and `bot`'s eight words at block `q`. -/
abbrev EV (m d : MachineData) (q : Nat) : Env :=
  Env.ofMachine d [(TOf m + BitVec.ofNat 64 (64 * q), 64), (BOf m + BitVec.ofNat 64 (64 * q), 64)] (fun _ => tOf m) 0

omit [Host] in
theorem vq {m : MachineData} {q : Nat} (hlt : q < nbOf m) : 64 * q + 64 ≤ 8 * nTOf m ∧ 64 * q + 64 ≤ 8 * nBOf m := by
  unfold nbOf at hlt; omega

theorem vwf {m d : MachineData} (hpre : Pre m) {q : Nat} (hlt : q < nbOf m) (hk : Kept m.dmem d.dmem) :
    (EV m d q).WF := by
  have hq := vq hlt
  have hab : Apart (TOf m + BitVec.ofNat 64 (64 * q)) 64 (BOf m + BitVec.ofNat 64 (64 * q)) 64 :=
    hpre.tb.shift hpre.tNw hpre.bNw hq.1 hq.2 (by decide) (by decide)
  exact Env.wf_of ⟨⟨(hpre.tMap.shift (o := 64 * q) (n' := 64) hq.1).of_kept hk,
    hpre.tNw.shift (o := 64 * q) (n' := 64) hq.1 (by decide)⟩, ⟨(hpre.bMap.shift (o := 64 * q) (n' := 64) hq.2).of_kept hk,
    hpre.bNw.shift (o := 64 * q) (n' := 64) hq.2 (by decide)⟩, trivial⟩ (by simp [hab])

theorem vmatch {k : Nat} {m : MachineData} {q : Nat} {st : MachineState} (hH : VH k m q st) :
    Match (EV m st.data q) SV st.data := by
  have h0 : Match (EV m st.data q) (init [64, 64] []) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial
  have ha : tAddr.eval (EV m st.data q) = (EV m st.data q).base 0 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r9) = _
    rw [Env.base_eq (b := TOf m + BitVec.ofNat 64 (64 * q)) (n := 64) rfl, hH.rdi, hH.r9]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  have hb : bAddr.eval (EV m st.data q) = (EV m st.data q).base 1 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .r9) = _
    rw [Env.base_eq (b := BOf m + BitVec.ofNat 64 (64 * q)) (n := 64) rfl, hH.rdx, hH.r9]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  have h1 : Match (EV m st.data q) ((init [64, 64] []).withAlias tAddr 0 0) st.data := h0.withAlias ha
  have h2 : Match (EV m st.data q) (((init [64, 64] []).withAlias tAddr 0 0).withAlias bAddr 1 0) st.data :=
    h1.withAlias hb
  have h3 := h2.withVReg .mm0 (v := v0S) (hH.v0.trans (eval_v0S (E := EV m st.data q) (t := tOf m) rfl).symm)
  have h4 := h3.withVReg .mm1 (v := tw) (hH.v1.trans (eval_tw (E := EV m st.data q) (t := tOf m) rfl).symm)
  have h5 := h4.withVReg .mm2 (v := gT) (hH.v2.trans (eval_gT (EV m st.data q)).symm)
  exact h5

omit [Host] in
theorem wV_ww : writesWithin wV.S0 [(0, 0, 64), (1, 0, 64)] = true := by decide +kernel
omit [Host] in
theorem wV_rg : wV.S0.regions = [64, 64] := by decide +kernel

/-- The initial words of block `q`, still in place. -/
theorem vinit {k : Nat} {m : MachineData} (hpre : Pre m) {q : Nat} {st : MachineState} (hH : VH k m q st) {j : Nat}
    (hj : j < 8) : (EV m st.data q).load 0 (8 * j) 8 = tW m.dmem m (8 * q + j) ∧
      (EV m st.data q).load 1 (8 * j) 8 = bW m.dmem m (8 * q + j) := by
  have hq := vq hH.lt
  refine ⟨?_, ?_⟩
  · rw [load_eq (r := 0) rfl ((hpre.tMap.shift (o := 64 * q) (n' := 64) hq.1).of_kept hH.kept) (by omega), addr8,
      show 64 * q + 8 * j = 8 * (8 * q + j) by omega]
    exact hH.frame.word fun i hi => not_or.mpr ⟨notIn_self hpre.tNw (by omega) (by omega) hi,
      hpre.tb.symm.notIn hpre.bNw hpre.tNw (by omega) (by omega) hi⟩
  · rw [load_eq (r := 1) rfl ((hpre.bMap.shift (o := 64 * q) (n' := 64) hq.2).of_kept hH.kept) (by omega), addr8,
      show 64 * q + 8 * j = 8 * (8 * q + j) by omega]
    exact hH.frame.word fun i hi => not_or.mpr ⟨hpre.tb.notIn hpre.tNw hpre.bNw (by omega) (by omega) hi,
      notIn_self hpre.bNw (by omega) (by omega) hi⟩

/-- A block's stored words: `forward` on its pairs. -/
theorem vwords {k : Nat} {m : MachineData} (hpre : Pre m) {q : Nat} {st st' : MachineState} (hH : VH k m q st)
    (hm' : Match (EV m st.data q) wV.S0 st'.data) {j : Nat} (hj : j < 8) :
    word st'.data.dmem (TOf m + BitVec.ofNat 64 (8 * (8 * q + j))) =
      fwdU (tW m.dmem m (8 * q + j)) (bW m.dmem m (8 * q + j)) (tOf m) ∧
    word st'.data.dmem (BOf m + BitVec.ofNat 64 (8 * (8 * q + j))) =
      fwdV (tW m.dmem m (8 * q + j)) (bW m.dmem m (8 * q + j)) (tOf m) := by
  have hwf := vwf hpre hH.lt hH.kept
  have hs := List.all_eq_true.mp wV_st j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨h0, h1⟩ := hs
  have hk : j % 4 < 4 := Nat.mod_lt _ (by decide)
  have hoff : 32 * (j / 4) + 8 * (j % 4) = 8 * j := by omega
  obtain ⟨hT0, hB0⟩ := vinit hpre hH hj
  have hw0 := hm'.word hwf (r := 0) (sz := 64) (by rw [wV_rg]; rfl) rfl (o := 8 * j) (by omega)
  have hw1 := hm'.word hwf (r := 1) (sz := 64) (by rw [wV_rg]; rfl) rfl (o := 8 * j) (by omega)
  rw [addr8, show 64 * q + 8 * j = 8 * (8 * q + j) by omega] at hw0 hw1
  refine ⟨hw0.trans ?_, hw1.trans ?_⟩
  · rw [h0]
    show ((VSym.un .low .W256 (topV _ (ld 0 _) (ld 1 _))).eval (EV m st.data q)).extractLsb' (64 * (j % 4)) 64 = _
    rw [ld, ld, top_lane _ _ _ _ _ _ _ _ _ _ hk, ld_getD _ _ hk, ld_getD _ _ hk, hoff]
    show (EV m st.data q).load 0 (8 * j) 8 ^^^ mulF64 ((EV m st.data q).load 1 (8 * j) 8) (tOf m) = _
    rw [hT0, hB0]
    rfl
  · rw [h1]
    show ((VSym.un .low .W256 (botV _ (ld 0 _) (ld 1 _))).eval (EV m st.data q)).extractLsb' (64 * (j % 4)) 64 = _
    rw [ld, ld, bot_lane _ _ _ _ _ _ _ _ _ _ hk, ld_getD _ _ hk, ld_getD _ _ hk, hoff]
    show (EV m st.data q).load 1 (8 * j) 8 ^^^ ((EV m st.data q).load 0 (8 * j) 8 ^^^
      mulF64 ((EV m st.data q).load 1 (8 * j) 8) (tOf m)) = _
    rw [hT0, hB0]
    rfl

/-- A block's frame: its two parts. -/
theorem vframe {k : Nat} {m : MachineData} (hpre : Pre m) {q : Nat} {st st' : MachineState} (hH : VH k m q st)
    (hm' : Match (EV m st.data q) wV.S0 st'.data) :
    SameOutside st.data.dmem st'.data.dmem (fun p => InRange (TOf m + BitVec.ofNat 64 (64 * q)) 64 p ∨
      InRange (BOf m + BitVec.ofNat 64 (64 * q)) 64 p) := by
  have hq := vq hH.lt
  have hwf := vwf hpre hH.lt hH.kept
  have hna : NoWrap (TOf m + BitVec.ofNat 64 (64 * q)) 64 := hpre.tNw.shift (o := 64 * q) (n' := 64) hq.1 (by decide)
  have hnb : NoWrap (BOf m + BitVec.ofNat 64 (64 * q)) 64 := hpre.bNw.shift (o := 64 * q) (n' := 64) hq.2 (by decide)
  refine (hm'.sameOutside_within hwf wV_ww).mono fun p ⟨w, hw, b', sz', hbq, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;>
    simp only [EV, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hbq <;> obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
  · exact .inl ((inRange_iff hna).mpr ⟨by omega, by omega⟩)
  · exact .inr ((inRange_iff hnb).mpr ⟨by omega, by omega⟩)

/-- After block `q`: the frame and the words done, for `q + 1` blocks. -/
theorem vnext {k : Nat} {m : MachineData} (hpre : Pre m) {q : Nat} {st st' : MachineState} (hH : VH k m q st)
    (hm' : Match (EV m st.data q) wV.S0 st'.data) :
    SameOutside m.dmem st'.data.dmem (fun p => InRange (TOf m) (64 * (q + 1)) p ∨
      InRange (BOf m) (64 * (q + 1)) p) ∧ VDone m st'.data.dmem (8 * (q + 1)) := by
  have hq := vq hH.lt
  have hF := vframe hpre hH hm'
  have hna : NoWrap (TOf m + BitVec.ofNat 64 (64 * q)) 64 := hpre.tNw.shift (o := 64 * q) (n' := 64) hq.1 (by decide)
  have hnb : NoWrap (BOf m + BitVec.ofNat 64 (64 * q)) 64 := hpre.bNw.shift (o := 64 * q) (n' := 64) hq.2 (by decide)
  have hbT : Apart (BOf m + BitVec.ofNat 64 (64 * q)) 64 (TOf m) (8 * nTOf m) :=
    (hpre.tb.part hpre.tNw hpre.bNw (o := 64 * q) (m := 64) hq.2 (by omega) (by decide)).symm
  have haB : Apart (TOf m + BitVec.ofNat 64 (64 * q)) 64 (BOf m) (8 * nBOf m) :=
    (hpre.tb.symm.part hpre.bNw hpre.tNw (o := 64 * q) (m := 64) hq.1 (by omega) (by decide)).symm
  refine ⟨(hH.frame.trans hF).mono fun p h => ?_, fun i hi => ?_⟩
  · rcases h with (h | h) | (h | h)
    · exact .inl (h.mono (by omega))
    · exact .inr (h.mono (by omega))
    · exact .inl (h.widen (by omega) (hpre.tNw.mono (by omega)) (by decide))
    · exact .inr (h.widen (by omega) (hpre.bNw.mono (by omega)) (by decide))
  · by_cases hi8 : i < 8 * q
    · obtain ⟨h1, h2⟩ := hH.done i hi8
      refine ⟨Eq.trans ?_ h1, Eq.trans ?_ h2⟩
      · exact hF.word fun j hj => not_or.mpr ⟨notIn_below hpre.tNw (by omega) (by omega) hj,
          hbT.notIn hnb hpre.tNw (Nat.le_refl _) (by omega) hj⟩
      · exact hF.word fun j hj => not_or.mpr ⟨haB.notIn hna hpre.bNw (Nat.le_refl _) (by omega) hj,
          notIn_below hpre.bNw (by omega) (by omega) hj⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 * q + j := ⟨i - 8 * q, by omega⟩
      exact vwords hpre hH hm' (by omega)

omit [Host] in
theorem wV_keep : (wV.S0.reg .rdi = some (.reg .rdi) ∧ wV.S0.reg .rsi = some (.reg .rsi) ∧
    wV.S0.reg .rdx = some (.reg .rdx) ∧ wV.S0.reg .rcx = some (.reg .rcx) ∧ wV.S0.reg .rax = some (.reg .rax) ∧
    wV.S0.reg .r8 = some (.reg .r8) ∧ wV.S0.reg .rsp = some (.reg .rsp) ∧ wV.S0.vreg .mm0 = some v0S ∧
    wV.S0.vreg .mm1 = some tw ∧ wV.S0.vreg .mm2 = some gT ∧ csOk wV.S0 = true ∧
    wV.S0.reg .r9 = some (.bin .add .W64 (.lit 64) (.reg .r9))) := by
  have h := wV_ok
  simp only [vKeep, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hcx⟩, hax⟩, h8⟩, hsp⟩, hv0⟩, hv1⟩, hv2⟩, hcs⟩, -⟩, -⟩, h9⟩ := h
  exact ⟨hdi, hsi, hdx, hcx, hax, h8, hsp, hv0, hv1, hv2, hcs, h9⟩

/-- **A block**: eight pairs of words; the next block, or past the blocks. -/
theorem vturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : Nat} (st : MachineState)
    (hH : VH k m q st) : Eventually (step1 Host.exe) (fun st' => VH k m (q + 1) st' ∨ AtT k m st') st := by
  have hlt := hH.lt
  have hnb : 64 * nbOf m < 2 ^ 64 := by have := hpre.nTlt; unfold nbOf; omega
  obtain ⟨hdi, hsi, hdx, hcx, hax, h8, hsp, hv0, hv1, hv2, hcs, h9⟩ := wV_keep
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.lit 64) (.reg .r9)))).eval
      (EV m st.data q) = c → (c = true ↔ q + 1 ≠ nbOf m) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, show (EV m st.data q).regs .r8 = _ from hH.r8, show (EV m st.data q).regs .r9 = _ from hH.r9,
      ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'
      exact h (by rw [← h', show 64 + 64 * q = 64 * (q + 1) by omega])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  refine walk_then hp wV (vwf hpre hlt hH.kept) (by walk_ret) hH.pc (vmatch hH)
    ⟨fun st' ⟨hm', hc, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hfr, hdone⟩ := vnext hpre hH hm'
    refine ⟨hpc, by omega, (hm'.regs .rdi _ hdi).trans hH.rdi, (hm'.regs .rsi _ hsi).trans hH.rsi,
      (hm'.regs .rdx _ hdx).trans hH.rdx, (hm'.regs .rcx _ hcx).trans hH.rcx, (hm'.regs .rax _ hax).trans hH.rax,
      (hm'.regs .r8 _ h8).trans hH.r8, ?_, (hm'.regs .rsp _ hsp).trans hH.rsp,
      (hm'.vregs .mm0 _ hv0).trans (eval_v0S (E := EV m st.data q) (t := tOf m) rfl),
      (hm'.vregs .mm1 _ hv1).trans (eval_tw (E := EV m st.data q) (t := tOf m) rfl),
      (hm'.vregs .mm2 _ hv2).trans (eval_gT (EV m st.data q)), fun r hr => (hm'.calleeSaved hcs r hr).trans (hH.cs r hr),
      hm'.df.trans hH.df, hfr, hdone, hH.kept.trans (hm'.kept (vwf hpre hlt hH.kept))⟩
    rw [hm'.regs .r9 _ h9]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .r9) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.r9, ← BitVec.ofNat_add, show 64 + 64 * q = 64 * (q + 1) by omega]
  · have hn : q + 1 = nbOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hfr, hdone⟩ := vnext hpre hH hm'
    rw [hn] at hfr hdone
    exact ⟨hpc, (hm'.regs .rdi _ hdi).trans hH.rdi, (hm'.regs .rsi _ hsi).trans hH.rsi,
      (hm'.regs .rdx _ hdx).trans hH.rdx, (hm'.regs .rcx _ hcx).trans hH.rcx, (hm'.regs .rax _ hax).trans hH.rax,
      (hm'.regs .rsp _ hsp).trans hH.rsp, (hm'.vregs .mm0 _ hv0).trans (eval_v0S rfl),
      fun r hr => (hm'.calleeSaved hcs r hr).trans (hH.cs r hr), hm'.df.trans hH.df, hfr, hdone,
      hH.kept.trans (hm'.kept (vwf hpre hlt hH.kept))⟩

omit [Host] in
theorem wT_facts : wT.S0.reg .rsp = some (.ptr 0 16) ∧ csOk wT.S0 = true ∧ wT.S0.mem = [] ∧
    wT.S1.reg .rax = some nrS ∧ wT.S1.reg .rdx = some (.lit 0) ∧
    wT.S1.reg .rsi = some (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .and .W64 (.reg .rsi) (.lit mask)) (.lit 8))) ∧
    wT.S1.reg .rcx = some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .and .W64 (.reg .rcx) (.lit mask)) (.lit 8))) ∧
    wT.S1.reg .rsp = some (.ptr 0 0) ∧ kept5.all (fun q => wT.S1.reg q == some (.reg q)) = true ∧
    wT.S1.vreg .mm0 = some v0S ∧ loadSym wT.S1.mem 0 0 8 = .reg .rbx ∧ writesWithin wT.S1 [(0, 0, 8)] = true ∧
    wT.S1.regions = [16] := by
  have h := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

omit [Host] in
theorem kept5_sub : ∀ r ∈ kept5, calleeSaved r = true := by
  intro r hr
  simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
theorem kept5_cs (r : Reg64) (hr : calleeSaved r = true) : r = .rbx ∨ r ∈ kept5 := by
  cases r <;> simp_all [calleeSaved, kept5]

theorem nrS_eval {m : MachineData} {E : Env} (hsi : E.regs .rsi = m.regs.get64 .rsi)
    (hax : E.regs .rax = BitVec.ofNat 64 (nBOf m % 8)) : nrS.eval E = BitVec.ofNat 64 (nrOf m) := by
  have hT : rTS.eval E = BitVec.ofNat 64 (nTOf m % 8) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (E.regs .rsi)) (BitVec.ofNat 64 7) = _
    rw [hsi, and7]; rfl
  have hn : nrOf m = min (nTOf m % 8) (nBOf m % 8) := rfl
  have ha8 : nTOf m % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb8 : nBOf m % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [hn]
  generalize nTOf m % 8 = a at hT ha8 ⊢
  generalize nBOf m % 8 = b at hax hb8 ⊢
  show (if (SBool.cmp .ult .W64 rTS (.reg .rax)).eval E then rTS.eval E else E.regs .rax) = _
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hT, show (Sym.reg .rax).eval E = E.regs .rax from rfl, hax,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (by omega : b ≤ a)]

omit [Host] in
/-- A rest's start, as the binary computes it. -/
theorem rest_eval (x len : BitVec 64) (hl : len.toNat < 2 ^ 60) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 (BinOp.apply .and .W64 len (BitVec.ofNat 64 mask))
      (BitVec.ofNat 64 8)) = x + BitVec.ofNat 64 (8 * (8 * (len.toNat / 8))) := by
  rw [show mask = 1152921504606846968 from rfl, mask_and _ hl]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **Past the blocks**: the return when the rests are empty, else at their first pair. -/
theorem tentry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AtT k m st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ TH k m 0 st') st := by
  have hs := sizes m
  have hnb : 64 * nbOf m ≤ 8 * nTOf m ∧ 64 * nbOf m ≤ 8 * nBOf m := by unfold nbOf; omega
  let E := Env.ofMachine st.data [(Fk m, 16)] (fun _ => tOf m) 0
  have hk : Mapped st.data.dmem (Fk m) 16 := hpre.kMap.of_kept hA.kept
  have hwf : E.WF := Env.wf_of ⟨⟨hk, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have h0 : Match E (init [16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans ((fk_add m).symm.trans (eval_ptr rfl 8).symm), trivial⟩
      trivial trivial trivial
  have hm : Match E ST st.data := h0.withVReg .mm0 (v := v0S) (hA.v0.trans (eval_v0S (E := E) (t := tOf m) rfl).symm)
  obtain ⟨hsp0, hcs0, hm0, hax1, hdx1, hsi1, hcx1, hsp1, hk51, hv01, hbx1, hww1, hr1⟩ := wT_facts
  have hnr := nrS_eval (m := m) (E := E) hA.rsi hA.rax
  have hret : word st.data.dmem (Fk m + BitVec.ofNat 64 8) = word m.dmem (rspOf m) := by
    rw [hA.frame.word fun i hi => not_or.mpr ⟨hpre.tk.notIn hpre.tNw hpre.kNw hnb.1 (by decide) hi,
      hpre.bk.notIn hpre.bNw hpre.kNw hnb.2 (by decide) hi⟩, fk_add]
  have hz : ∀ c : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 nrS nrS) (.lit 0)).eval E = c → (c = true ↔ nrOf m = 0) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, hnr] at hc
    rw [← hc, beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nrOf; omega)] at this
      exact this
    · intro h; rw [h]
  refine walk_then hp wT hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · -- No rests: the return.
    have h0 := (hz _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    have hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 8 8).eval E) := hpc
    have hpcR : st'.pc = retOf m := by
      rw [hpc', show (Sym.load 0 8 8).eval E = E.load 0 8 8 from rfl, load_eq (r := 0) rfl hk (by decide), hret]
      rfl
    refine ⟨hpcR, ?_, ⟨hd ▸ hA.done, fun j hj => absurd hj (by omega), ?_,
      fun r hr => (hm'.calleeSaved hcs0 r hr).trans (hA.cs r hr), hd ▸ hA.kept, hm'.df.trans hA.df⟩⟩
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := E) (r := 0) (sz := 16) rfl 16).trans ?_
      rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hd]
      exact hA.frame.mono fun p h => h.elim (fun h => .inl (h.mono hnb.1)) fun h => .inr (.inl (h.mono hnb.2))
  · -- The first pair of the rests.
    have h0 : nrOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (Fk m) 8) := by
      have h := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 16) (lo := 0) (hi := 8) rfl (hpre.kNw.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hkT : ∀ i, 8 * i + 8 ≤ 8 * nTOf m → word st'.data.dmem (TOf m + BitVec.ofNat 64 (8 * i)) =
        word st.data.dmem (TOf m + BitVec.ofNat 64 (8 * i)) := fun i hi =>
      hf.word fun j hj => (hpre.tk.symm.notIn hpre.kNw hpre.tNw (by decide) hi hj)
    have hkB : ∀ i, 8 * i + 8 ≤ 8 * nBOf m → word st'.data.dmem (BOf m + BitVec.ofNat 64 (8 * i)) =
        word st.data.dmem (BOf m + BitVec.ofNat 64 (8 * i)) := fun i hi =>
      hf.word fun j hj => (hpre.bk.symm.notIn hpre.kNw hpre.bNw (by decide) hi hj)
    have hw0 := hm'.word hwf (r := 0) (sz := 16) (by rw [hr1]; rfl) rfl (o := 0) (by decide)
    rw [BitVec.add_zero, hbx1] at hw0
    refine ⟨hpc, by omega, (hm'.regs .rax _ hax1).trans hnr, (hm'.regs .rdx _ hdx1).trans rfl, ?_, ?_,
      (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hw0.trans (hA.cs .rbx rfl),
      (hf.word fun j hj => notIn_self hpre.kNw (by decide) (by decide) hj).trans hret,
      (hm'.vregs .mm0 _ hv01).trans (eval_v0S (E := E) (t := tOf m) rfl),
      fun r hr => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk51 r hr))).trans (hA.cs r (kept5_sub r hr)),
      hm'.df.trans hA.df, ?_, fun i hi => ?_, fun j hj => absurd hj (by omega), hA.kept.trans (hm'.kept hwf)⟩
    · rw [hm'.regs .rsi _ hsi1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (BinOp.apply .and .W64
        (st.data.regs.get64 .rsi) (BitVec.ofNat 64 mask)) (BitVec.ofNat 64 8)) = _
      rw [hA.rdi, hA.rsi, rest_eval _ _ hpre.nTlt]
      rfl
    · rw [hm'.regs .rcx _ hcx1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BinOp.apply .mul .W64 (BinOp.apply .and .W64
        (st.data.regs.get64 .rcx) (BitVec.ofNat 64 mask)) (BitVec.ofNat 64 8)) = _
      rw [hA.rdx, hA.rcx, rest_eval _ _ hpre.nBlt]
      rfl
    · refine (hA.frame.trans hf).mono fun p h => ?_
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr h)))
    · obtain ⟨h1, h2⟩ := hA.done i hi
      exact ⟨(hkT i (by omega)).trans h1, (hkB i (by omega)).trans h2⟩

/-- A rest pair's environment: the stack, `top`'s and `bot`'s words of pair `j`. -/
abbrev ER (m d : MachineData) (j : Nat) : Env :=
  Env.ofMachine d [(Fk m, 16), (TOf m + BitVec.ofNat 64 (8 * (oTOf m + j)), 8),
    (BOf m + BitVec.ofNat 64 (8 * (oBOf m + j)), 8)] (fun _ => tOf m) 0

omit [Host] in
theorem tj {m : MachineData} {j : Nat} (hj : j < nrOf m) :
    8 * (oTOf m + j) + 8 ≤ 8 * nTOf m ∧ 8 * (oBOf m + j) + 8 ≤ 8 * nBOf m := by
  have := sizes m; omega

theorem twf {m d : MachineData} (hpre : Pre m) {j : Nat} (hj : j < nrOf m) (hk : Kept m.dmem d.dmem) :
    (ER m d j).WF := by
  have h := tj hj
  have a1 : Apart (Fk m) 16 (TOf m + BitVec.ofNat 64 (8 * (oTOf m + j))) 8 :=
    hpre.tk.symm.part hpre.kNw hpre.tNw h.1 (by decide) (by decide)
  have a2 : Apart (Fk m) 16 (BOf m + BitVec.ofNat 64 (8 * (oBOf m + j))) 8 :=
    hpre.bk.symm.part hpre.kNw hpre.bNw h.2 (by decide) (by decide)
  have a3 : Apart (TOf m + BitVec.ofNat 64 (8 * (oTOf m + j))) 8 (BOf m + BitVec.ofNat 64 (8 * (oBOf m + j))) 8 :=
    hpre.tb.shift hpre.tNw hpre.bNw h.1 h.2 (by decide) (by decide)
  exact Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨(hpre.tMap.shift (o := 8 * (oTOf m + j)) (n' := 8) h.1).of_kept hk,
    hpre.tNw.shift (o := 8 * (oTOf m + j)) (n' := 8) h.1 (by decide)⟩,
    ⟨(hpre.bMap.shift (o := 8 * (oBOf m + j)) (n' := 8) h.2).of_kept hk,
    hpre.bNw.shift (o := 8 * (oBOf m + j)) (n' := 8) h.2 (by decide)⟩, trivial⟩ (by simp [a1, a2, a3])

theorem tmatch {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : TH k m j st) :
    Match (ER m st.data j) SR st.data := by
  have h := tj hH.lt
  have hT := hpre.tNw; have hB := hpre.bNw
  unfold NoWrap at hT hB
  have h0 : Match (ER m st.data j) (init [16, 8, 8] [(.rsp, .ptr 0 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  have ha : tS.eval (ER m st.data j) = (ER m st.data j).base 1 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := TOf m + BitVec.ofNat 64 (8 * (oTOf m + j))) (n := 8) rfl, hH.rsi, hH.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  have hb : bS.eval (ER m st.data j) = (ER m st.data j).base 2 + BitVec.ofInt 64 0 := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx)
      (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := BOf m + BitVec.ofNat 64 (8 * (oBOf m + j))) (n := 8) rfl, hH.rcx, hH.rdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega
  have h1 : Match (ER m st.data j) ((init [16, 8, 8] [(.rsp, .ptr 0 0)]).withAlias tS 1 0) st.data := h0.withAlias ha
  have h2 : Match (ER m st.data j) (((init [16, 8, 8] [(.rsp, .ptr 0 0)]).withAlias tS 1 0).withAlias bS 2 0) st.data :=
    h1.withAlias hb
  exact h2.withVReg .mm0 (v := v0S) (hH.v0.trans (eval_v0S (E := ER m st.data j) (t := tOf m) rfl).symm)

/-- Pair `j`'s words, still the initial ones. -/
theorem tinit {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : TH k m j st) :
    (ER m st.data j).load 1 0 8 = tW m.dmem m (oTOf m + j) ∧
      (ER m st.data j).load 2 0 8 = bW m.dmem m (oBOf m + j) := by
  have h := tj hH.lt
  have hs := sizes m
  refine ⟨?_, ?_⟩
  · rw [load_eq (r := 1) rfl ((hpre.tMap.shift (o := 8 * (oTOf m + j)) (n' := 8) h.1).of_kept hH.kept) (by decide),
      BitVec.add_zero]
    exact hH.frame.word fun i hi => by
      refine not_or.mpr ⟨notIn_self hpre.tNw (by omega) h.1 hi, not_or.mpr ⟨hpre.tb.symm.notIn hpre.bNw hpre.tNw
        (by omega) h.1 hi, not_or.mpr ⟨?_, not_or.mpr ⟨fun hin => ?_, hpre.tk.symm.notIn hpre.kNw hpre.tNw (by decide)
        h.1 hi⟩⟩⟩⟩
      · exact notIn_above hpre.tNw (by omega) h.1 hi
      · exact hpre.tb.symm.notIn hpre.bNw hpre.tNw (Nat.le_refl _) h.1 hi (inRange_part hpre.bNw hin (by omega))
  · rw [load_eq (r := 2) rfl ((hpre.bMap.shift (o := 8 * (oBOf m + j)) (n' := 8) h.2).of_kept hH.kept) (by decide),
      BitVec.add_zero]
    exact hH.frame.word fun i hi => by
      refine not_or.mpr ⟨hpre.tb.notIn hpre.tNw hpre.bNw (by omega) h.2 hi, not_or.mpr ⟨notIn_self hpre.bNw
        (by omega) h.2 hi, not_or.mpr ⟨fun hin => ?_, not_or.mpr ⟨?_, hpre.bk.symm.notIn hpre.kNw hpre.bNw (by decide)
        h.2 hi⟩⟩⟩⟩
      · exact hpre.tb.notIn hpre.tNw hpre.bNw (Nat.le_refl _) h.2 hi (inRange_part hpre.tNw hin (by omega))
      · exact notIn_above hpre.bNw (by omega) h.2 hi

omit [Host] in
theorem wR_st0 : rStores wR.S0 = true := by decide +kernel
omit [Host] in
theorem wR_st1 : rStores wR.S1 = true := by decide +kernel

omit [Host] in
theorem rStores_facts {S : SState} (h : rStores S = true) :
    loadSym S.mem 1 0 8 = uT (.load 1 0 8) (.load 2 0 8) ∧
    loadSym S.mem 2 0 8 = .bin .xor .W64 (.load 2 0 8) (uT (.load 1 0 8) (.load 2 0 8)) ∧
    writesWithin S [(1, 0, 8), (2, 0, 8)] = true ∧ S.regions = [16, 8, 8] ∧
    kept5.all (fun q => S.reg q == some (.reg q)) = true := by
  simp only [rStores, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- A rest pair's effect: its words, and nothing else. -/
theorem tstep {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st' : MachineState} (hH : TH k m j st)
    {S : SState} (hS : rStores S = true) (hm' : Match (ER m st.data j) S st'.data) :
    tW st'.data.dmem m (oTOf m + j) = fwdU (tW m.dmem m (oTOf m + j)) (bW m.dmem m (oBOf m + j)) (tOf m) ∧
    bW st'.data.dmem m (oBOf m + j) = fwdV (tW m.dmem m (oTOf m + j)) (bW m.dmem m (oBOf m + j)) (tOf m) ∧
    SameOutside st.data.dmem st'.data.dmem (fun p => InRange (TOf m + BitVec.ofNat 64 (8 * (oTOf m + j))) 8 p ∨
      InRange (BOf m + BitVec.ofNat 64 (8 * (oBOf m + j))) 8 p) := by
  have h := tj hH.lt
  have hwf := twf hpre hH.lt hH.kept
  obtain ⟨h1, h2, hww, hr, -⟩ := rStores_facts hS
  obtain ⟨hT0, hB0⟩ := tinit hpre hH
  have hw1 := hm'.word hwf (r := 1) (sz := 8) (by rw [hr]; rfl) rfl (o := 0) (by decide)
  have hw2 := hm'.word hwf (r := 2) (sz := 8) (by rw [hr]; rfl) rfl (o := 0) (by decide)
  rw [BitVec.add_zero] at hw1 hw2
  have hna : NoWrap (TOf m + BitVec.ofNat 64 (8 * (oTOf m + j))) 8 :=
    hpre.tNw.shift (o := 8 * (oTOf m + j)) (n' := 8) h.1 (by decide)
  have hnb : NoWrap (BOf m + BitVec.ofNat 64 (8 * (oBOf m + j))) 8 :=
    hpre.bNw.shift (o := 8 * (oBOf m + j)) (n' := 8) h.2 (by decide)
  refine ⟨hw1.trans ?_, hw2.trans ?_, (hm'.sameOutside_within hwf hww).mono fun p ⟨w, hw, b', sz', hbq, i1, i2⟩ => ?_⟩
  · rw [h1, uT_eval, show (Sym.load 1 0 8).eval (ER m st.data j) = _ from hT0,
      show (Sym.load 2 0 8).eval (ER m st.data j) = _ from hB0]
    rfl
  · rw [h2]
    show BinOp.apply .xor .W64 ((Sym.load 2 0 8).eval (ER m st.data j)) ((uT (.load 1 0 8) (.load 2 0 8)).eval
      (ER m st.data j)) = _
    rw [uT_eval, show (Sym.load 1 0 8).eval (ER m st.data j) = _ from hT0,
      show (Sym.load 2 0 8).eval (ER m st.data j) = _ from hB0]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      simp only [ER, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hbq <;> obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at i1 i2
    · exact .inl ((inRange_iff hna).mpr ⟨by omega, by omega⟩)
    · exact .inr ((inRange_iff hnb).mpr ⟨by omega, by omega⟩)

/-- After pair `j`: the frame and the words done, for `j + 1` pairs. -/
theorem tnext {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st' : MachineState} (hH : TH k m j st)
    {S : SState} (hS : rStores S = true) (hm' : Match (ER m st.data j) S st'.data) :
    SameOutside m.dmem st'.data.dmem (fun p => InRange (TOf m) (64 * nbOf m) p ∨
      InRange (BOf m) (64 * nbOf m) p ∨ InRange (TOf m + BitVec.ofNat 64 (8 * oTOf m)) (8 * (j + 1)) p ∨
      InRange (BOf m + BitVec.ofNat 64 (8 * oBOf m)) (8 * (j + 1)) p ∨ InRange (Fk m) 8 p) ∧
    VDone m st'.data.dmem (8 * nbOf m) ∧ TDone m st'.data.dmem (j + 1) ∧
    word st'.data.dmem (Fk m) = word st.data.dmem (Fk m) ∧
    word st'.data.dmem (Fk m + BitVec.ofNat 64 8) = word st.data.dmem (Fk m + BitVec.ofNat 64 8) := by
  have h := tj hH.lt
  have hs := sizes m
  obtain ⟨hU, hV, hF⟩ := tstep hpre hH hS hm'
  have hnT : NoWrap (TOf m + BitVec.ofNat 64 (8 * oTOf m)) (8 * (j + 1)) :=
    hpre.tNw.shift (o := 8 * oTOf m) (n' := 8 * (j + 1)) (by omega) (by omega)
  have hnB : NoWrap (BOf m + BitVec.ofNat 64 (8 * oBOf m)) (8 * (j + 1)) :=
    hpre.bNw.shift (o := 8 * oBOf m) (n' := 8 * (j + 1)) (by omega) (by omega)
  -- Words outside the pair keep their bytes.
  have hkT : ∀ i, 8 * i + 8 ≤ 8 * (oTOf m + j) → word st'.data.dmem (TOf m + BitVec.ofNat 64 (8 * i)) =
      word st.data.dmem (TOf m + BitVec.ofNat 64 (8 * i)) := fun i hi =>
    hF.word fun i' hi' => not_or.mpr ⟨notIn_below hpre.tNw hi h.1 hi',
      (hpre.tb.part hpre.tNw hpre.bNw (o := 8 * (oBOf m + j)) (m := 8) h.2 (by omega) (by decide)).symm.notIn
        (hpre.bNw.shift (o := 8 * (oBOf m + j)) (n' := 8) h.2 (by decide)) hpre.tNw (Nat.le_refl _) (by omega) hi'⟩
  have hkB : ∀ i, 8 * i + 8 ≤ 8 * (oBOf m + j) → word st'.data.dmem (BOf m + BitVec.ofNat 64 (8 * i)) =
      word st.data.dmem (BOf m + BitVec.ofNat 64 (8 * i)) := fun i hi =>
    hF.word fun i' hi' => not_or.mpr ⟨(hpre.tb.symm.part hpre.bNw hpre.tNw (o := 8 * (oTOf m + j)) (m := 8) h.1
        (by omega) (by decide)).symm.notIn (hpre.tNw.shift (o := 8 * (oTOf m + j)) (n' := 8) h.1 (by decide)) hpre.bNw
        (Nat.le_refl _) (by omega) hi', notIn_below hpre.bNw hi h.2 hi'⟩
  have aK : Apart (TOf m + BitVec.ofNat 64 (8 * (oTOf m + j))) 8 (Fk m) 16 :=
    (hpre.tk.symm.part hpre.kNw hpre.tNw (o := 8 * (oTOf m + j)) (m := 8) h.1 (by decide) (by decide)).symm
  have bK : Apart (BOf m + BitVec.ofNat 64 (8 * (oBOf m + j))) 8 (Fk m) 16 :=
    (hpre.bk.symm.part hpre.kNw hpre.bNw (o := 8 * (oBOf m + j)) (m := 8) h.2 (by decide) (by decide)).symm
  have hkK : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (Fk m + BitVec.ofNat 64 o) =
      word st.data.dmem (Fk m + BitVec.ofNat 64 o) := fun o ho =>
    hF.word fun i' hi' => not_or.mpr
      ⟨aK.notIn (hpre.tNw.shift (o := 8 * (oTOf m + j)) (n' := 8) h.1 (by decide)) hpre.kNw (Nat.le_refl _) ho hi',
        bK.notIn (hpre.bNw.shift (o := 8 * (oBOf m + j)) (n' := 8) h.2 (by decide)) hpre.kNw (Nat.le_refl _) ho hi'⟩
  refine ⟨(hH.frame.trans hF).mono fun p hp => ?_, fun i hi => ?_, fun j' hj' => ?_, ?_, hkK 8 (by decide)⟩
  · rcases hp with (hp | hp | hp | hp | hp) | (hp | hp)
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl (hp.mono (by omega))))
    · exact .inr (.inr (.inr (.inl (hp.mono (by omega)))))
    · exact .inr (.inr (.inr (.inr hp)))
    · rw [show 8 * (oTOf m + j) = 8 * oTOf m + 8 * j by omega, ← addr8] at hp
      exact .inr (.inr (.inl (hp.widen (by omega) hnT (by decide))))
    · rw [show 8 * (oBOf m + j) = 8 * oBOf m + 8 * j by omega, ← addr8] at hp
      exact .inr (.inr (.inr (.inl (hp.widen (by omega) hnB (by decide)))))
  · obtain ⟨h1, h2⟩ := hH.vdone i hi
    exact ⟨(hkT i (by omega)).trans h1, (hkB i (by omega)).trans h2⟩
  · by_cases hjj : j' < j
    · obtain ⟨h1, h2⟩ := hH.tdone j' hjj
      exact ⟨(hkT (oTOf m + j') (by omega)).trans h1, (hkB (oBOf m + j') (by omega)).trans h2⟩
    · obtain rfl : j' = j := by omega
      exact ⟨hU, hV⟩
  · have := hkK 0 (by decide)
    rwa [BitVec.add_zero] at this

omit [Host] in
theorem wR_regs : wR.S0.reg .rax = some (.reg .rax) ∧ wR.S0.reg .rcx = some (.reg .rcx) ∧
    wR.S0.reg .rsi = some (.reg .rsi) ∧ wR.S0.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧
    wR.S0.reg .rsp = some (.ptr 0 0) ∧ wR.S0.vreg .mm0 = some v0S ∧ wR.S1.reg .rsp = some (.ptr 0 16) ∧
    wR.S1.reg .rbx = some (.load 0 0 8) := by
  have h := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **A pair of the rests**: the next pair, or the return. -/
theorem tturn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState)
    (hH : TH k m j st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ TH k m (j + 1) st') st := by
  have hlt := hH.lt
  have hs := sizes m
  have hwf := twf hpre hlt hH.kept
  obtain ⟨hax, hcx, hsi, hdx, hsp0, hv0, hsp1, hbx1⟩ := wR_regs
  have hnr : nrOf m < 2 ^ 64 := by unfold nrOf; omega
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.reg .rdx) (.lit 1)))).eval
      (ER m st.data j) = c → (c = true ↔ j + 1 ≠ nrOf m) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, show (ER m st.data j).regs .rax = _ from hH.rax, show (ER m st.data j).regs .rdx = _ from hH.rdx,
      ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'
      exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  refine walk_then hp wR hwf (by walk_ret) hH.pc (tmatch hpre hH)
    ⟨fun st' ⟨hm', hc, hpc⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc⟩ => .done _ (.inl ?_), trivial⟩
  · have hn := (hcond _ hc.1).mp rfl
    obtain ⟨hfr, hvd, htd, hk0, hk8⟩ := tnext hpre hH wR_st0 hm'
    have hk5 := (rStores_facts wR_st0).2.2.2.2
    refine ⟨hpc, by omega, (hm'.regs .rax _ hax).trans hH.rax, ?_, (hm'.regs .rsi _ hsi).trans hH.rsi,
      (hm'.regs .rcx _ hcx).trans hH.rcx, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      hk0.trans hH.sbx, hk8.trans hH.ret, (hm'.vregs .mm0 _ hv0).trans (eval_v0S (E := ER m st.data j) (t := tOf m) rfl),
      fun r hr => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr))).trans (hH.cs r hr),
      hm'.df.trans hH.df, hfr, hvd, htd, hH.kept.trans (hm'.kept hwf)⟩
    rw [hm'.regs .rdx _ hdx]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hH.rdx, ← BitVec.ofNat_add]
  · have hn : j + 1 = nrOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hfr, hvd, htd, hk0, -⟩ := tnext hpre hH wR_st1 hm'
    have hk5 := (rStores_facts wR_st1).2.2.2.2
    have hkM : Mapped st.data.dmem (Fk m) 16 := hpre.kMap.of_kept hH.kept
    have hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 8 8).eval (ER m st.data j)) := hpc
    have hpcR : st'.pc = retOf m := by
      rw [hpc', show (Sym.load 0 8 8).eval (ER m st.data j) = (ER m st.data j).load 0 8 8 from rfl,
        load_eq (r := 0) rfl hkM (by decide), hH.ret]
      rfl
    refine ⟨hpcR, ?_, hvd, hn ▸ htd, ?_, fun r hr => ?_, hH.kept.trans (hm'.kept hwf), hm'.df.trans hH.df⟩
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp1]
      refine (eval_ptr (env := ER m st.data j) (r := 0) (sz := 16) rfl 16).trans ?_
      rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
    · refine hfr.mono fun p hp => ?_
      rcases hp with hp | hp | hp | hp | hp
      · exact .inl (hp.mono (by omega))
      · exact .inr (.inl (hp.mono (by omega)))
      · exact .inl (inRange_part hpre.tNw hp (by omega))
      · exact .inr (.inl (inRange_part hpre.bNw hp (by omega)))
      · exact .inr (.inr hp)
    · rcases kept5_cs r hr with rfl | hmem
      · rw [hm'.regs .rbx _ hbx1]
        show (ER m st.data j).load 0 0 8 = _
        rw [load_eq (r := 0) rfl hkM (by decide), BitVec.add_zero]
        exact hH.sbx
      · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hmem))).trans (hH.cs r hmem)

/-- **The contract**: placed anywhere, `butterfly` applies `forward` to every pair of the blocks and of the rests. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have rest : ∀ st, AtT k m st → Eventually (step1 Host.exe) (Ret m) st := fun st hA =>
    Eventually.bind (tentry hp hpre st hA) fun st' h' => h'.elim (fun r => .done _ r) fun hT =>
      Sym.loop (Q := Ret m) (fun n st => ∃ j, n = nrOf m - j ∧ TH k m j st)
        (fun _ st ⟨j, hn, hH⟩ => Eventually.mono (tturn hp hpre st hH) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨nrOf m - (j + 1), by have := hH.lt; omega, j + 1, rfl, hH'⟩)
        ⟨0, rfl, hT⟩
  exact Eventually.bind (entry hp hpre) fun st h => h.elim (rest st) fun hV =>
    Eventually.bind (Sym.loop (Q := AtT k m) (fun n st => ∃ q, n = nbOf m - q ∧ VH k m q st)
      (fun _ st ⟨q, hn, hH⟩ => Eventually.mono (vturn hp hpre st hH) fun st' h =>
        h.elim (fun hH' => .inr ⟨nbOf m - (q + 1), by have := hH.lt; omega, q + 1, rfl, hH'⟩) .inl)
      ⟨0, rfl, hV⟩) rest

end

end

end X86.Pilot.NttButterfly
