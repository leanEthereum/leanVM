module

public import X86.Pilot.XmulXAt
public import X86.Pilot.VecLanes
public import X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: its vectors

The broadcast weight (`spW`, the halves alternating), and a product's eight-word step (`prodV`): `VPCLMULQDQ` of the
two columns' words, each lane reduced with `G_SPILL`'s byte lookup, lane `k` the `F64` product of the columns' words
`k` (`prod_lane`).
-/

namespace X86.Pilot.LeavesVec

open X86.Sym X86.Pilot.VecLanes X86.Pilot.LeavesWalks
open X86.Pilot.XmulXAt (mulF64)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- The broadcast weight's word `k`: `(a, b)` in each 128-bit lane. -/
def spU (a b : Sym) : VSym := .bin (.unpack 64 false) .W128 (.lanes4 a (.lit 0) (.lit 0) (.lit 0)) (.lanes4 b (.lit 0)
  (.lit 0) (.lit 0))
def spW (a b : Sym) (k : Nat) : Sym := .vlane (.un .low .W256 (.bin (.insert128 1) .W256 (spU a b) (spU a b))) k

theorem spW_eval [Labels] (E : Env) (a b : Sym) {k : Nat} (hk : k < 4) :
    (spW a b k).eval E = if k % 2 = 0 then a.eval E else b.eval E := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [spW, spU, Sym.eval, VSym.eval, VUn.apply, VBin.apply, BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp
  all_goals simp (disch := decide) only [BitVec.extractLsb'_extractLsb', lane_vlow, lane_vext]
  all_goals lane_simp

def P0 (a b : VSym) : VSym := .bin (.clmul 0) .W256 a b
def P1 (a b : VSym) : VSym := .bin (.clmul 17) .W256 a b
def hiV (a b : VSym) : VSym := .bin (.unpack 64 true) .W256 (P0 a b) (P1 a b)
def loV (a b : VSym) : VSym := .bin (.unpack 64 false) .W256 (P0 a b) (P1 a b)
def zV (a b : VSym) : VSym := .bin .xor .W256 (.bin .addq .W256 (hiV a b) (hiV a b)) (hiV a b)
def gT : VSym := .un .broadcast128 .W256 (.lanes4 (.lit VecLanes.G0) (.lit VecLanes.G1) (.lit 0) (.lit 0))
def gV (a b : VSym) : VSym := .bin .shuffleBytes .W256 gT (.un (.shrq 60) .W256 (hiV a b))
/-- The product step: `a * b` lane by lane, reduced. -/
def prodV (a b : VSym) : VSym :=
  .bin .xor .W256 (.bin .xor .W256 (.bin .xor .W256 (loV a b) (gV a b)) (.un (.shlq 3) .W256 (zV a b))) (zV a b)

section
variable [Labels] (env : Env)

theorem hi_lane (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((hiV (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      (BitVec.clmul (([a0, a1, a2, a3].getD k (.lit 0)).eval env)
        (([b0, b1, b2, b3].getD k (.lit 0)).eval env)).extractLsb' 64 64 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [hiV, P0, P1, VSym.eval, VBin.apply, List.getD_cons_zero, List.getD_cons_succ]
  all_goals lane_simp
  all_goals rfl

theorem lo_lane (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((loV (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      (BitVec.clmul (([a0, a1, a2, a3].getD k (.lit 0)).eval env)
        (([b0, b1, b2, b3].getD k (.lit 0)).eval env)).extractLsb' 0 64 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [loV, P0, P1, VSym.eval, VBin.apply, List.getD_cons_zero, List.getD_cons_succ]
  all_goals lane_simp
  all_goals rfl

theorem gV_lane (a b : VSym) {k : Nat} (hk : k < 4) :
    ((gV a b).eval env).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB (((hiV a b).eval env).extractLsb' (64 * k) 64 >>> 60).toNat) := by
  simp only [gV, VSym.eval, VBin.apply, VUn.apply, lane_vext, vlow_vext]
  have hg : gT.eval env = (BitVec.ofNat 64 VecLanes.G1 ++ BitVec.ofNat 64 VecLanes.G0 ++
      (BitVec.ofNat 64 VecLanes.G1 ++ BitVec.ofNat 64 VecLanes.G0)).zeroExtend 512 := bc_ok
  rw [hg, shuf_lane _ _ gT_bytes hk, lane_vlow _ _ _ (w256 hk)]

theorem prod_lane (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((prodV (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      mulF64 (([a0, a1, a2, a3].getD k (.lit 0)).eval env) (([b0, b1, b2, b3].getD k (.lit 0)).eval env) := by
  have hz : ((zV (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      ((BitVec.clmul (([a0, a1, a2, a3].getD k (.lit 0)).eval env)
        (([b0, b1, b2, b3].getD k (.lit 0)).eval env)).extractLsb' 64 64 +
      (BitVec.clmul (([a0, a1, a2, a3].getD k (.lit 0)).eval env)
        (([b0, b1, b2, b3].getD k (.lit 0)).eval env)).extractLsb' 64 64) ^^^
      (BitVec.clmul (([a0, a1, a2, a3].getD k (.lit 0)).eval env)
        (([b0, b1, b2, b3].getD k (.lit 0)).eval env)).extractLsb' 64 64 := by
    rw [zV, xor_lane _ _ _ hk, add_lane _ _ hk, hi_lane _ _ _ _ _ _ _ _ _ hk]
  have hg := gV_lane env (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3) hk
  rw [hi_lane _ _ _ _ _ _ _ _ _ hk] at hg
  unfold mulF64
  rw [red_vec, prodV, xor_lane _ _ _ hk, xor_lane _ _ _ hk, xor_lane _ _ _ hk, lo_lane _ _ _ _ _ _ _ _ _ hk,
    shl_lane _ _ hk, hg, hz]
  ac_rfl

end

end

end X86.Pilot.LeavesVec
