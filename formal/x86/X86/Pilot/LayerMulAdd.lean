module

public import X86.Pilot.MulUnreduced
public import X86.Code.F.Layer_mul_add
public meta import X86.Code.F.Layer_mul_add
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `keccak_gkr::layer::mul_add`, a polynomial product accumulated

`mul_add(acc, a, b)` (`crates/stable_prover/keccak_gkr/src/layer.rs`): `acc[i + t] += a[i] * b[t]` over every `i`
of `a` and every `t` of `b` with `i + t` in `acc`, elements `F128` (`[c0, c1]`, 16 bytes). Each product is the
y-folded Karatsuba of `MulUnreduced` (`karD0`, `karD1`) on XMM, its coefficients reduced by `gf2_64::reduce`
(`ReduceMap.red64`, by `VecLanes.red_vec` through a 128-bit `G_SPILL` lookup). Both loops test at their ends, so the
callers' bounds are a precondition: `a` and `b` not empty, `acc` at least as long as `a`. The outer loop's head, the
inner loop's head and the turn are three walks; the stored words are decided equal to a template evaluated once.
-/

namespace X86.Pilot.LayerMulAdd

open X86.Sym X86.Code.F.Layer_mul_add
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

def tL : Label := ".LCPI130_0"

/-! ## The product's template -/

/-- `a`'s element in XMM1 (variables 0 and 1), `a0 + a1` below `a1` in XMM2. -/
def aV : VSym := .lanes4 (.var 0) (.var 1) (.lit 0) (.lit 0)
def a2V : VSym := .bin .xor .W128 aV (.lanes4 (.var 1) (.lit 0) (.lit 0) (.lit 0))
/-- `G_SPILL` in XMM0. -/
def tV : VSym := .lanes4 (.lit G0) (.lit G1) (.lit 0) (.lit 0)
/-- `b`'s element (region 1). -/
def bV : VSym := .lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0)
def b2V : VSym := .bin .xor .W128 bV (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))
def p0 : VSym := .bin (.clmul 0) .W128 aV bV
def p1 : VSym := .bin (.clmul 17) .W128 aV bV
def p01 : VSym := .bin (.clmul 0) .W128 a2V b2V
def d0 : VSym := .bin .xor .W128 p1 p0
def xp1 : VSym := .bin .or .W128 (.bin .addq .W128 p1 p1) (.un (.shlBytes 8) .W128 (.un (.shrq 63) .W128 p1))
def d1 : VSym := .bin .xor .W128 (.bin .xor .W128 p01 d0) xp1
def loV : VSym := .bin (.unpack 64 false) .W128 d0 d1
def hiV : VSym := .bin (.unpack 64 true) .W128 d0 d1
def zV : VSym := .bin .xor .W128 (.bin .addq .W128 hiV hiV) hiV
/-- The reduced product `[c0, c1]`. -/
def RV : VSym := .bin .xor .W128 (.bin .xor .W128 (.bin .xor .W128 loV
  (.bin .shuffleBytes .W128 tV (.un (.shrq 60) .W128 hiV))) (.un (.shlq 3) .W128 zV)) zV

/-- Coefficient `k` of the product of `[a0, a1]` and `[b0, b1]`: `reduce` of `karD_k`. -/
def mulE (a0 a1 b0 b1 : BitVec 64) (k : Nat) : BitVec 64 :=
  red64 ((kar k a0 a1 b0 b1).extractLsb' 0 64) ((kar k a0 a1 b0 b1).extractLsb' 64 64)

/-! ## Lanes of 128-bit vectors -/

theorem w128 {k : Nat} (hk : k < 2) : 64 * k + 64 ≤ AvxWidth.W128.bits := by simp [AvxWidth.bits]; omega

/-- A byte of `G_SPILL` in XMM0. -/
theorem tbytes : ∀ i < 16, (vlow .W128 (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++
    (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512)).extractLsb' (8 * i) 8 =
      BitVec.ofNat 8 (gB (i % 16)) := by decide +kernel

/-- `VecLanes.shuf_lane` on 128 bits. -/
theorem shuf_lane128 (T H : BitVec 128) (hT : ∀ i < 16, T.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (gB (i % 16)))
    {k : Nat} (hk : k < 2) :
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

section
variable [Labels] (E : Env)

theorem xor128 (x y : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin .xor .W128 x y).eval E).extractLsb' (64 * k) 64 =
      (x.eval E).extractLsb' (64 * k) 64 ^^^ (y.eval E).extractLsb' (64 * k) 64 := by
  simp only [VSym.eval, VBin.apply, lane_vext, BitVec.extractLsb'_xor]
  rw [lane_vlow _ _ _ (w128 hk), lane_vlow _ _ _ (w128 hk)]

theorem shl128 (x : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.un (.shlq 3) .W128 x).eval E).extractLsb' (64 * k) 64 = (x.eval E).extractLsb' (64 * k) 64 <<< 3 := by
  simp only [VSym.eval, VUn.apply, lane_vext, BitVec.mapLanes]
  rw [BitVec.extractLsb'_ofLanes64_at _ _ (by omega) (by simp [AvxWidth.bits]; omega)]
  simp only [Nat.reduceLT, ↓reduceIte, BitVec.lane, show 64 * (64 * k / 64) = 64 * k by omega]
  rw [lane_vlow _ _ _ (w128 hk)]

theorem add128 (x : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin .addq .W128 x x).eval E).extractLsb' (64 * k) 64 =
      (x.eval E).extractLsb' (64 * k) 64 + (x.eval E).extractLsb' (64 * k) 64 := by
  simp only [VSym.eval, VBin.apply, lane_vext]
  rw [BitVec.extractLsb'_packedBinOp64_at _ _ _ _ (by omega) (by simp [AvxWidth.bits]; omega),
    lane_vlow _ _ _ (w128 hk)]

theorem tV_eval : tV.eval E = ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++
    (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512 := rfl

theorem shuf128 (X : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin .shuffleBytes .W128 tV (.un (.shrq 60) .W128 X)).eval E).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB ((X.eval E).extractLsb' (64 * k) 64 >>> 60).toNat) := by
  simp only [VSym.eval, VBin.apply, VUn.apply, lane_vext, vlow_vext]
  rw [tV_eval, shuf_lane128 _ _ tbytes hk, lane_vlow _ _ _ (w128 hk)]

theorem unlo128 (x y : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin (.unpack 64 false) .W128 x y).eval E).extractLsb' (64 * k) 64 =
      if k = 0 then (x.eval E).extractLsb' 0 64 else (y.eval E).extractLsb' 0 64 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [VSym.eval, VBin.apply]
  all_goals generalize x.eval E = X
  all_goals generalize y.eval E = Y
  all_goals lane_simp

theorem unhi128 (x y : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin (.unpack 64 true) .W128 x y).eval E).extractLsb' (64 * k) 64 =
      if k = 0 then (x.eval E).extractLsb' 64 64 else (y.eval E).extractLsb' 64 64 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [VSym.eval, VBin.apply]
  all_goals generalize x.eval E = X
  all_goals generalize y.eval E = Y
  all_goals lane_simp

/-- Lane `k` of the reduced product: `reduce` of the unpacked words. -/
theorem rv_red {k : Nat} (hk : k < 2) :
    (RV.eval E).extractLsb' (64 * k) 64 =
      red64 ((loV.eval E).extractLsb' (64 * k) 64) ((hiV.eval E).extractLsb' (64 * k) 64) := by
  rw [RV, xor128 _ _ _ hk, xor128 _ _ _ hk, xor128 _ _ _ hk, shl128 _ _ hk, shuf128 _ _ hk, zV, xor128 _ _ _ hk,
    add128 _ _ hk, red_vec]
  ac_rfl

/-- The unreduced coefficients' halves. -/
theorem d0_lane {q : Nat} (hq : q < 2) :
    (d0.eval E).extractLsb' (64 * q) 64 =
      (karD0 (E.vars 0) (E.vars 1) (E.load 1 0 8) (E.load 1 8 8)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d0, p0, p1, aV, bV, karD0, VSym.eval, VBin.apply, Sym.eval, BitVec.extractLsb'_xor]
  all_goals lane_simp
  all_goals ac_rfl

theorem d1_lane {q : Nat} (hq : q < 2) :
    (d1.eval E).extractLsb' (64 * q) 64 =
      (karD1 (E.vars 0) (E.vars 1) (E.load 1 0 8) (E.load 1 8 8)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d1, d0, xp1, p0, p1, p01, a2V, b2V, aV, bV, karD1, karD0, VSym.eval, VBin.apply, VUn.apply,
    Sym.eval, BitVec.extractLsb'_xor]
  all_goals lane_simp
  · rw [lo_shl1]; ac_rfl
  · rw [hi_shl1]; ac_rfl

/-- **A stored coefficient**: lane `k` of the template is the product's coefficient `k`. -/
theorem rv_lane {k : Nat} (hk : k < 2) :
    (RV.eval E).extractLsb' (64 * k) 64 = mulE (E.vars 0) (E.vars 1) (E.load 1 0 8) (E.load 1 8 8) k := by
  rw [rv_red _ hk, loV, hiV, unlo128 _ _ _ hk, unhi128 _ _ _ hk]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have e0 := d0_lane E (q := 0) (by decide)
    have e1 := d0_lane E (q := 1) (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [↓reduceIte, mulE, kar]
    rw [e0, e1]
  · have e0 := d1_lane E (q := 0) (by decide)
    have e1 := d1_lane E (q := 1) (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, mulE, kar]
    rw [e0, e1]

end

/-! ## The walks -/

/-- At the entry: the push and the return address (region 0), `G_SPILL` (region 1, 16-byte aligned, words known). -/
def SE : SState := ((init [16, 16] [(.rsp, .ptr 0 8)] [(tL, 1)]).withAlign 1 4).withKnownList
  [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩]
/-- At the outer head: the stack (region 0), `a`'s element (region 1). -/
def SO : SState := ((init [16, 16] [(.rsp, .ptr 0 0)]).withAlias (.reg .rdx) 1 0).setVReg .mm0 (some tV)
def bAddr : Sym := .bin .add .W64 (.reg .r8) (.reg .r10)
def cAddr : Sym := .bin .add .W64 (.reg .rdi) (.reg .r10)
/-- At the inner head: the stack (region 0), `b`'s element (1), `acc`'s element (2, 8 below RDI + R10). -/
def SI : SState := ((((init [16, 16, 16] [(.rsp, .ptr 0 0)]).withAlias bAddr 1 0).withAlias cAddr 2 8).setVReg .mm0
  (some tV)).setVReg .mm1 (some aV) |>.setVReg .mm2 (some a2V)

sym_walk wE := run code jumps [7] 0 SE
sym_walk wO := run code jumps [17] 7 SO
sym_walk wI := run code jumps [17, 7] 17 SI

def kept5 : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]
def minS : Sym := .ite (.cmp .ult .W64 (.reg .r9) (.reg .rsi)) (.reg .r9) (.reg .rsi)
def aLd : VSym := .lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0)
def a2Ld : VSym := .bin .xor .W128 aLd (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 0) &&
    wE.S0.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.reg .rcx) (.lit 4))) &&
    wE.S0.reg .rdi == some (.bin .add .W64 (.lit 8) (.reg .rdi)) && wE.S0.reg .rdx == some (.reg .rdx) &&
    wE.S0.reg .rsi == some (.reg .rsi) && wE.S0.reg .r8 == some (.reg .r8) && wE.S0.reg .r9 == some (.reg .r9) &&
    wE.S0.vreg .mm0 == some tV && kept5.all (fun q => wE.S0.reg q == some (.reg q)) &&
    loadSym wE.S0.mem 0 0 8 == .reg .rbx && writesWithin wE.S0 [(0, 0, 8)] && wE.S0.regions == [16, 16]) = true := by
  decide +kernel

theorem wO_ok : (wO.S0.reg .rax == some (.bin .shl .W64 minS (.lit 4)) && wO.S0.reg .r10 == some (.lit 0) &&
    wO.S0.reg .rdx == some (.reg .rdx) && wO.S0.reg .rsi == some (.reg .rsi) && wO.S0.reg .rdi == some (.reg .rdi) &&
    wO.S0.reg .rcx == some (.reg .rcx) && wO.S0.reg .r8 == some (.reg .r8) && wO.S0.reg .r9 == some (.reg .r9) &&
    wO.S0.reg .rsp == some (.ptr 0 0) && wO.S0.vreg .mm0 == some tV && wO.S0.vreg .mm1 == some aLd &&
    wO.S0.vreg .mm2 == some a2Ld && kept5.all (fun q => wO.S0.reg q == some (.reg q)) && wO.S0.mem == []) = true := by
  decide +kernel

/-- A turn's two stores: the element's words with the product's coefficients XORed in. -/
def iStores (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.vlane RV 0) &&
    loadSym S.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.vlane RV 1) &&
    writesWithin S [(2, 0, 16)] && S.regions == [16, 16, 16] && kept5.all (fun q => S.reg q == some (.reg q))

theorem wI_st0 : iStores wI.S0 = true := by decide +kernel
theorem wI_st1 : iStores wI.S1 = true := by decide +kernel
theorem wI_st2 : iStores wI.S2 = true := by decide +kernel

theorem wI_r0 : (wI.S0.reg .r10 == some (.bin .add .W64 (.lit 16) (.reg .r10)) && wI.S0.reg .rax == some (.reg .rax) &&
    wI.S0.reg .rdx == some (.reg .rdx) && wI.S0.reg .rsi == some (.reg .rsi) && wI.S0.reg .rdi == some (.reg .rdi) &&
    wI.S0.reg .rcx == some (.reg .rcx) && wI.S0.reg .r8 == some (.reg .r8) && wI.S0.reg .r9 == some (.reg .r9) &&
    wI.S0.reg .rsp == some (.ptr 0 0) && wI.S0.vreg .mm0 == some tV && wI.S0.vreg .mm1 == some aV &&
    wI.S0.vreg .mm2 == some a2V) = true := by decide +kernel

theorem wI_r1 : (wI.S1.reg .rdx == some (.bin .add .W64 (.lit 16) (.reg .rdx)) &&
    wI.S1.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    wI.S1.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) && wI.S1.reg .rcx == some (.reg .rcx) &&
    wI.S1.reg .r8 == some (.reg .r8) && wI.S1.reg .r9 == some (.reg .r9) && wI.S1.reg .rsp == some (.ptr 0 0) &&
    wI.S1.vreg .mm0 == some tV) = true := by decide +kernel

theorem wI_r2 : (wI.S2.reg .rsp == some (.ptr 0 16) && wI.S2.reg .rbx == some (.load 0 0 8)) = true := by
  decide +kernel

theorem kept5_cs : ∀ r ∈ kept5, calleeSaved r = true := by
  intro r hr
  simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## The contract -/

def AOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def nAOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def COf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def nCOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def BOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8
def nBOf (m : MachineData) : Nat := (m.regs.get64 .r9).toNat
/-- The push's slot, below the return address. -/
def Fk (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 8
/-- Word `h` of `a[i]`, of `b[t]`, of `acc[j]` in `d`. -/
def aW (m : MachineData) (i h : Nat) : BitVec 64 := word m.dmem (AOf m + BitVec.ofNat 64 (16 * i + 8 * h))
def bW (m : MachineData) (t h : Nat) : BitVec 64 := word m.dmem (BOf m + BitVec.ofNat 64 (16 * t + 8 * h))
def cW (d : DataMem) (m : MachineData) (j h : Nat) : BitVec 64 := word d (COf m + BitVec.ofNat 64 (16 * j + 8 * h))

/-- The `F128` product `[c0, c1]`. -/
def mulP (a0 a1 b0 b1 : BitVec 64) : BitVec 64 × BitVec 64 := (mulE a0 a1 b0 b1 0, mulE a0 a1 b0 b1 1)
/-- `F128` addition. -/
def pxor (p q : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 := (p.1 ^^^ q.1, p.2 ^^^ q.2)
/-- `a[i] * b[j - i]` when row `i` reaches element `j`, else zero. -/
def term (m : MachineData) (i j : Nat) : BitVec 64 × BitVec 64 :=
  if i ≤ j ∧ j - i < nBOf m then mulP (aW m i 0) (aW m i 1) (bW m (j - i) 0) (bW m (j - i) 1) else (0, 0)
/-- Element `j` after rows `0..n`. -/
def accAfter (m : MachineData) : Nat → Nat → BitVec 64 × BitVec 64
  | 0, j => (cW m.dmem m j 0, cW m.dmem m j 1)
  | n + 1, j => pxor (accAfter m n j) (term m n j)
/-- Element `j` after rows `0..i` and row `i`'s first `t` products. -/
def accP (m : MachineData) (i t j : Nat) : BitVec 64 × BitVec 64 :=
  pxor (accAfter m i j) (if j < i + t then term m i j else (0, 0))
def AccAt (m : MachineData) (d : DataMem) (i t : Nat) : Prop :=
  ∀ j < nCOf m, cW d m j 0 = (accP m i t j).1 ∧ cW d m j 1 = (accP m i t j).2
/-- Row `i`'s length. -/
def nOf (m : MachineData) (i : Nat) : Nat := min (nBOf m) (nCOf m - i)

def tVal : BitVec 512 :=
  ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512
def aVal (m : MachineData) (i : Nat) : BitVec 512 :=
  ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (aW m i 1 ++ aW m i 0)).zeroExtend 512
def a2Val (m : MachineData) (i : Nat) : BitVec 512 := VBin.apply .xor .W128 (aVal m i)
  (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ aW m i 1)).zeroExtend 512)

theorem fk_add (m : MachineData) : Fk m + BitVec.ofNat 64 8 = rspOf m := BitVec.sub_add_cancel _ _

theorem xz (x : BitVec 64) : x ^^^ (0 : BitVec 64) = x := BitVec.xor_zero

theorem accP_zero (m : MachineData) (j : Nat) : accP m 0 0 j = (cW m.dmem m j 0, cW m.dmem m j 1) := by
  simp [accP, accAfter, pxor]

theorem accP_succ_ne (m : MachineData) {i t j : Nat} (h : j ≠ i + t) : accP m i (t + 1) j = accP m i t j := by
  unfold accP
  by_cases hj : j < i + t
  · simp [hj, show j < i + (t + 1) by omega]
  · simp [hj, show ¬j < i + (t + 1) by omega]

theorem accP_succ_eq (m : MachineData) {i t : Nat} (ht : t < nOf m i) :
    accP m i (t + 1) (i + t) = pxor (accP m i t (i + t)) (mulP (aW m i 0) (aW m i 1) (bW m t 0) (bW m t 1)) := by
  have hb : t < nBOf m := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  simp only [accP, term, show i ≤ i + t from Nat.le_add_right _ _, show i + t - i = t by omega, hb, and_self,
    ↓reduceIte, Nat.lt_irrefl, show i + t < i + (t + 1) by omega, pxor, xz]

theorem accP_t0 (m : MachineData) (n j : Nat) : accP m n 0 j = accAfter m n j := by
  have t0 : (if j < n + 0 then term m n j else ((0 : BitVec 64), (0 : BitVec 64))) = (0, 0) := by
    split
    · simp only [term, show ¬(n ≤ j) by omega, false_and, ↓reduceIte]
    · rfl
  simp only [accP, t0, pxor, xz]

theorem acc_next (m : MachineData) {i j : Nat} (hj : j < nCOf m) : accP m i (nOf m i) j = accP m (i + 1) 0 j := by
  have t1 : (if j < i + 1 + 0 then term m (i + 1) j else ((0 : BitVec 64), (0 : BitVec 64))) = (0, 0) := by
    split
    · simp only [term, show ¬(i + 1 ≤ j) by omega, false_and, ↓reduceIte]
    · rfl
  have t2 : (if j < i + nOf m i then term m i j else ((0 : BitVec 64), (0 : BitVec 64))) = term m i j := by
    split
    · rfl
    · rename_i h
      have : ¬(i ≤ j ∧ j - i < nBOf m) := by unfold nOf at h; omega
      simp only [term, this, ↓reduceIte]
  simp only [accP, accAfter, t1, t2, pxor, xz]

theorem ev4 [Labels] (E : Env) (a b c d : Sym) :
    (VSym.lanes4 a b c d).eval E = ((d.eval E ++ c.eval E) ++ (b.eval E ++ a.eval E)).zeroExtend 512 := by
  rw [VSym.eval]

section
variable [Host]

def T : BitVec 64 := (Labels.label tL).toBitVec

/-- The precondition: `a` and `b` not empty and `acc` at least as long as `a` (both loops test at their ends); the
slices (below `2^60` elements, as Rust's), the push's slot with the return address, and `G_SPILL` (16-byte aligned,
its words) data memory, not wrapping; `acc` apart from the inputs and the stack, the stack from all. -/
structure Pre (m : MachineData) : Prop where
  a1 : 1 ≤ nAOf m
  b1 : 1 ≤ nBOf m
  ac' : nAOf m ≤ nCOf m
  aLt : nAOf m < 2 ^ 60
  bLt : nBOf m < 2 ^ 60
  cLt : nCOf m < 2 ^ 60
  kLo : 8 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Fk m) 16
  kNw : NoWrap (Fk m) 16
  aMap : Mapped m.dmem (AOf m) (16 * nAOf m)
  aNw : NoWrap (AOf m) (16 * nAOf m)
  bMap : Mapped m.dmem (BOf m) (16 * nBOf m)
  bNw : NoWrap (BOf m) (16 * nBOf m)
  cMap : Mapped m.dmem (COf m) (16 * nCOf m)
  cNw : NoWrap (COf m) (16 * nCOf m)
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  tAl : T.toNat % 16 = 0
  kT : Apart (Fk m) 16 T 16
  aK : Apart (AOf m) (16 * nAOf m) (Fk m) 16
  bK : Apart (BOf m) (16 * nBOf m) (Fk m) 16
  cK : Apart (COf m) (16 * nCOf m) (Fk m) 16
  ac : Apart (AOf m) (16 * nAOf m) (COf m) (16 * nCOf m)
  bc : Apart (BOf m) (16 * nBOf m) (COf m) (16 * nCOf m)

/-- The postcondition: every element of `acc` with all the products added; every byte but `acc`'s and the push's as
it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < nCOf m, cW m'.dmem m j 0 = (accAfter m (nAOf m) j).1 ∧ cW m'.dmem m j 1 = (accAfter m (nAOf m) j).2) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (COf m) (16 * nCOf m) p ∨ InRange (Fk m) 8 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- At the outer head, rows `0..i` done. -/
structure OH (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 7)
  lt : i < nAOf m
  rdx : st.data.regs.get64 .rdx = AOf m + BitVec.ofNat 64 (16 * i)
  rcx : st.data.regs.get64 .rcx = AOf m + BitVec.ofNat 64 (16 * nAOf m)
  rdi : st.data.regs.get64 .rdi = COf m + BitVec.ofNat 64 (8 + 16 * i)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (nCOf m - i)
  r8 : st.data.regs.get64 .r8 = BOf m
  r9 : st.data.regs.get64 .r9 = m.regs.get64 .r9
  rsp : rspOf st.data = Fk m
  sbx : word st.data.dmem (Fk m) = m.regs.get64 .rbx
  ret : word st.data.dmem (Fk m + BitVec.ofNat 64 8) = word m.dmem (rspOf m)
  v0 : st.data.zmms.get512 .mm0 = tVal
  cs : ∀ r ∈ kept5, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (COf m) (16 * nCOf m) p ∨ InRange (Fk m) 8 p)
  acc : AccAt m st.data.dmem i 0
  kept : Kept m.dmem st.data.dmem

/-- At the inner head, row `i`'s first `t` products added. -/
structure IH (k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 17)
  lt : i < nAOf m
  tlt : t < nOf m i
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * nOf m i)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (16 * t)
  rdx : st.data.regs.get64 .rdx = AOf m + BitVec.ofNat 64 (16 * i)
  rcx : st.data.regs.get64 .rcx = AOf m + BitVec.ofNat 64 (16 * nAOf m)
  rdi : st.data.regs.get64 .rdi = COf m + BitVec.ofNat 64 (8 + 16 * i)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (nCOf m - i)
  r8 : st.data.regs.get64 .r8 = BOf m
  r9 : st.data.regs.get64 .r9 = m.regs.get64 .r9
  rsp : rspOf st.data = Fk m
  sbx : word st.data.dmem (Fk m) = m.regs.get64 .rbx
  ret : word st.data.dmem (Fk m + BitVec.ofNat 64 8) = word m.dmem (rspOf m)
  v0 : st.data.zmms.get512 .mm0 = tVal
  v1 : st.data.zmms.get512 .mm1 = aVal m i
  v2 : st.data.zmms.get512 .mm2 = a2Val m i
  cs : ∀ r ∈ kept5, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (COf m) (16 * nCOf m) p ∨ InRange (Fk m) 8 p)
  acc : AccAt m st.data.dmem i t
  kept : Kept m.dmem st.data.dmem

theorem fk_nat {m : MachineData} (hpre : Pre m) : (Fk m).toNat + 8 = (rspOf m).toNat := by
  have h := hpre.kLo
  unfold Fk
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The environment at the outer head: the stack, `a[i]`. -/
abbrev EO (m d : MachineData) (i : Nat) : Env :=
  Env.ofMachine d [(Fk m, 16), (AOf m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0

/-- The environment of a turn: the stack, `b[t]`, `acc[i + t]`; `a[i]`'s words the variables. -/
abbrev EI (m d : MachineData) (i t : Nat) : Env :=
  Env.ofMachine d [(Fk m, 16), (BOf m + BitVec.ofNat 64 (16 * t), 16), (COf m + BitVec.ofNat 64 (16 * (i + t)), 16)]
    (fun x => if x = 0 then aW m i 0 else aW m i 1) 0

/-- `a`'s words keep their bytes. -/
theorem ldA {m : MachineData} (hpre : Pre m) {d : MachineData} {i h : Nat} (hi : i < nAOf m) (hh : h < 2)
    (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (fun p => InRange (COf m) (16 * nCOf m) p ∨ InRange (Fk m) 8 p)) :
    (EO m d i).load 1 (8 * h) 8 = aW m i h := by
  rw [load_eq (r := 1) rfl ((hpre.aMap.shift (o := 16 * i) (n' := 16) (by omega)).of_kept hk) (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hf.word fun j hj => not_or.mpr ⟨by
    have := hpre.ac.symm.notIn hpre.cNw hpre.aNw (n := 16 * nCOf m) (o := 16 * i + 8 * h) (w := 8) (Nat.le_refl _)
      (by omega) hj
    exact this, by
    have := hpre.aK.symm.notIn hpre.kNw hpre.aNw (n := 8) (o := 16 * i + 8 * h) (w := 8) (by decide) (by omega) hj
    exact this⟩

/-- `b`'s words keep their bytes. -/
theorem ldB {m : MachineData} (hpre : Pre m) {d : MachineData} {i t h : Nat} (ht : t < nBOf m) (hh : h < 2)
    (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (fun p => InRange (COf m) (16 * nCOf m) p ∨ InRange (Fk m) 8 p)) :
    (EI m d i t).load 1 (8 * h) 8 = bW m t h := by
  rw [load_eq (r := 1) rfl ((hpre.bMap.shift (o := 16 * t) (n' := 16) (by omega)).of_kept hk) (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hf.word fun j hj => not_or.mpr ⟨by
    have := hpre.bc.symm.notIn hpre.cNw hpre.bNw (n := 16 * nCOf m) (o := 16 * t + 8 * h) (w := 8) (Nat.le_refl _)
      (by omega) hj
    exact this, by
    have := hpre.bK.symm.notIn hpre.kNw hpre.bNw (n := 8) (o := 16 * t + 8 * h) (w := 8) (by decide) (by omega) hj
    exact this⟩

theorem wf_O {m : MachineData} (hpre : Pre m) {d : MachineData} {i : Nat} (hi : i < nAOf m)
    (hk : Kept m.dmem d.dmem) : (EO m d i).WF :=
  Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩, ⟨(hpre.aMap.shift (o := 16 * i) (n' := 16) (by omega)).of_kept hk,
    hpre.aNw.shift (o := 16 * i) (n' := 16) (by omega) (by decide)⟩, trivial⟩
    (by simp [hpre.aK.symm.part hpre.kNw hpre.aNw (o := 16 * i) (m := 16) (by omega) (by decide) (by decide)])

theorem wf_I {m : MachineData} (hpre : Pre m) {d : MachineData} {i t : Nat} (ht : t < nOf m i)
    (hk : Kept m.dmem d.dmem) : (EI m d i t).WF := by
  have hb : t < nBOf m := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have hc : i + t < nCOf m := by have := Nat.min_le_right (nBOf m) (nCOf m - i); unfold nOf at ht; omega
  have a1 := hpre.bK.symm.part hpre.kNw hpre.bNw (o := 16 * t) (m := 16) (by omega) (by decide) (by decide)
  have a2 := hpre.cK.symm.part hpre.kNw hpre.cNw (o := 16 * (i + t)) (m := 16) (by omega) (by decide) (by decide)
  have a3 := hpre.bc.shift hpre.bNw hpre.cNw (o := 16 * t) (m := 16) (o' := 16 * (i + t)) (m' := 16) (by omega)
    (by omega) (by decide) (by decide)
  exact Env.wf_of ⟨⟨hpre.kMap.of_kept hk, hpre.kNw⟩,
    ⟨(hpre.bMap.shift (o := 16 * t) (n' := 16) (by omega)).of_kept hk,
      hpre.bNw.shift (o := 16 * t) (n' := 16) (by omega) (by decide)⟩,
    ⟨(hpre.cMap.shift (o := 16 * (i + t)) (n' := 16) (by omega)).of_kept hk,
      hpre.cNw.shift (o := 16 * (i + t)) (n' := 16) (by omega) (by decide)⟩,
    trivial⟩ (by simp [a1, a2, a3])

theorem tV_val (E : Env) : tV.eval E = tVal := tV_eval E

theorem aV_val (m d : MachineData) (i t : Nat) : aV.eval (EI m d i t) = aVal m i := by
  rw [aV, ev4]
  rfl

theorem a2V_val (m d : MachineData) (i t : Nat) : a2V.eval (EI m d i t) = a2Val m i := by
  rw [a2V, VSym.eval, aV_val, ev4]
  rfl

theorem match_I {k : Nat} {m : MachineData} (hpre : Pre m) {i t : Nat} {st : MachineState} (hH : IH k m i t st) :
    Match (EI m st.data i t) SI st.data := by
  have c0 := hpre.cNw
  unfold NoWrap at c0
  have hc : i + t < nCOf m := by have := hH.tlt; unfold nOf at this; omega
  have h0 : Match (EI m st.data i t) (init [16, 16, 16] [(.rsp, .ptr 0 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      trivial trivial trivial
  refine ((((h0.withAlias ?_).withAlias ?_).withVReg .mm0 (v := tV) (hH.v0.trans (tV_val _).symm)).withVReg .mm1
    (v := aV) (hH.v1.trans (aV_val _ _ _ _).symm)).withVReg .mm2 (v := a2V) (hH.v2.trans (a2V_val _ _ _ _).symm)
  · show BinOp.apply .add .W64 (st.data.regs.get64 .r8) (st.data.regs.get64 .r10) = _
    rw [Env.base_eq (b := BOf m + BitVec.ofNat 64 (16 * t)) (n := 16) rfl, hH.r8, hH.r10]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r10) = _
    rw [Env.base_eq (b := COf m + BitVec.ofNat 64 (16 * (i + t))) (n := 16) rfl, hH.rdi, hH.r10,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega

/-- What a turn's stores leave: the product added at `i + t`, nothing else written. -/
theorem stored {k : Nat} {m : MachineData} (hpre : Pre m) {i t : Nat} {st : MachineState} (hH : IH k m i t st)
    (S : SState) (st' : MachineState) (hm' : Match (EI m st.data i t) S st'.data) (hst : iStores S = true) :
    AccAt m st'.data.dmem i (t + 1) ∧
    SameOutside st.data.dmem st'.data.dmem (InRange (COf m + BitVec.ofNat 64 (16 * (i + t))) 16) ∧
    (∀ r ∈ kept5, st'.data.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem st'.data.dmem := by
  have c0 := hpre.cNw
  unfold NoWrap at c0
  have ht := hH.tlt
  have hb : t < nBOf m := Nat.lt_of_lt_of_le ht (Nat.min_le_left _ _)
  have hc : i + t < nCOf m := by have := Nat.min_le_right (nBOf m) (nCOf m - i); unfold nOf at ht; omega
  have hwf := wf_I hpre ht hH.kept
  simp only [iStores, Bool.and_eq_true, beq_iff_eq] at hst
  obtain ⟨⟨⟨⟨h0, h8⟩, hww⟩, hr⟩, hk5⟩ := hst
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (COf m + BitVec.ofNat 64 (16 * (i + t))) 16) := by
    have h := hm'.sameOutside_range hwf hww (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl
      (hpre.cNw.shift (by omega) (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hw : ∀ h < 2, cW st'.data.dmem m (i + t) h = cW st.data.dmem m (i + t) h ^^^
      mulE (aW m i 0) (aW m i 1) (bW m t 0) (bW m t 1) h := by
    intro h hh
    have e := hm'.word hwf (r := 2) (sz := 16) (o := 8 * h) (by rw [hr]; rfl) rfl (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
    unfold cW
    rw [e]
    have hl : (EI m st.data i t).load 2 (8 * h) 8 = cW st.data.dmem m (i + t) h := by
      rw [load_eq (r := 2) rfl ((hpre.cMap.shift (o := 16 * (i + t)) (n' := 16) (by omega)).of_kept hH.kept)
        (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have hv : ((RV.eval (EI m st.data i t)).extractLsb' (64 * h) 64) =
        mulE (aW m i 0) (aW m i 1) (bW m t 0) (bW m t 1) h := by
      rw [rv_lane _ hh, ldB hpre (h := 0) hb (by decide) hH.kept hH.frame, ldB hpre (h := 1) hb (by decide) hH.kept
        hH.frame]
      rfl
    obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
    · rw [h0]
      show BinOp.apply .xor .W64 ((EI m st.data i t).load 2 (8 * 0) 8)
        ((RV.eval (EI m st.data i t)).extractLsb' (64 * 0) 64) = _
      rw [hl, hv]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [h8]
      show BinOp.apply .xor .W64 ((EI m st.data i t).load 2 (8 * 1) 8)
        ((RV.eval (EI m st.data i t)).extractLsb' (64 * 1) 64) = _
      rw [hl, hv]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
  refine ⟨fun j hj => ?_, hf, fun r hr' => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr'))).trans
    (hH.cs r hr'), hH.kept.trans (hm'.kept hwf)⟩
  by_cases hji : j = i + t
  · subst hji
    rw [hw 0 (by decide), hw 1 (by decide), accP_succ_eq m ht, (hH.acc _ hj).1, (hH.acc _ hj).2]
    exact ⟨rfl, rfl⟩
  · have hu : ∀ h < 2, cW st'.data.dmem m j h = cW st.data.dmem m j h := fun h hh => hf.word fun jj hjj => by
      range_omega
    rw [hu 0 (by decide), hu 1 (by decide), accP_succ_ne m hji]
    exact hH.acc _ hj

omit [Host] in
theorem add16 (x : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (x + BitVec.ofNat 64 n) = x + BitVec.ofNat 64 (n + 16) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The outer head**: `a[i]` into XMM1 and XMM2, row `i`'s length into RAX; the inner head with none added. -/
theorem outer {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : OH k m i st) : Eventually (step1 Host.exe) (fun st' => IH k m i 0 st') st := by
  have hi := hH.lt
  have hb1 := hpre.b1; have hac := hpre.ac'; have hbl := hpre.bLt; have hcl := hpre.cLt
  have hwf := wf_O hpre hi hH.kept
  have hm : Match (EO m st.data i) SO st.data := by
    have h0 : Match (EO m st.data i) (init [16, 16] [(.rsp, .ptr 0 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlias ?_).withVReg .mm0 (v := tV) (hH.v0.trans (tV_val _).symm)
    show st.data.regs.get64 .rdx = _
    rw [Env.base_eq (b := AOf m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl, hH.rdx]
    exact (BitVec.add_zero _).symm
  have hok := wO_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax, h10⟩, hdx⟩, hsi⟩, hdi⟩, hcx⟩, h8⟩, h9⟩, hsp⟩, hv0⟩, hv1⟩, hv2⟩, hk5⟩, hmem⟩ := hok
  have ha : ∀ h < 2, (Sym.load 1 (8 * h) 8).eval (EO m st.data i) = aW m i h :=
    fun h hh => ldA hpre hi hh hH.kept hH.frame
  have hA : aLd.eval (EO m st.data i) = aVal m i := by
    rw [aLd, ev4, show (Sym.load 1 0 8).eval (EO m st.data i) = aW m i 0 from ha 0 (by decide),
      show (Sym.load 1 8 8).eval (EO m st.data i) = aW m i 1 from ha 1 (by decide)]
    rfl
  have hA2 : a2Ld.eval (EO m st.data i) = a2Val m i := by
    rw [a2Ld, VSym.eval, hA, ev4, show (Sym.load 1 8 8).eval (EO m st.data i) = aW m i 1 from ha 1 (by decide)]
    rfl
  have hmin : (if (SBool.cmp .ult .W64 (.reg .r9) (.reg .rsi)).eval (EO m st.data i) then st.data.regs.get64 .r9
      else st.data.regs.get64 .rsi) = BitVec.ofNat 64 (nOf m i) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
    rw [show (Sym.reg .r9).eval (EO m st.data i) = st.data.regs.get64 .r9 from rfl,
      show (Sym.reg .rsi).eval (EO m st.data i) = st.data.regs.get64 .rsi from rfl, hH.r9, hH.rsi]
    have hl : nCOf m - i < 2 ^ 64 := by omega
    have h9l := (m.regs.get64 .r9).isLt
    unfold nOf nBOf
    by_cases h : (m.regs.get64 .r9).toNat < nCOf m - i
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, h, decide_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Width.bits] at h9l ⊢
      omega
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, h, decide_false, ↓reduceIte, Bool.false_eq_true]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hn1 : 1 ≤ nOf m i := by unfold nOf; omega
  refine ⟨hpc', hi, by omega, ?_, (hm'.regs .r10 _ h10).trans rfl, (hm'.regs .rdx _ hdx).trans hH.rdx,
    (hm'.regs .rcx _ hcx).trans hH.rcx, (hm'.regs .rdi _ hdi).trans hH.rdi, (hm'.regs .rsi _ hsi).trans hH.rsi,
    (hm'.regs .r8 _ h8).trans hH.r8, (hm'.regs .r9 _ h9).trans hH.r9,
    (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), by rw [hd]; exact hH.sbx,
    by rw [hd]; exact hH.ret, (hm'.vregs .mm0 _ hv0).trans (tV_val _), (hm'.vregs .mm1 _ hv1).trans hA,
    (hm'.vregs .mm2 _ hv2).trans hA2,
    fun r hr => (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr))).trans (hH.cs r hr),
    hm'.df.trans hH.df, hd ▸ hH.frame, hd ▸ hH.acc, hd ▸ hH.kept⟩
  rw [hm'.regs .rax _ hax]
  show BinOp.apply .shl .W64 (if (SBool.cmp .ult .W64 (.reg .r9) (.reg .rsi)).eval (EO m st.data i) then
    st.data.regs.get64 .r9 else st.data.regs.get64 .rsi) (BitVec.ofNat 64 4) = _
  rw [hmin]
  have hnl : nOf m i < 2 ^ 60 := by unfold nOf; omega
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

/-- **A product**: `a[i] * b[t]` added to `acc[i + t]`; the inner head with `t + 1`, the outer head with `i + 1`, or
the return. -/
theorem inner {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hH : IH k m i t st) :
    Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ OH k m (i + 1) st' ∨ IH k m i (t + 1) st') st := by
  have hi := hH.lt
  have ht := hH.tlt
  have hal := hpre.aLt; have hbl := hpre.bLt; have hcl := hpre.cLt; have hac := hpre.ac'
  have a0 := hpre.aNw; have c0 := hpre.cNw; have k0 := hpre.kNw; have cK := hpre.cK
  unfold NoWrap at a0 c0 k0
  unfold Apart at cK
  have hnb : nOf m i ≤ nBOf m := Nat.min_le_left _ _
  have hnc : nOf m i ≤ nCOf m - i := Nat.min_le_right _ _
  have hwf := wf_I hpre ht hH.kept
  have hm := match_I hpre hH
  have hcI : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.bin .add .W64 (.lit 16) (.reg .r10)))).eval
      (EI m st.data i t) = b → (b = true ↔ t + 1 ≠ nOf m i) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show (EI m st.data i t).regs .rax = _ from hH.rax, show (EI m st.data i t).regs .r10 = _ from hH.r10,
      ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'
      exact h (congrArg (BitVec.ofNat 64) (by omega))
    · intro h h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega
  have hcO : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rdx)) (.reg .rcx))).eval
      (EI m st.data i t) = b → (b = true ↔ i + 1 ≠ nAOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [← hb, show (EI m st.data i t).regs .rdx = _ from hH.rdx, show (EI m st.data i t).regs .rcx = _ from hH.rcx]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'
      apply h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      unfold AOf at a0 ⊢
      omega
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at this
      unfold AOf at a0 this
      omega
  have hrA := wI_r0
  simp only [Bool.and_eq_true, beq_iff_eq] at hrA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h10, hax⟩, hdx⟩, hsi⟩, hdi⟩, hcx⟩, h8⟩, h9⟩, hsp⟩, hv0⟩, hv1⟩, hv2⟩ := hrA
  have hrB := wI_r1
  simp only [Bool.and_eq_true, beq_iff_eq] at hrB
  obtain ⟨⟨⟨⟨⟨⟨⟨hdx1, hsi1⟩, hdi1⟩, hcx1⟩, h81⟩, h91⟩, hsp1⟩, hv01⟩ := hrB
  have hrC := wI_r2
  simp only [Bool.and_eq_true, beq_iff_eq] at hrC
  obtain ⟨hsp2, hbx2⟩ := hrC
  have hwide : ∀ p, InRange (COf m + BitVec.ofNat 64 (16 * (i + t))) 16 p → InRange (COf m) (16 * nCOf m) p :=
    fun p h => h.widen (by omega) hpre.cNw (by decide)
  have hstk : ∀ (d : DataMem), SameOutside st.data.dmem d (InRange (COf m + BitVec.ofNat 64 (16 * (i + t))) 16) →
      ∀ o, o + 8 ≤ 16 → word d (Fk m + BitVec.ofNat 64 o) = word st.data.dmem (Fk m + BitVec.ofNat 64 o) :=
    fun d hf o ho => hf.word fun j hj => by range_omega
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- The next product.
    have hn' := (hcI _ hc.1).mp rfl
    obtain ⟨hacc, hf, hcs, hk⟩ := stored hpre hH _ st' hm' wI_st0
    refine ⟨hpc', hi, by omega, (hm'.regs .rax _ hax).trans hH.rax, ?_, (hm'.regs .rdx _ hdx).trans hH.rdx,
      (hm'.regs .rcx _ hcx).trans hH.rcx, (hm'.regs .rdi _ hdi).trans hH.rdi, (hm'.regs .rsi _ hsi).trans hH.rsi,
      (hm'.regs .r8 _ h8).trans hH.r8, (hm'.regs .r9 _ h9).trans hH.r9,
      (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_,
      (hstk _ hf 8 (by decide)).trans hH.ret, (hm'.vregs .mm0 _ hv0).trans (tV_val _),
      (hm'.vregs .mm1 _ hv1).trans (aV_val _ _ _ _), (hm'.vregs .mm2 _ hv2).trans (a2V_val _ _ _ _), hcs,
      hm'.df.trans hH.df, (hH.frame.trans hf).mono fun p h => h.elim id fun h => .inl (hwide p h), hacc, hk⟩
    · rw [hm'.regs .r10 _ h10]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r10) = _
      rw [hH.r10]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · have := hstk _ hf 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact hH.sbx
  · -- The next row.
    have hin : t + 1 = nOf m i := by
      have := hcI _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hout := (hcO _ hc.1).mp rfl
    obtain ⟨hacc, hf, hcs, hk⟩ := stored hpre hH _ st' hm' wI_st1
    refine ⟨hpc', by omega, ?_, (hm'.regs .rcx _ hcx1).trans hH.rcx, ?_, ?_, (hm'.regs .r8 _ h81).trans hH.r8,
      (hm'.regs .r9 _ h91).trans hH.r9, (hm'.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_,
      (hstk _ hf 8 (by decide)).trans hH.ret, (hm'.vregs .mm0 _ hv01).trans (tV_val _), hcs, hm'.df.trans hH.df,
      (hH.frame.trans hf).mono fun p h => h.elim id fun h => .inl (hwide p h),
      fun j hj => by rw [← acc_next m hj, ← hin]; exact hacc j hj, hk⟩
    · rw [hm'.regs .rdx _ hdx1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rdx) = _
      rw [hH.rdx, add16, show 16 * i + 16 = 16 * (i + 1) by omega]
    · rw [hm'.regs .rdi _ hdi1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rdi) = _
      rw [hH.rdi, add16, show 8 + 16 * i + 16 = 8 + 16 * (i + 1) by omega]
    · rw [hm'.regs .rsi _ hsi1]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hH.rsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    · have := hstk _ hf 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact hH.sbx
  · -- The return.
    have hin : t + 1 = nOf m i := by
      have := hcI _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hend : i + 1 = nAOf m := by
      have := hcO _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hacc, hf, hcs, hk⟩ := stored hpre hH _ st' hm' wI_st2
    have hl0 : ∀ o, o + 8 ≤ 16 →
        (Sym.load 0 o 8).eval (EI m st.data i t) = word st.data.dmem (Fk m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hpre.kMap.of_kept hH.kept) ho
    have hpc2 : st'.pc = Int64.ofBitVec ((Sym.load 0 8 8).eval (EI m st.data i t)) := hpc'
    refine ⟨by rw [hpc2, hl0 8 (by decide), hH.ret]; rfl,
      (hm'.regs .rsp _ hsp2).trans ((eval_ptr rfl 16).trans (by rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add])),
      fun j hj => ?_, (hH.frame.trans hf).mono fun p h => h.elim id fun h => .inl (hwide p h), fun r hr => ?_, hk,
      hm'.df.trans hH.df⟩
    · have e := hacc j hj
      rw [hin, acc_next m hj, accP_t0, hend] at e
      exact e
    · have hcases : r = .rbx ∨ r ∈ kept5 := by cases r <;> simp_all [calleeSaved, kept5]
      rcases hcases with rfl | hmem
      · rw [hm'.regs .rbx _ hbx2, hl0 0 (by decide), BitVec.add_zero]
        exact hH.sbx
      · exact hcs r hmem

/-- **A row**: its products added; the next row's head, or the return. -/
theorem outer_turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : OH k m i st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ OH k m (i + 1) st') st :=
  Eventually.bind (outer hp hpre st hH) fun st1 h1 =>
    Sym.loop (Q := fun st => Ret m st ∨ OH k m (i + 1) st) (fun n st => ∃ t, n = nOf m i - t ∧ IH k m i t st)
      (fun _ st ⟨t, hn, hI⟩ => Eventually.mono (inner hp hpre st hI) fun st' h =>
        h.elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inl (.inr h))
          fun h => .inr ⟨nOf m i - (t + 1), by have := hI.tlt; omega, t + 1, rfl, h⟩)
      ⟨0, rfl, h1⟩

/-- **The contract**: placed anywhere, `mul_add` adds every product `a[i] * b[t]` to `acc[i + t]`. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hk := fk_nat hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hal := hpre.aLt
  let E := Env.ofMachine m [(Fk m, 16), (T, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.tMap, hpre.tNw⟩, trivial⟩ (by simp [E, hpre.kT])
  have hm : Match E SE m := by
    have h0 : Match E (init [16, 16] [(.rsp, .ptr 0 8)] [(tL, 1)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 8).trans (fk_add m)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial
        trivial
    refine (h0.withAlign ?_).withKnownWords ?_
    · rw [Env.base_eq (b := T) (n := 16) rfl]; exact hpre.tAl
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), by rw [BitVec.add_zero]; exact hpre.t0⟩
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), hpre.t1⟩
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hcx⟩, hdi⟩, hdx⟩, hsi⟩, h8⟩, h9⟩, hv0⟩, hk5⟩, hwbx⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (Fk m) 8) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 16) (lo := 0) (hi := 8) rfl (hpre.kNw.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hH : OH k m 0 st1 := by
    refine ⟨hpc1, by have := hpre.a1; omega, ?_, ?_, ?_, ?_, hm1.regs .r8 _ h8, hm1.regs .r9 _ h9,
      (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ?_, ?_,
      (hm1.vregs .mm0 _ hv0).trans (tV_val _), fun r hr => hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 r hr)),
      hm1.df, hf1.mono fun _ h => .inr h, fun j hj => ?_, hm1.kept hwf⟩
    · rw [hm1.regs .rdx _ hdx, Nat.mul_zero, BitVec.add_zero]
      rfl
    · rw [hm1.regs .rcx _ hcx]
      show BinOp.apply .add .W64 (m.regs.get64 .rdx) (BinOp.apply .shl .W64 (m.regs.get64 .rcx)
        (BitVec.ofNat 64 4)) = _
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      unfold AOf nAOf at *
      omega
    · rw [hm1.regs .rdi _ hdi]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (m.regs.get64 .rdi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
      rfl
    · rw [hm1.regs .rsi _ hsi]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.sub_zero]; exact (Nat.mod_eq_of_lt
        (m.regs.get64 .rsi).isLt).symm)
    · rw [show Fk m = Fk m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm,
        hm1.word hwf (r := 0) (sz := 16) (by rw [hr]; rfl) rfl (by decide), hwbx]
      rfl
    · rw [hf1.word fun j hj => by range_omega, fk_add]
    · rw [accP_zero]
      have hc : ∀ h < 2, cW st1.data.dmem m j h = cW m.dmem m j h := fun h hh => hf1.word fun jj hjj =>
        hpre.cK.symm.notIn hpre.kNw hpre.cNw (n := 8) (o := 16 * j + 8 * h) (w := 8) (by decide) (by omega) hjj
      exact ⟨hc 0 (by decide), hc 1 (by decide)⟩
  exact Sym.loop (Q := Ret m) (fun n st => ∃ i, n = nAOf m - i ∧ OH k m i st)
    (fun _ st ⟨i, hn, hO⟩ => Eventually.mono (outer_turn hp hpre st hO) fun st' h =>
      h.elim .inl fun h => .inr ⟨nAOf m - (i + 1), by have := hO.lt; omega, i + 1, rfl, h⟩) ⟨0, rfl, hH⟩

end

end

end X86.Pilot.LayerMulAdd
