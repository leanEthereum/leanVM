module

public import X86.Pilot.MulUnreduced
public import X86.Code.F.Layer_mul_add_db2c0601
public meta import X86.Code.F.Layer_mul_add_db2c0601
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

open X86.Sym X86.Code.F.Layer_mul_add_db2c0601
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

def tL : Label := ".LCPI.Leaves_4f5325c5.5"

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

/-- A turn's two stores: the element's words with the product's coefficients XORed in. -/
def iStores (S : SState) : Bool :=
  loadSym S.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.vlane RV 0) &&
    loadSym S.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.vlane RV 1) &&
    writesWithin S [(2, 0, 16)] && S.regions == [16, 16, 16] && kept5.all (fun q => S.reg q == some (.reg q))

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
variable [XHostV]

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

omit [XHostV] in
theorem add16 (x : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (x + BitVec.ofNat 64 n) = x + BitVec.ofNat 64 (n + 16) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

end

end

end X86.Pilot.LayerMulAdd
