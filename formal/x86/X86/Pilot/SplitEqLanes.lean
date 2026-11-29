module

public import X86.Pilot.MulUnreduced
public import X86.Pilot.AccReduce
public import X86.Pilot.Partial16
public import X86.Pilot.LayerMulAdd
public import X86.Sym.ByteChain
public import X86.Code.F.Lanes
public meta import X86.Code.F.Lanes
public meta import X86.Sym

/-!
# Pilot: `multilinear::SplitEq::lanes`, eight `eq` values

`lanes(&self, k)` (`crates/stable_prover/primitives/src/multilinear.rs`): with `block = 8k >> lo_bits` and
`at = 8k & (lo.len() - 1)`, zero past the high table, else `load_e(lo, at, lo.len() - at) * splat(hi[block])`: the low
table's eight values from `at` (zero past its end, `partial` when fewer than eight remain), each times the high value.
LTO passes the output in RDI, `self` in RSI, `k` in RDX. The frame is aligned down to 32 bytes: the eight values, the
splat and `mul_unreduced`'s accumulator live there; `Acc8::reduce` writes the output.
-/

namespace X86.Pilot.SplitEqLanes

open X86.Sym X86.Code.F.Lanes
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.LayerMulAdd (mulE)

@[expose] public section

def partL : Label := "_RINvNtCs6oLncNRssAI_17stable_primitives11multilinear7partialNtNtNtB4_5field8gf2_64x24F128EB4_"
def mulL : Label := "_RNvMs_NtNtNtCs6oLncNRssAI_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCs6oLncNRssAI_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-- The high value's address, `hi.as_ptr() + 16 block`. -/
def hiS : Sym := .bin .add .W64 (.load 1 32 8) (.bin .shl .W64 (.reg .r8) (.lit 4))
/-- The low values' address, `lo.as_ptr() + 16 at`. -/
def loS : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .rcx) (.lit 4))

/-- The saves and the return address (region 0, from 32 below RSP). -/
def SE : SState := init [40] [(.rsp, .ptr 0 32)]
/-- After the prologue: the frame (region 0, from 32 below RSP, aligned), the saves (1), `self` (2), the output (3). -/
def SB : SState := ((init [576, 40, 56, 128] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 24), (.rsi, .ptr 2 0), (.rdi, .ptr 3 0)]).withAlign
  0 5).withAlign 3 5
/-- In the high table: the frame, `self` (1), the high value (2). -/
def SC : SState := ((init [576, 56, 16] [(.rsp, .ptr 0 32), (.rsi, .ptr 1 0)]).withAlign 0 5).withAlias hiS 2 0
/-- Eight values left: the frame, the values (1). -/
def SC2 : SState := ((init [576, 128] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias loS 1 0
/-- The frame alone. -/
def SD : SState := (init [576] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- The exit: the saves, RBP 24 into them. -/
def SG : SState := init [40] [(.rbp, .ptr 0 24)]

sym_walk wE := run code jumps [8] 0 SE
sym_walk wB := run code jumps [14] 8 SB
sym_walk wC := run code jumps [26] 14 SC
sym_walk wC2 := run code jumps [] 26 SC2
sym_walk wD := run code jumps [] 51 SD
sym_walk wF := run code jumps [] 66 SD
sym_walk wG := run code jumps [] 69 SG

def kept2 : List Reg64 := [.r12, .r13]

theorem k2_sub : ∀ r ∈ kept2, r ∈ [Reg64.rbp, .r12, .r13] := by
  intro r hr; simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp
theorem k2_sub5 : ∀ r ∈ kept2, r ∈ [Reg64.rbp, .rbx, .rdi, .r12, .r13] := by
  intro r hr; simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp
theorem k2_sub6 : ∀ r ∈ kept2, r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
  intro r hr; simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp
theorem k2_cs : ∀ r ∈ kept2, calleeSaved r = true := by
  intro r hr; simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl

/-- `8 k`. -/
def kbS : Sym := .bin .shl .W64 (.reg .rdx) (.lit 3)
/-- `block`. -/
def blkS : Sym := .bin .shr .W64 kbS (.un (.zext .W8) .W32 (.load 2 48 1))
/-- `at`, over `self` (region 1). -/
def atS : Sym := .bin .and .W64 (.bin .add .W64 (.load 1 16 8) (.lit 18446744073709551615)) (.reg .rax)
/-- A lane of the zeroed YMM0. -/
def zS (j : Nat) : Sym := .vlane (.un .low .W256 (.bin .xor .W128 (.reg .mm0) (.reg .mm0))) j
/-- The two words of the high value. -/
def pairV : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.reg .r14) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.reg .r15) (.lit 0) (.lit 0) (.lit 0))
/-- The splat's word `j`. -/
def splT (j : Nat) : Sym := .vlane (.un .low .W256 (.bin (.insert128 1) .W256 pairV pairV)) (j % 4)

theorem wE_ok : (wE.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 544)) &&
    wE.S0.reg .rbp == some (.ptr 0 24) && wE.S0.reg .rdi == some (.reg .rdi) && wE.S0.reg .rsi == some (.reg .rsi) &&
    wE.S0.reg .rdx == some (.reg .rdx) &&
    [0, 1, 2, 3].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 == .reg ([Reg64.rbx, .r14, .r15, .rbp].getD i .rax)) &&
    kept2.all (fun q => wE.S0.reg q == some (.reg q)) && [Reg64.rbx, .r14, .r15].all (fun q => wE.S0.reg q == some (.reg q)) &&
    writesWithin wE.S0 [(0, 0, 32)] && wE.S0.regions == [40]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 1 40) &&
    [0, 1, 2, 3].all (fun i => wB.S0.reg ([Reg64.rbx, .r14, .r15, .rbp].getD i .rax) == some (.load 1 (8 * i) 8)) &&
    kept2.all (fun q => wB.S0.reg q == some (.reg q)) &&
    (List.range 16).all (fun q => loadSym wB.S0.mem 3 (8 * q) 8 == zS (q % 4)) &&
    writesWithin wB.S0 [(3, 0, 128)] && wB.S0.regions == [576, 40, 56, 128] &&
    wB.S1.reg .rax == some kbS && wB.S1.reg .r8 == some blkS && wB.S1.reg .rsi == some (.ptr 2 0) &&
    wB.S1.reg .rdi == some (.ptr 3 0) && wB.S1.reg .rsp == some (.ptr 0 32) && wB.S1.reg .rbp == some (.ptr 1 24) &&
    [Reg64.rbx, .r12, .r13, .r14, .r15].all (fun q => wB.S1.reg q == some (.reg q)) && wB.S1.mem == []) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rdi == some (.ptr 0 32) && wC.S0.reg .rsi == some (.load 1 8 8) &&
    wC.S0.reg .rdx == some (.load 1 16 8) && wC.S0.reg .rcx == some atS &&
    wC.S0.reg .r8 == some (.bin .sub .W64 (.load 1 16 8) atS) && wC.S0.reg .r14 == some (.load 2 0 8) &&
    wC.S0.reg .r15 == some (.load 2 8 8) && wC.S0.reg .rbx == some (.reg .rdi) && wC.S0.reg .rsp == some (.ptr 0 24) &&
    [Reg64.rbp, .r12, .r13].all (fun q => wC.S0.reg q == some (.reg q)) && writesWithin wC.S0 [(0, 24, 32)] &&
    wC.S0.regions == [576, 56, 16] &&
    wC.S1.reg .rcx == some atS && wC.S1.reg .rdx == some (.load 1 16 8) && wC.S1.reg .rsi == some (.load 1 8 8) &&
    wC.S1.reg .r14 == some (.load 2 0 8) && wC.S1.reg .r15 == some (.load 2 8 8) && wC.S1.reg .rsp == some (.ptr 0 32) &&
    [Reg64.rbp, .rbx, .rdi, .r12, .r13].all (fun q => wC.S1.reg q == some (.reg q)) && wC.S1.mem == []) = true := by
  decide +kernel

/-- At `mul_unreduced`'s call: the operands and the accumulator in the frame, the output in RBX. -/
def mulOk (S : SState) (bx : Sym) : Bool :=
  S.reg .rdi == some (.ptr 0 288) && S.reg .rsi == some (.ptr 0 32) && S.reg .rdx == some (.ptr 0 160) &&
    S.reg .r14 == some (.ptr 0 288) && S.reg .rbx == some bx && S.reg .rsp == some (.ptr 0 24) &&
    [Reg64.rbp, .r12, .r13].all (fun q => S.reg q == some (.reg q)) &&
    (List.range 16).all (fun j => loadSym S.mem 0 (160 + 8 * j) 8 == splT j)

theorem wC2_ok : (mulOk wC2.S1 (.reg .rdi) &&
    (List.range 16).all (fun j => loadSym wC2.S1.mem 0 (32 + 8 * j) 8 == .load 1 (8 * j) 8) &&
    writesWithin wC2.S1 [(0, 24, 288)] && wC2.S1.regions == [576, 128]) = true := by decide +kernel

theorem wD_ok : (mulOk wD.S0 (.reg .rbx) &&
    (List.range 16).all (fun j => loadSym wD.S0.mem 0 (32 + 8 * j) 8 == .load 0 (32 + 8 * j) 8) &&
    writesWithin wD.S0 [(0, 24, 32), (0, 160, 288)] &&
    wD.S0.regions == [576]) = true := by decide +kernel

theorem wF_ok : (wF.S0.reg .rdi == some (.reg .rbx) && wF.S0.reg .rsi == some (.reg .r14) &&
    wF.S0.reg .rsp == some (.ptr 0 24) && [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wF.S0.reg q == some (.reg q)) &&
    writesWithin wF.S0 [(0, 24, 32)] && wF.S0.regions == [576]) = true := by decide +kernel

theorem wG_ok : (wG.S0.reg .rsp == some (.ptr 0 40) &&
    [0, 1, 2, 3].all (fun i => wG.S0.reg ([Reg64.rbx, .r14, .r15, .rbp].getD i .rax) == some (.load 0 (8 * i) 8)) &&
    kept2.all (fun q => wG.S0.reg q == some (.reg q)) && wG.S0.mem == []) = true := by decide +kernel

theorem zS_eval [Labels] (E : Env) (j : Nat) : (zS j).eval E = 0 := by
  simp only [zS, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take]

theorem ext_ext {n : Nat} (x : BitVec n) {s : Nat} (hs : s + 64 ≤ 128) :
    (x.extractLsb' 0 128).extractLsb' s 64 = x.extractLsb' s 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and]
  simp [show s + i < 128 by omega]

theorem splT_eval [Labels] (E : Env) (j : Nat) :
    (splT j).eval E = if j % 2 = 0 then E.regs .r14 else E.regs .r15 := by
  have h2 : j % 2 = j % 4 % 2 := (Nat.mod_mod_of_dvd j (by decide)).symm
  rw [h2]
  unfold splT
  simp only [Sym.eval]
  have hj := Nat.mod_lt j (show 0 < 4 by decide)
  generalize j % 4 = i at hj ⊢
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp only [pairV, VSym.eval, VBin.apply, VUn.apply]
  all_goals lane_simp
  all_goals first
    | rfl
    | (rw [ext_ext _ (by decide)]; lane_simp; try rfl)

/-! ## The model -/

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- `self`'s word at `o`: `lo`'s pointer at 8 and length at 16, `hi`'s at 32 and 40. -/
def wS (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
/-- `lo_bits`, the byte at 48. -/
def lbOf (m : MachineData) : Nat := ((m.dmem.get? (selfOf m + BitVec.ofNat 64 48)).getD 0).toNat
/-- `8 k`. -/
def kbOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx <<< 3
def loN (m : MachineData) : Nat := (wS m 16).toNat
def hiN (m : MachineData) : Nat := (wS m 40).toNat
/-- `block = 8k >> lo_bits`. -/
def blkOf (m : MachineData) : Nat := ((kbOf m).ushiftRight (lbOf m)).toNat
/-- `at = 8k & (lo.len() - 1)`. -/
def atOf (m : MachineData) : Nat := ((wS m 16 + BitVec.ofNat 64 18446744073709551615) &&& kbOf m).toNat
/-- `lo[at]`'s and `hi[block]`'s addresses. -/
def loE (m : MachineData) : BitVec 64 := wS m 8 + BitVec.ofNat 64 (16 * atOf m)
def hiE (m : MachineData) : BitVec 64 := wS m 32 + BitVec.ofNat 64 (16 * blkOf m)
/-- How many low values are read. -/
def nLo (m : MachineData) : Nat := min 8 (loN m - atOf m)
/-- `load_e`'s word `h` of value `e`: `lo[at + e]`, zero past the table. -/
def lv (m : MachineData) (e h : Nat) : BitVec 64 :=
  if atOf m + e < loN m then word m.dmem (loE m + BitVec.ofNat 64 (16 * e + 8 * h)) else 0
/-- `hi[block]`'s word `h`. -/
def hv (m : MachineData) (h : Nat) : BitVec 64 := word m.dmem (hiE m + BitVec.ofNat 64 (8 * h))

/-- The saves, the frame (32 below the aligned RSP), the stack the function and its callees use. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 576
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 768

/-- In the high table: the high value and the low values read, apart from the stack. -/
structure Rd (m : MachineData) : Prop where
  lN : 1 ≤ loN m
  hMap : Mapped m.dmem (hiE m) 16
  hNw : NoWrap (hiE m) 16
  hK : Apart (hiE m) 16 (T m) 776
  hS : Apart (hiE m) 16 (selfOf m) 56
  lMap : Mapped m.dmem (loE m) (16 * nLo m)
  lNw : NoWrap (loE m) (16 * nLo m)
  lK : Apart (loE m) (16 * nLo m) (T m) 776

section
variable [Host]

/-- The precondition: `lo_bits` below 64; the output 32-byte aligned (`VMOVDQA`); `self`, the output, `G_SPILL` and
768 bytes of stack below the return address data memory, apart, not wrapping; in the high table, `Rd`. -/
structure Pre (m : MachineData) : Prop where
  kLo : 768 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 776
  kNw : NoWrap (T m) 776
  sMap : Mapped m.dmem (selfOf m) 56
  sNw : NoWrap (selfOf m) 56
  oMap : Mapped m.dmem (outOf m) 128
  oNw : NoWrap (outOf m) 128
  oAl : (outOf m).toNat % 32 = 0
  lb : lbOf m < 64
  gMap : Mapped m.dmem AccReduce.T 16
  gNw : NoWrap AccReduce.T 16
  g0 : word m.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0
  g1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  sK : Apart (selfOf m) 56 (T m) 776
  oK : Apart (outOf m) 128 (T m) 776
  sO : Apart (selfOf m) 56 (outOf m) 128
  gK : Apart AccReduce.T 16 (T m) 776
  gO : Apart AccReduce.T 16 (outOf m) 128
  rd : blkOf m < hiN m → Rd m

/-- The postcondition: in the high table, coefficient `c` of value `e` is the `F128` product of `load_e`'s value and
the high value; else zero; nothing written but the output and the stack below the return address; the callee-saved
registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (blkOf m < hiN m → ∀ e < 8, ∀ c < 2, word m'.dmem (outOf m + BitVec.ofNat 64 (16 * e + 8 * c)) =
    mulE (lv m e 0) (lv m e 1) (hv m 0) (hv m 1) c) ∧
  (hiN m ≤ blkOf m → ∀ q < 16, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * q)) = 0) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 128 p ∨ InRange (T m) 768 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point after the prologue keeps: RBP, the saves, R12 and R13, DF, the bytes outside the stack. -/
structure Fx (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 24
  sv : ∀ i < 4, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
    m.regs.get64 ([Reg64.rbx, .r14, .r15, .rbp].getD i .rax)
  cs : ∀ r ∈ kept2, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (fun p => (T m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 32)

end

/-- RSP aligned down to 32 bytes: `AND` with `-32`. -/
theorem and_m32 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551584).toNat = 32 * (x.toNat / 32) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (18446744073709551584 : Nat) = (2 ^ 64 - 1) ^^^ (2 ^ 5 - 1) by decide, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 32 * (x.toNat / 32) = (x.toNat >>> 5) <<< 5 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h5 : i < 5
  · simp [h5, show i < 64 by omega, show ¬(5 ≤ i) by omega]
  · by_cases h64 : i < 64
    · simp only [h5, h64, decide_true, decide_false, Bool.xor_false, Bool.and_true, ge_iff_le,
        show 5 ≤ i by omega, Bool.true_and]
      congr 1; omega
    · simp only [h5, h64, decide_false, Bool.xor_false, Bool.and_false, ge_iff_le, show 5 ≤ i by omega,
        decide_true, Bool.true_and]
      rw [show 5 + (i - 5) = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- A part of a mapped range is mapped. -/
theorem mapped_sub {d : DataMem} {a b : BitVec 64} {n n' : Nat} (h : Mapped d a n) (ha : NoWrap a n)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + n' ≤ a.toNat + n) : Mapped d b n' := by
  unfold NoWrap at ha
  have e : b = a + BitVec.ofNat 64 (b.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by have := b.isLt; omega)]
    omega
  rw [e]
  exact h.shift (by omega)

/-- Where the saves, the frame and the stack are. -/
structure Geo (m : MachineData) : Prop where
  sa : (SA m).toNat = (rspOf m).toNat - 32
  g : (G m).toNat = 32 * (((rspOf m).toNat - 32) / 32) - 576
  t : (T m).toNat = (rspOf m).toNat - 768
  lo : 768 ≤ (rspOf m).toNat
  hi : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem geo {m : MachineData} (hl : 768 ≤ (rspOf m).toNat) (hn : NoWrap (T m) 776) : Geo m := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 32 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ht : (T m).toNat = (rspOf m).toNat - 768 := by
    unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, ht, hl, by unfold NoWrap at hn; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem g_add {m : MachineData} (hg : Geo m) {o : Nat} (ho : o ≤ 576) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  have := hg.g; have := hg.lo; have := hg.hi
  rw [toNat_add_ofNat _ _ (by omega)]

theorem sa_add {m : MachineData} (hg : Geo m) {o : Nat} (ho : o ≤ 32) :
    (SA m + BitVec.ofNat 64 o).toNat = (SA m).toNat + o := by
  have := hg.sa; have := hg.lo; have := hg.hi
  rw [toNat_add_ofNat _ _ (by omega)]

theorem g3 {m : MachineData} (hg : Geo m) {x y : Nat} (h : x + y ≤ 576) :
    (G m + BitVec.ofNat 64 x + BitVec.ofNat 64 y).toNat = (G m).toNat + x + y := by
  rw [toNat_add_ofNat _ _ (by rw [g_add hg (by omega)]; have := hg.g; have := hg.lo; have := hg.hi; omega),
    g_add hg (by omega)]

theorem sa32 (m : MachineData) : SA m + BitVec.ofNat 64 32 = rspOf m := BitVec.sub_add_cancel _ _


theorem zext8 : ∀ b < 2 ^ 8, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  decide +kernel

theorem sc64 : ∀ b < 64, shiftCount .W64 (BitVec.ofNat 64 b) = b := by decide +kernel

/-- `8 k`, as the binary shifts it. -/
theorem kbS_eval [Labels] (E : Env) : kbS.eval E = E.regs .rdx <<< 3 := by
  show BinOp.apply .shl .W64 (E.regs .rdx) (BitVec.ofNat 64 3) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

/-- `block`, as the binary shifts it, from `lo_bits`'s byte. -/
theorem blkS_eval [Labels] (E : Env) {b : Nat} (hb : b < 64) (hl : (Sym.load 2 48 1).eval E = BitVec.ofNat 64 b) :
    blkS.eval E = (E.regs .rdx <<< 3).ushiftRight b := by
  show BinOp.apply .shr .W64 (kbS.eval E) (UnOp.apply (.zext .W8) .W32 ((Sym.load 2 48 1).eval E)) = _
  rw [hl, zext8 b (by omega), kbS_eval]
  simp only [BinOp.apply, low_W64, ext_W64, sc64 b hb]

section
variable [Host]

/-- After the prologue. -/
structure At8 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 8)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rdi : st.data.regs.get64 .rdi = outOf m
  rsi : st.data.regs.get64 .rsi = selfOf m
  rdx : st.data.regs.get64 .rdx = m.regs.get64 .rdx
  k3 : ∀ r ∈ [Reg64.rbx, .r14, .r15], st.data.regs.get64 r = m.regs.get64 r
  fx : Fx m st

/-- In the high table. -/
structure At14 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rax : st.data.regs.get64 .rax = kbOf m
  r8 : st.data.regs.get64 .r8 = (kbOf m).ushiftRight (lbOf m)
  rdi : st.data.regs.get64 .rdi = outOf m
  rsi : st.data.regs.get64 .rsi = selfOf m
  k3 : ∀ r ∈ [Reg64.rbx, .r14, .r15], st.data.regs.get64 r = m.regs.get64 r
  fx : Fx m st
  lt : blkOf m < hiN m

/-- **The prologue**: the saves pushed, the frame aligned. -/
theorem toAt8 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (At8 k m) ⟨m, Host.addrOf k⟩ := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hl := hg.lo; have hh := hg.hi
  let E := Env.ofMachine m [(SA m, 40)] (fun _ => 0) 0
  have hmS : Mapped m.dmem (SA m) 40 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hnS : NoWrap (SA m) 40 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (sa32 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hbp⟩, hdi⟩, hsi⟩, hdx⟩, hsv⟩, hk2⟩, hk3⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside m.dmem st'.data.dmem (InRange (SA m + BitVec.ofNat 64 0) (32 - 0)) :=
    hm'.sameOutside_range hwf hww (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hnS.mono (by decide)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf
  refine ⟨hpc', ?_, hm'.regs .rdi _ hdi, hm'.regs .rsi _ hsi, hm'.regs .rdx _ hdx,
    fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr)), ⟨?_, fun i hi => ?_,
    fun r hr => hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 r hr)), hm'.df, hm'.kept hwf, hf.mono fun p h => ?_⟩⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 544) = _
    rw [show (Sym.ptr 0 0).eval E = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, and_m32, g_add hg (by decide), hg.g, hsa, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  · exact (hm'.regs .rbp _ hbp).trans (eval_ptr rfl 24)
  · rw [hm'.word hwf (r := 0) (sz := 40) (by rw [hr]; rfl) rfl (by omega)]
    have := beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega))
    rw [this]
    rfl
  · rw [inRange_iff (by omega)] at h
    omega

/-- The frame's and the saves' environment, with `self` and the output. -/
abbrev EB (m d : MachineData) : Env :=
  Env.ofMachine d [(G m, 576), (SA m, 40), (selfOf m, 56), (outOf m, 128)] (fun _ => 0) 0

theorem wf_EB {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) : (EB m d).WF := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have sK := hpre.sK; have oK := hpre.oK; have s0 := hpre.sNw; have o0 := hpre.oNw
  unfold Apart at sK oK
  unfold NoWrap at s0 o0
  have a1 : Apart (G m) 576 (SA m) 40 := by unfold Apart; omega
  have a2 : Apart (G m) 576 (selfOf m) 56 := by unfold Apart; omega
  have a3 : Apart (G m) 576 (outOf m) 128 := by unfold Apart; omega
  have a4 : Apart (SA m) 40 (selfOf m) 56 := by unfold Apart; omega
  have a5 : Apart (SA m) 40 (outOf m) 128 := by unfold Apart; omega
  have m0 : Mapped d.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  have m1 : Mapped d.dmem (SA m) 40 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  have n1 : NoWrap (SA m) 40 := by unfold NoWrap; omega
  exact Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, ⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩
    (by simp [a1, a2, a3, a4, a5, hpre.sO])

theorem match_EB {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At8 k m st) :
    Match (EB m st.data) SB st.data := by
  have hg := geo hpre.kLo hpre.kNw
  have hgg := hg.g; have hl := hg.lo
  have h0 : Match (EB m st.data) (init [576, 40, 56, 128] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 24), (.rsi, .ptr 2 0),
      (.rdi, .ptr 3 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm,
      hA.fx.rbp.trans (eval_ptr rfl 24).symm, hA.rsi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hA.rdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlign (r := 0) (k := 5) ?_).withAlign (r := 3) (k := 5) ?_
  · rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
  · rw [Env.base_eq (b := outOf m) (n := 128) rfl]; exact hpre.oAl

omit [Host] in
/-- The frame's bytes are the stack's: what `Fx.frame` covers. -/
theorem fr_G {m : MachineData} (hg : Geo m) {p : BitVec 64} {o n : Nat} (hon : o + n ≤ 576)
    (h : InRange (G m + BitVec.ofNat 64 o) n p) : (T m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat := by
  have := hg.g; have := hg.t; have := hg.sa; have := hg.lo; have := hg.hi
  rw [inRange_iff (by rw [g_add hg (by omega)]; omega), g_add hg (by omega)] at h
  omega


/-- What every point keeps carries over writes below the saves. -/
theorem fx_step {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fx m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → (T m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hcs : ∀ r ∈ kept2, st'.data.regs.get64 r = st.data.regs.get64 r) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fx m st' := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have hl := hg.lo; have hh := hg.hi
  refine ⟨hrbp.trans hF.rbp, fun i hi => ?_, fun r hr => (hcs r hr).trans (hF.cs r hr), hdf.trans hF.df,
    hF.kept.trans hk, (hF.frame.trans hf).mono fun p h => h.elim id fun h => ⟨(hX p h).1, by have := (hX p h).2; omega⟩⟩
  rw [hf.word fun j hj h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by rw [sa_add hg (by omega)]; omega), sa_add hg (by omega)] at this
    omega]
  exact hF.sv i hi

/-- Back from `partial`: the values in the frame. -/
structure At51 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 51)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  r14 : st.data.regs.get64 .r14 = hv m 0
  r15 : st.data.regs.get64 .r15 = hv m 1
  rbx : st.data.regs.get64 .rbx = outOf m
  fx : Fx m st
  lo : ∀ e < 8, ∀ h < 2, word st.data.dmem (G m + BitVec.ofNat 64 (32 + 16 * e + 8 * h)) = lv m e h
  lt : blkOf m < hiN m

/-- Eight values left. -/
structure At26 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (atOf m)
  rdx : st.data.regs.get64 .rdx = wS m 16
  rsi : st.data.regs.get64 .rsi = wS m 8
  r14 : st.data.regs.get64 .r14 = hv m 0
  r15 : st.data.regs.get64 .r15 = hv m 1
  rdi : st.data.regs.get64 .rdi = outOf m
  fx : Fx m st
  ge : 8 ≤ loN m - atOf m
  rd : Rd m
  lt : blkOf m < hiN m

omit [Host] in
theorem at_le {m : MachineData} (h1 : 1 ≤ loN m) : atOf m + 1 ≤ loN m := by
  unfold atOf loN at *
  rw [BitVec.toNat_and]
  have h := Nat.and_le_left (n := (wS m 16 + BitVec.ofNat 64 18446744073709551615).toNat) (m := (kbOf m).toNat)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  have := (wS m 16).isLt
  omega

omit [Host] in
theorem toNat_at {m : MachineData} (h : 1 ≤ loN m) : (BitVec.ofNat 64 (atOf m)).toNat = atOf m := by
  have := at_le h; have := (wS m 16).isLt
  unfold loN at *
  rw [BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem toNat_n {m : MachineData} (h : 1 ≤ loN m) : (BitVec.ofNat 64 (loN m - atOf m)).toNat = loN m - atOf m := by
  have := at_le h; have := (wS m 16).isLt
  unfold loN at *
  rw [BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- `at`, as the binary masks it. -/
theorem atS_eval [Labels] (E : Env) {x a : BitVec 64} (hl : (Sym.load 1 16 8).eval E = x) (ha : E.regs .rax = a) :
    atS.eval E = (x + BitVec.ofNat 64 18446744073709551615) &&& a := by
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 ((Sym.load 1 16 8).eval E) (BitVec.ofNat 64 18446744073709551615))
    (E.regs .rax) = _
  rw [hl, ha]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **Past the high table's bound check**: the zero output returned, or in the table. -/
theorem stepB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At8 k m st) :
    Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ At14 k m st') st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have sK := hpre.sK; have oK := hpre.oK; have s0 := hpre.sNw; have o0 := hpre.oNw
  unfold Apart at sK oK
  unfold NoWrap at s0 o0
  have hwf := wf_EB hpre hA.fx.kept
  have hm := match_EB hpre hA
  have hok := wB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hsv0⟩, hk20⟩, hz0⟩, hww0⟩, hr0⟩, hax1⟩, h81⟩, hsi1⟩, hdi1⟩, hsp1⟩, hbp1⟩, hk1⟩,
    hmem1⟩ := hok
  -- `self`'s bytes and words are `m`'s.
  have hsw : ∀ o, o + 8 ≤ 56 → (Sym.load 2 o 8).eval (EB m st.data) = wS m o := fun o ho => by
    show (EB m st.data).load 2 o 8 = _
    rw [load_eq (r := 2) rfl (hpre.sMap.of_kept hA.fx.kept) ho, hA.fx.frame.word fun i hi => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]; omega]
    rfl
  have hlb : (Sym.load 2 48 1).eval (EB m st.data) = BitVec.ofNat 64 (lbOf m) := by
    rw [eval_load1 (r := 2) rfl, hA.fx.frame _ fun h => by
      obtain ⟨h1, h2⟩ := h
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2; omega]
    rfl
  have hblk : blkS.eval (EB m st.data) = (kbOf m).ushiftRight (lbOf m) := by
    rw [blkS_eval _ hpre.lb hlb]
    show (st.data.regs.get64 .rdx <<< 3).ushiftRight _ = _
    rw [hA.rdx]
    rfl
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 blkS (.load 2 40 8))).eval (EB m st.data) = b →
      (b = true ↔ ¬blkOf m < hiN m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hblk, hsw 40 (by decide)] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    rfl
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The zero output.
    have hge := (hcond _ hc.1).mp rfl
    have hfw : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (128 - 0)) :=
      hm'.sameOutside_range hwf hww0 (r := 3) (sz := 128) (lo := 0) (hi := 128) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hfw
    have hlS : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval (EB m st.data) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl ((mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.fx.kept) ho
    have hret : word st.data.dmem (SA m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by
      rw [sa32]
      exact hA.fx.frame.word fun i hi => by
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval (EB m st.data)) := hpc'
    refine ⟨by rw [hpc0, hlS 32 (by decide), hret]; rfl, ?_, fun h => absurd h hge, fun _ q hq => ?_, ?_, ?_⟩
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp0]
      refine (eval_ptr (env := EB m st.data) (r := 1) (sz := 40) rfl 40).trans ?_
      rw [show (40 : Nat) = 32 + 8 from rfl, add_ofNat_add, sa32]
    · rw [hm'.word hwf (r := 3) (sz := 128) (by rw [hr0]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hz0 q (List.mem_range.mpr hq)), zS_eval]
    · refine (hA.fx.frame.trans hfw).mono fun p h => ?_
      rcases h with h | h
      · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
      · exact .inl h
    · refine ⟨fun r hr => ?_, hA.fx.kept.trans (hm'.kept hwf), hm'.df.trans hA.fx.df⟩
      have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp ∨ r ∈ kept2 := by
        cases r <;> simp_all [calleeSaved, kept2]
      have hsv := fun i (hi : i < 4) => beq_iff_eq.mp (List.all_eq_true.mp hsv0 i (by simp; omega))
      rcases hcases with rfl | rfl | rfl | rfl | hmem
      · rw [hm'.regs .rbx _ (hsv 0 (by decide)), hlS 0 (by decide)]; exact hA.fx.sv 0 (by decide)
      · rw [hm'.regs .r14 _ (hsv 1 (by decide)), hlS 8 (by decide)]; exact hA.fx.sv 1 (by decide)
      · rw [hm'.regs .r15 _ (hsv 2 (by decide)), hlS 16 (by decide)]; exact hA.fx.sv 2 (by decide)
      · rw [hm'.regs .rbp _ (hsv 3 (by decide)), hlS 24 (by decide)]; exact hA.fx.sv 3 (by decide)
      · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk20 r hmem))).trans (hA.fx.cs r hmem)
  · -- In the table.
    have hlt : blkOf m < hiN m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem1
    refine ⟨hpc', (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32), ?_, (hm'.regs .r8 _ h81).trans hblk,
      (hm'.regs .rdi _ hdi1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .rsi _ hsi1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      fun r hr => ?_, ⟨(hm'.regs .rbp _ hbp1).trans (eval_ptr rfl 24), fun i hi => by rw [hd]; exact hA.fx.sv i hi,
        fun r hr => ?_, hm'.df.trans hA.fx.df, hd ▸ hA.fx.kept, hd ▸ hA.fx.frame⟩, hlt⟩
    · rw [hm'.regs .rax _ hax1, kbS_eval]
      show st.data.regs.get64 .rdx <<< 3 = _
      rw [hA.rdx]
      rfl
    · have hr' : r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp
      exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 r hr'))).trans (hA.k3 r hr)
    · have hr' : r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] := by
        simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl <;> simp
      exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 r hr'))).trans (hA.fx.cs r hr)


/-- A word of a range apart from the stack is `m`'s. -/
theorem keepW {m : MachineData} (hpre : Pre m) {st : MachineState} (hF : Fx m st) {a : BitVec 64} {n o : Nat}
    (hap : Apart a n (T m) 776) (hnw : NoWrap a n) (ho : o + 8 ≤ n) :
    word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hl := hg.lo; have hh := hg.hi
  unfold Apart at hap
  unfold NoWrap at hnw
  exact hF.frame.word fun i hi h => by
    obtain ⟨h1, h2⟩ := h
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

omit [Host] in
theorem sub_nat (x : BitVec 64) {a : Nat} (h : a ≤ x.toNat) : x - BitVec.ofNat 64 a = BitVec.ofNat 64 (x.toNat - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := x.isLt
  omega

omit [Host] in
theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

/-- The high value's environment. -/
abbrev EC (m d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(G m, 576), (selfOf m, 56), (hiE m, 16)] (fun _ => 0) ret

theorem wf_EC {m : MachineData} (hpre : Pre m) (hrd : Rd m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (ret : BitVec 64) : (EC m d ret).WF := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have sK := hpre.sK; have hK := hrd.hK
  unfold Apart at sK hK
  have a1 : Apart (G m) 576 (selfOf m) 56 := by unfold Apart; omega
  have a2 : Apart (G m) 576 (hiE m) 16 := by unfold Apart; omega
  have m0 : Mapped d.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  exact Env.wf_of ⟨⟨m0, n0⟩, ⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨hrd.hMap.of_kept hk, hrd.hNw⟩, trivial⟩
    (by simp [a1, a2, hrd.hS.symm])


omit [Host] in
theorem shl4' (x : BitVec 64) : x <<< 4 = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `partial`'s precondition at its call. -/
theorem partPre {m : MachineData} (hpre : Pre m) (hrd : Rd m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hdi : d.regs.get64 .rdi = G m + BitVec.ofNat 64 32) (hsi : d.regs.get64 .rsi = wS m 8)
    (hdx : d.regs.get64 .rdx = wS m 16) (hcx : d.regs.get64 .rcx = BitVec.ofNat 64 (atOf m))
    (h8 : d.regs.get64 .r8 = BitVec.ofNat 64 (loN m - atOf m)) (hsp : rspOf d = G m + BitVec.ofNat 64 24)
    (hn : loN m - atOf m ≤ 7) : Partial16.Pre d := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have hat := at_le hrd.lN
  have hlt : loN m - atOf m < 2 ^ 64 := by have := (wS m 16).isLt; unfold loN; omega
  have hnN : Partial16.nOf d = loN m - atOf m := by
    unfold Partial16.nOf; rw [h8, toNat_n hrd.lN]
  have hnL : nLo m = loN m - atOf m := Nat.min_eq_right (by omega)
  have hval : Partial16.valOf d = loE m := by
    unfold Partial16.valOf loE
    rw [hsi, hcx, shl4', toNat_at hrd.lN]
  have hzn : Partial16.zoneOf d = G m - BitVec.ofNat 64 128 := by
    unfold Partial16.zoneOf; rw [hsp]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hz : (G m - BitVec.ofNat 64 128).toNat = (G m).toNat - 128 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have g24 := g_add hg (o := 24) (by decide)
  have g32 := g_add hg (o := 32) (by decide)
  have lK := hrd.lK; have l0 := hrd.lNw
  unfold Apart at lK
  unfold NoWrap at l0
  rw [hnL] at lK l0
  refine ⟨by rw [hnN]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Partial16.iOf Partial16.lenOf
    rw [hnN, hcx, hdx, toNat_at hrd.lN]
    unfold loN at hat ⊢; omega
  · rw [hsp, g24]; omega
  · rw [hsp, g24]; omega
  · unfold Partial16.outOf; rw [hdi]; exact (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  · unfold Partial16.outOf; rw [hdi]; unfold NoWrap; omega
  · rw [hzn]; exact (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  · rw [hzn]; unfold NoWrap; omega
  · rw [hval, hnN, ← hnL]; exact hrd.lMap.of_kept hk
  · rw [hval, hnN, ← hnL]; exact hrd.lNw
  · unfold Partial16.outOf; rw [hdi, hzn]; unfold Apart; omega
  · unfold Partial16.outOf; rw [hdi, hval, hnN]; unfold Apart; omega
  · rw [hzn, hval, hnN]; unfold Apart; omega

/-- **In the high table**: the high value read; fewer than eight values left, `partial`'s; else on to the load. -/
theorem stepC {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial16.Pre Partial16.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At14 k m st) :
    Eventually (step1 Host.exe) (fun st' => At51 k m st' ∨ At26 k m st') st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have hrd := hpre.rd hA.lt
  have hat := at_le hrd.lN
  have hwf := wf_EC hpre hrd hA.fx.kept (Host.addrOf (k + 51)).toBitVec
  let E := EC m st.data (Host.addrOf (k + 51)).toBitVec
  have hsw : ∀ o, o + 8 ≤ 56 → (Sym.load 1 o 8).eval E = wS m o := fun o ho =>
    (load_eq (r := 1) rfl (hpre.sMap.of_kept hA.fx.kept) ho).trans (keepW hpre hA.fx hpre.sK hpre.sNw ho)
  have hhw : ∀ o, o + 8 ≤ 16 → (Sym.load 2 o 8).eval E = word m.dmem (hiE m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 2) rfl (hrd.hMap.of_kept hA.fx.kept) ho).trans (keepW hpre hA.fx hrd.hK hrd.hNw ho)
  have hm : Match E SC st.data := by
    have h0 : Match E (init [576, 56, 16] [(.rsp, .ptr 0 32), (.rsi, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm,
        hA.rsi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
    · show BinOp.apply .add .W64 ((Sym.load 1 32 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r8)
        (BitVec.ofNat 64 4)) = _
      rw [hsw 32 (by decide), hA.r8, shl4, Env.base_eq (b := hiE m) (n := 16) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
  have hok := wC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi0, hsi0⟩, hdx0⟩, hcx0⟩, h80⟩, h140⟩, h150⟩, hbx0⟩, hsp0⟩, hk0⟩, hww0⟩, hr0⟩,
    hcx1⟩, hdx1⟩, hsi1⟩, h141⟩, h151⟩, hsp1⟩, hk1⟩, hmem1⟩ := hok
  have hatS : atS.eval E = BitVec.ofNat 64 (atOf m) := by
    rw [atS_eval E (hsw 16 (by decide)) hA.rax]
    apply BitVec.eq_of_toNat_eq
    unfold atOf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hr8 : (Sym.bin .sub .W64 (.load 1 16 8) atS).eval E = BitVec.ofNat 64 (loN m - atOf m) := by
    show BinOp.apply .sub .W64 ((Sym.load 1 16 8).eval E) (atS.eval E) = _
    rw [hsw 16 (by decide), hatS]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact sub_nat _ (by unfold loN at hat; omega)
  have hcond : ∀ b : Bool, ((SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 16 8) atS) (.lit 7)).or
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 16 8) atS) (.lit 7))).eval E = b →
      (b = true ↔ loN m - atOf m ≤ 7) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hr8] at hb
    rw [← hb]
    have hl7 : loN m - atOf m < 2 ^ 64 := by have := (wS m 16).isLt; unfold loN; omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [show (Sym.lit 7).eval E = BitVec.ofNat 64 7 from rfl]
    constructor
    · rintro (h | h)
      · simp only [BitVec.toNat_ofNat, Width.bits] at h; omega
      · have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
    · intro h
      rcases Nat.lt_or_ge (loN m - atOf m) 7 with h' | h'
      · exact .inl (by simp only [BitVec.toNat_ofNat, Width.bits]; omega)
      · exact .inr (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
  refine walk_then hp wC hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- `partial`.
    have hn := (hcond _ hc.1).mp rfl
    have hk1 : Kept m.dmem st1.data.dmem := hA.fx.kept.trans (hm1.kept hwf)
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp0).trans (eval_ptr rfl 24)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (32 - 24)) :=
      hm1.sameOutside_range hwf hww0 (r := 0) (sz := 576) (lo := 24) (hi := 32) rfl
        (by unfold NoWrap; omega) (by decide)
    have hpreP := partPre hpre hrd hk1 ((hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 32))
      ((hm1.regs .rsi _ hsi0).trans (hsw 8 (by decide))) ((hm1.regs .rdx _ hdx0).trans (hsw 16 (by decide)))
      ((hm1.regs .rcx _ hcx0).trans hatS) ((hm1.regs .r8 _ h80).trans hr8) hsp1 hn
    have hcs1 : ∀ r ∈ [Reg64.rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr))
    have hfx1 := fx_step hpre hA.fx hf1 (fun p h => fr_G hg (by decide) h) (hcs1 .rbp (by simp))
      (fun r hr => hcs1 r (k2_sub r hr)) hm1.df (hm1.kept hwf)
    refine call_leaf hpc1 hpart hpreP fun st2 hpc2 hsp2 hQ => .done _ (.inl ?_)
    obtain ⟨hw, hf2, hsv2⟩ := hQ
    have hval : Partial16.valOf st1.data = loE m := by
      unfold Partial16.valOf loE
      rw [(hm1.regs .rsi _ hsi0).trans (hsw 8 (by decide)), (hm1.regs .rcx _ hcx0).trans hatS, shl4',
        toNat_at hrd.lN]
    have hout : Partial16.outOf st1.data = G m + BitVec.ofNat 64 32 := (hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 32)
    have hnN : Partial16.nOf st1.data = loN m - atOf m := by
      unfold Partial16.nOf
      rw [(hm1.regs .r8 _ h80).trans hr8, toNat_n hrd.lN]
    have hzn : Partial16.zoneOf st1.data = G m - BitVec.ofNat 64 128 := by
      unfold Partial16.zoneOf; rw [hsp1]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hout, hzn] at hf2
    rw [hout, hval, hnN] at hw
    have hz : (G m - BitVec.ofNat 64 128).toNat = (G m).toNat - 128 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfx2 := fx_step hpre hfx1 hf2 (fun p h => by
      rcases h with h | h
      · exact fr_G hg (by decide) h
      · rw [inRange_iff (by rw [hz]; omega), hz] at h; omega)
      (hsv2.1 .rbp rfl) (fun r hr => hsv2.1 r (k2_cs r hr)) hsv2.2.2 hsv2.2.1
    refine ⟨hpc2, hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), (hsv2.1 .r14 rfl).trans
      ((hm1.regs .r14 _ h140).trans (hhw 0 (by decide))), (hsv2.1 .r15 rfl).trans
      ((hm1.regs .r15 _ h150).trans (hhw 8 (by decide))), (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hbx0).trans hA.rdi),
      hfx2, fun e he h hh2 => ?_, hA.lt⟩
    have hq := hw (2 * e + h) (by omega)
    rw [← add_ofNat_add, show 32 + 8 * (2 * e + h) = 32 + 16 * e + 8 * h by omega] at hq
    rw [hq]
    unfold lv
    by_cases hin : atOf m + e < loN m
    · simp only [show 2 * e + h < 2 * (loN m - atOf m) by omega, hin, ↓reduceIte]
      rw [show 8 * (2 * e + h) = 16 * e + 8 * h by omega]
      have hnL : nLo m = loN m - atOf m := Nat.min_eq_right (by omega)
      exact keepW hpre hfx1 hrd.lK hrd.lNw (by rw [hnL]; omega)
    · simp only [show ¬(2 * e + h < 2 * (loN m - atOf m)) by omega, hin, ↓reduceIte]
  · -- Eight values left.
    have hge : 8 ≤ loN m - atOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem1
    have hc1 : ∀ r ∈ [Reg64.rbp, .rbx, .rdi, .r12, .r13], st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk1 r hr))
    refine ⟨hpc', (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32), (hm'.regs .rcx _ hcx1).trans hatS,
      (hm'.regs .rdx _ hdx1).trans (hsw 16 (by decide)), (hm'.regs .rsi _ hsi1).trans (hsw 8 (by decide)),
      (hm'.regs .r14 _ h141).trans (hhw 0 (by decide)), (hm'.regs .r15 _ h151).trans (hhw 8 (by decide)),
      (hc1 .rdi (by simp)).trans hA.rdi, ⟨(hc1 .rbp (by simp)).trans hA.fx.rbp, fun i hi => by rw [hd]; exact hA.fx.sv i hi,
        fun r hr => (hc1 r (k2_sub5 r hr)).trans (hA.fx.cs r hr), hm'.df.trans hA.fx.df, hd ▸ hA.fx.kept,
        hd ▸ hA.fx.frame⟩, hge, hrd, hA.lt⟩

/-- At `mul_unreduced`'s entry: the values and the splat in the frame, the output in RBX. -/
structure AtM (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label mulL
  ret : retOf st.data = Host.addrOf (k + 66)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 24
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 288
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 32
  rdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 160
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 288
  rbx : st.data.regs.get64 .rbx = outOf m
  fx : Fx m st
  lo : ∀ e < 8, ∀ h < 2, word st.data.dmem (G m + BitVec.ofNat 64 (32 + 16 * e + 8 * h)) = lv m e h
  spl : ∀ j < 16, word st.data.dmem (G m + BitVec.ofNat 64 (160 + 8 * j)) = hv m (j % 2)
  lt : blkOf m < hiN m

/-- Back from `reduce`: the output written. -/
structure At69 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 24
  sv : ∀ i < 4, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
    m.regs.get64 ([Reg64.rbx, .r14, .r15, .rbp].getD i .rax)
  cs : ∀ r ∈ kept2, st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (outOf m) 128 p ∨
    ((T m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 32))
  out : ∀ e < 8, ∀ c < 2, word st.data.dmem (outOf m + BitVec.ofNat 64 (16 * e + 8 * c)) =
    mulE (lv m e 0) (lv m e 1) (hv m 0) (hv m 1) c
  lt : blkOf m < hiN m

/-- `mul_unreduced`'s precondition at its call. -/
theorem mulPre {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : AtM k m st) :
    MulUnreduced.Pre st.data := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have g24 := g_add hg (o := 24) (by decide)
  have g32 := g_add hg (o := 32) (by decide)
  have g160 := g_add hg (o := 160) (by decide)
  have g288 := g_add hg (o := 288) (by decide)
  have hmT : ∀ o n', o + n' ≤ 576 → Mapped st.data.dmem (G m + BitVec.ofNat 64 o) n' := fun o n' h =>
    (mapped_sub hpre.kMap hpre.kNw (by rw [g_add hg (by omega)]; omega)
      (by rw [g_add hg (by omega)]; omega)).of_kept hA.fx.kept
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold MulUnreduced.selfOf; rw [hA.rsi]; exact hmT 32 128 (by decide)
  · unfold MulUnreduced.selfOf; rw [hA.rsi]; unfold NoWrap; omega
  · unfold MulUnreduced.rhsOf; rw [hA.rdx]; exact hmT 160 128 (by decide)
  · unfold MulUnreduced.rhsOf; rw [hA.rdx]; unfold NoWrap; omega
  · unfold MulUnreduced.outOf; rw [hA.rdi]; exact hmT 288 256 (by decide)
  · unfold MulUnreduced.outOf; rw [hA.rdi]; unfold NoWrap; omega
  · rw [hA.rsp]; exact hmT 24 8 (by decide)
  · rw [hA.rsp]; unfold NoWrap; omega
  · unfold MulUnreduced.selfOf; rw [hA.rsi, g32, hgg]; omega
  · unfold MulUnreduced.rhsOf; rw [hA.rdx, g160, hgg]; omega
  · unfold MulUnreduced.outOf; rw [hA.rdi, g288, hgg]; omega
  · unfold MulUnreduced.selfOf MulUnreduced.rhsOf; rw [hA.rsi, hA.rdx]; unfold Apart; omega
  · unfold MulUnreduced.selfOf MulUnreduced.outOf; rw [hA.rsi, hA.rdi]; unfold Apart; omega
  · unfold MulUnreduced.selfOf; rw [hA.rsi, hA.rsp]; unfold Apart; omega
  · unfold MulUnreduced.rhsOf MulUnreduced.outOf; rw [hA.rdx, hA.rdi]; unfold Apart; omega
  · unfold MulUnreduced.rhsOf; rw [hA.rdx, hA.rsp]; unfold Apart; omega
  · unfold MulUnreduced.outOf; rw [hA.rdi, hA.rsp]; unfold Apart; omega

/-- `reduce`'s precondition at its call. -/
theorem redPre {m : MachineData} (hpre : Pre m) {st : MachineState} (hF : Fx m st)
    (hsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 288) (hdi : st.data.regs.get64 .rdi = outOf m)
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 24) : AccReduce.Pre st.data := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have g24 := g_add hg (o := 24) (by decide)
  have g288 := g_add hg (o := 288) (by decide)
  have oK := hpre.oK; have gK := hpre.gK; have gO := hpre.gO; have g0 := hpre.gNw
  unfold Apart at oK gK gO
  unfold NoWrap at g0
  have hgw : ∀ o, o + 8 ≤ 16 → word st.data.dmem (AccReduce.T + BitVec.ofNat 64 o) = word m.dmem (AccReduce.T + BitVec.ofNat 64 o) :=
    fun o ho => keepW hpre hF hpre.gK hpre.gNw ho
  have hmT : ∀ o n', o + n' ≤ 576 → Mapped st.data.dmem (G m + BitVec.ofNat 64 o) n' := fun o n' h =>
    (mapped_sub hpre.kMap hpre.kNw (by rw [g_add hg (by omega)]; omega)
      (by rw [g_add hg (by omega)]; omega)).of_kept hF.kept
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.gMap.of_kept hF.kept, hpre.gNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AccReduce.accOf; rw [hsi]; exact hmT 288 256 (by decide)
  · unfold AccReduce.accOf; rw [hsi]; unfold NoWrap; omega
  · unfold AccReduce.outOf; rw [hdi]; exact hpre.oMap.of_kept hF.kept
  · unfold AccReduce.outOf; rw [hdi]; exact hpre.oNw
  · rw [hsp]; exact hmT 24 8 (by decide)
  · rw [hsp]; unfold NoWrap; omega
  · rw [show AccReduce.T = AccReduce.T + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hgw 0 (by decide),
      BitVec.add_zero]; exact hpre.g0
  · rw [hgw 8 (by decide)]; exact hpre.g1
  · unfold AccReduce.accOf; rw [hsi, g288, hgg]; omega
  · unfold AccReduce.outOf; rw [hdi]; exact hpre.oAl
  · unfold AccReduce.accOf AccReduce.outOf; rw [hsi, hdi]; unfold Apart; omega
  · unfold AccReduce.accOf; rw [hsi, hsp]; unfold Apart; omega
  · unfold AccReduce.accOf; rw [hsi]; unfold Apart; omega
  · unfold AccReduce.outOf; rw [hdi, hsp]; unfold Apart; omega
  · unfold AccReduce.outOf; rw [hdi]; unfold Apart; omega
  · rw [hsp]; unfold Apart; omega



/-- **The product**: `mul_unreduced` of the values and the splat, then `reduce` into the output. -/
theorem mulCall {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (hA : AtM k m st) : Eventually (step1 Host.exe) (At69 k m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have oK := hpre.oK
  unfold Apart at oK
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 66) ⟨hA.pc, hA.ret⟩ hmul
    (mulPre hpre hA) fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  unfold MulUnreduced.outOf at hout hfQ
  rw [hA.rdi] at hout hfQ
  have hfx2 := fx_step hpre hA.fx hfQ (fun p h => fr_G hg (by decide) h) (hsvQ.1 .rbp rfl)
    (fun r hr => hsvQ.1 r (k2_cs r hr)) hsvQ.2.2 hsvQ.2.1
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 32 := hsp2.trans (by rw [hA.rsp, BitVec.add_assoc]; rfl)
  let EF := Env.ofMachine st2.data [(G m, 576)] (fun _ => 0) (Host.addrOf (k + 69)).toBitVec
  have m0 : Mapped st2.data.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hfx2.kept
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  have hwf : EF.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EF SD st2.data := by
    have h0 : Match EF (init [576] [(.rsp, .ptr 0 32)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
  have hok := wF_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hdi3, hsi3⟩, hsp3⟩, hk3⟩, hww3⟩, hr3⟩ := hok
  refine walk_then hp wF hwf (by walk_ret) hpc2 hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (G m + BitVec.ofNat 64 24) (32 - 24)) :=
    hm3.sameOutside_range hwf hww3 (r := 0) (sz := 576) (lo := 24) (hi := 32) rfl (n0.mono (by decide)) (by decide)
  have hc3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st3.data.regs.get64 r = st2.data.regs.get64 r :=
    fun r hr => hm3.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 r hr))
  have hfx3 := fx_step hpre hfx2 hf3 (fun p h => fr_G hg (by decide) h) (hc3 .rbp (by simp))
    (fun r hr => hc3 r (k2_sub6 r hr))
    hm3.df (hm3.kept hwf)
  have hdi' : st3.data.regs.get64 .rdi = outOf m :=
    (hm3.regs .rdi _ hdi3).trans ((hsvQ.1 .rbx rfl).trans hA.rbx)
  have hsi' : st3.data.regs.get64 .rsi = G m + BitVec.ofNat 64 288 :=
    (hm3.regs .rsi _ hsi3).trans ((hsvQ.1 .r14 rfl).trans hA.r14)
  have hsp' : rspOf st3.data = G m + BitVec.ofNat 64 24 := (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 24)
  refine call_leaf hpc3 hred (redPre hpre hfx3 hsi' hdi' hsp') fun st4 hpc4 _ hQ2 => .done _ ?_
  obtain ⟨hw4, hf4, hsv4⟩ := hQ2
  unfold AccReduce.outOf at hw4 hf4
  rw [hdi'] at hw4 hf4
  refine ⟨hpc4, (hsv4.1 .rbp rfl).trans hfx3.rbp, fun i hi => ?_, fun r hr => (hsv4.1 r (k2_cs r hr)).trans (hfx3.cs r hr),
    hsv4.2.2.trans hfx3.df, hfx3.kept.trans hsv4.2.1, (hfx3.frame.trans hf4).mono fun p h => h.elim .inr .inl,
    fun e he c hc => ?_, hA.lt⟩
  · rw [hf4.word fun j hj h => by
      rw [inRange_iff hpre.oNw] at h
      rw [toNat_add_ofNat _ _ (by rw [sa_add hg (by omega)]; omega), sa_add hg (by omega)] at h
      omega]
    exact hfx3.sv i hi
  · rw [hw4 e he c hc]
    unfold mulE AccReduce.accW AccReduce.accOf
    rw [hsi']
    have ha : ∀ i < 2, MulUnreduced.aW st.data e i = lv m e i := fun i hi => by
      unfold MulUnreduced.aW MulUnreduced.selfOf
      rw [hA.rsi, ← add_ofNat_add, show 32 + (16 * e + 8 * i) = 32 + 16 * e + 8 * i by omega]
      exact hA.lo e he i hi
    have hb : ∀ i < 2, MulUnreduced.bW st.data e i = hv m i := fun i hi => by
      unfold MulUnreduced.bW MulUnreduced.rhsOf
      rw [hA.rdx, ← add_ofNat_add, show 160 + (16 * e + 8 * i) = 160 + 8 * (2 * e + i) by omega,
        hA.spl _ (by omega), show (2 * e + i) % 2 = i by omega]
    have hacc : ∀ h < 2, word st3.data.dmem (G m + BitVec.ofNat 64 288 +
        BitVec.ofNat 64 (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h)) =
        (kar c (lv m e 0) (lv m e 1) (hv m 0) (hv m 1)).extractLsb' (64 * h) 64 := fun h hh2 => by
      rw [hf3.word fun j hj hin => by
        rw [inRange_iff (by rw [g_add hg (by decide)]; omega), g_add hg (by decide), ← add_ofNat_add,
          g3 hg (by omega)] at hin
        omega, hout e he c hc h hh2, ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]
    rw [hacc 0 (by decide), hacc 1 (by decide)]



omit [Host] in
theorem add7_lt (x y : BitVec 64) (h : x.toNat + 7 < y.toNat) : (BinOp.apply .add .W64 x (BitVec.ofNat 64 7)).toNat < y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := y.isLt
  omega

/-- The splat's words: the high value's, alternating. -/
theorem splW {m : MachineData} {d : MachineData} {R : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data)
    (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF) (hR : R[0]? = some (G m, 576)) (hS : S.regions[0]? = some 576)
    (hsp : ∀ j < 16, loadSym S.mem 0 (160 + 8 * j) 8 = splT j)
    (h14 : d.regs.get64 .r14 = hv m 0) (h15 : d.regs.get64 .r15 = hv m 1) :
    ∀ j < 16, word st'.data.dmem (G m + BitVec.ofNat 64 (160 + 8 * j)) = hv m (j % 2) := by
  intro j hj
  rw [hm.word hwf (r := 0) (sz := 576) hS hR (by omega), hsp j hj, splT_eval]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [h]; exact h14
  · rw [h]; exact h15

/-- **Eight values**: loaded into the frame, the splat, `mul_unreduced`'s call. -/
theorem stepC2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At26 k m st) :
    Eventually (step1 Host.exe) (AtM k m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  have hrd := hA.rd
  have hat := at_le hrd.lN
  have hge := hA.ge
  have hn8 : nLo m = 8 := Nat.min_eq_left hge
  have lK := hrd.lK; have l0 := hrd.lNw
  rw [hn8] at lK l0
  unfold Apart at lK
  unfold NoWrap at l0
  let E := Env.ofMachine st.data [(G m, 576), (loE m, 128)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have m0 : Mapped st.data.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.fx.kept
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  have m1 : Mapped st.data.dmem (loE m) 128 := by
    have := hrd.lMap.of_kept hA.fx.kept; rw [hn8] at this; exact this
  have a1 : Apart (G m) 576 (loE m) 128 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, by unfold NoWrap; omega⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SC2 st.data := by
    have h0 : Match E (init [576, 128] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .shl .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 4)) = _
      rw [hA.rsi, hA.rcx, shl4, toNat_at hrd.lN, Env.base_eq (b := loE m) (n := 128) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
  have hok := wC2_ok
  simp only [mulOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, h14⟩, hbx⟩, hsp⟩, hk⟩, hspl⟩, hlo⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wC2 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_,
    trivial⟩
  · -- The bound check: impossible with eight values left.
    exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rcx) (.lit 7)) (.reg .rdx))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
    apply h
    show (BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 7)).toNat < (st.data.regs.get64 .rdx).toNat
    rw [hA.rcx, hA.rdx]
    exact add7_lt _ _ (by rw [toNat_at hrd.lN]; unfold loN at hge hat; omega)
  · have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (288 - 24)) :=
      hm1.sameOutside_range hwf hww (r := 0) (sz := 576) (lo := 24) (hi := 288) rfl (n0.mono (by decide)) (by decide)
    have hc1 : ∀ r ∈ [Reg64.rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))
    have hfx := fx_step hpre hA.fx hf (fun p h => fr_G hg (by decide) h) (hc1 .rbp (by simp))
      (fun r hr => hc1 r (k2_sub r hr)) hm1.df (hm1.kept hwf)
    refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24), (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 288),
      (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 32), (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 160),
      (hm1.regs .r14 _ h14).trans (eval_ptr rfl 288), (hm1.regs .rbx _ hbx).trans hA.rdi, hfx, fun e he h hh2 => ?_,
      splW hm1 hwf rfl (by rw [hr]; rfl) (fun j hj => beq_iff_eq.mp (List.all_eq_true.mp hspl j
        (List.mem_range.mpr hj))) hA.r14 hA.r15, hA.lt⟩
    rw [show 32 + 16 * e + 8 * h = 32 + 8 * (2 * e + h) by omega,
      hm1.word hwf (r := 0) (sz := 576) (by rw [hr]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hlo (2 * e + h) (List.mem_range.mpr (by omega)))]
    show E.load 1 (8 * (2 * e + h)) 8 = _
    rw [load_eq (r := 1) rfl m1 (by omega), keepW hpre hA.fx hrd.lK hrd.lNw (by rw [hn8]; omega)]
    unfold lv
    simp only [show atOf m + e < loN m by omega, ↓reduceIte]
    rw [show 8 * (2 * e + h) = 16 * e + 8 * h by omega]

/-- **Back from `partial`**: the splat, `mul_unreduced`'s call. -/
theorem stepD {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At51 k m st) :
    Eventually (step1 Host.exe) (AtM k m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hgg := hg.g; have hl := hg.lo; have hh := hg.hi
  let E := Env.ofMachine st.data [(G m, 576)] (fun _ => 0) (Host.addrOf (k + 66)).toBitVec
  have m0 : Mapped st.data.dmem (G m) 576 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.fx.kept
  have n0 : NoWrap (G m) 576 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SD st.data := by
    have h0 : Match E (init [576] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := G m) (n := 576) rfl, hgg]; omega
  have hok := wD_ok
  simp only [mulOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, h14⟩, hbx⟩, hsp⟩, hk⟩, hspl⟩, hlo⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wD hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (288 - 24)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 576) (lo := 24) (hi := 288) rfl (n0.mono (by decide)) (by decide)
  have hc1 : ∀ r ∈ [Reg64.rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))
  have hfx := fx_step hpre hA.fx hf (fun p h => fr_G hg (by decide) h) (hc1 .rbp (by simp))
    (fun r hr => hc1 r (k2_sub r hr)) hm1.df (hm1.kept hwf)
  refine ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24), (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 288),
    (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 32), (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 160),
    (hm1.regs .r14 _ h14).trans (eval_ptr rfl 288), (hm1.regs .rbx _ hbx).trans hA.rbx, hfx, fun e he h hh2 => ?_,
    splW hm1 hwf rfl (by rw [hr]; rfl) (fun j hj => beq_iff_eq.mp (List.all_eq_true.mp hspl j
      (List.mem_range.mpr hj))) hA.r14 hA.r15, hA.lt⟩
  rw [show 32 + 16 * e + 8 * h = 32 + 8 * (2 * e + h) by omega,
    hm1.word hwf (r := 0) (sz := 576) (by rw [hr]; rfl) rfl (by omega),
    beq_iff_eq.mp (List.all_eq_true.mp hlo (2 * e + h) (List.mem_range.mpr (by omega)))]
  show E.load 0 (32 + 8 * (2 * e + h)) 8 = _
  rw [load_eq (r := 0) rfl m0 (by omega), show 32 + 8 * (2 * e + h) = 32 + 16 * e + 8 * h by omega]
  exact hA.lo e he h hh2

/-- **The epilogue**: the saves popped, the return. -/
theorem stepG {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At69 k m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  have hg := geo hpre.kLo hpre.kNw
  have hsa := hg.sa; have ht := hg.t; have hl := hg.lo; have hh := hg.hi
  have oK := hpre.oK
  unfold Apart at oK
  let E := Env.ofMachine st.data [(SA m, 40)] (fun _ => 0) 0
  have m0 : Mapped st.data.dmem (SA m) 40 := (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hA.kept
  have n0 : NoWrap (SA m) 40 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SG st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rbp.trans (eval_ptr rfl 24).symm, trivial⟩ trivial trivial trivial
  have hok := wG_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hsv⟩, hk2⟩, hmem⟩ := hok
  refine walk_then hp wG hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hlS : ∀ o, o + 8 ≤ 40 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl m0 ho
  have hret : word st.data.dmem (SA m + BitVec.ofNat 64 32) = word m.dmem (rspOf m) := by
    rw [sa32]
    exact hA.frame.word fun i hi h => by
      rcases h with h | h
      · rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at h; omega
      · rw [toNat_add_ofNat _ _ (by omega)] at h; omega
  have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval E) := hpc'
  have hsv' := fun i (hi : i < 4) => beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega))
  refine ⟨by rw [hpc0, hlS 32 (by decide), hret]; rfl, ?_, ⟨fun _ e he c hc => by rw [hd]; exact hA.out e he c hc,
    fun h => absurd hA.lt (by omega), (hd ▸ hA.frame).mono fun p h => h.elim .inl fun h =>
      .inr ((inRange_iff (by have := hpre.kNw; unfold NoWrap at this; omega)).mpr ⟨h.1, by omega⟩), ?_⟩⟩
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 40) rfl 40).trans ?_
    rw [show (40 : Nat) = 32 + 8 from rfl, add_ofNat_add, sa32]
  · refine ⟨fun r hr => ?_, hd ▸ hA.kept, hm'.df.trans hA.df⟩
    have hcases : r = .rbx ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp ∨ r ∈ kept2 := by
      cases r <;> simp_all [calleeSaved, kept2]
    rcases hcases with rfl | rfl | rfl | rfl | hmem
    · rw [hm'.regs .rbx _ (hsv' 0 (by decide)), hlS 0 (by decide)]; exact hA.sv 0 (by decide)
    · rw [hm'.regs .r14 _ (hsv' 1 (by decide)), hlS 8 (by decide)]; exact hA.sv 1 (by decide)
    · rw [hm'.regs .r15 _ (hsv' 2 (by decide)), hlS 16 (by decide)]; exact hA.sv 2 (by decide)
    · rw [hm'.regs .rbp _ (hsv' 3 (by decide)), hlS 24 (by decide)]; exact hA.sv 3 (by decide)
    · exact (hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 r hmem))).trans (hA.cs r hmem)

/-- **The contract**: placed anywhere, `lanes` returns the eight `eq` values. -/
theorem spec {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial16.Pre Partial16.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (toAt8 hp hpre) fun st hA => Eventually.bind (stepB hp hpre st hA) fun st1 h1 => ?_
  rcases h1 with hR | h14
  · exact .done _ hR
  refine Eventually.bind (stepC hp hpart hpre st1 h14) fun st2 h2 => ?_
  have hM : Eventually (step1 Host.exe) (AtM k m) st2 := h2.elim (stepD hp hpre st2) (stepC2 hp hpre st2)
  exact Eventually.bind hM fun st3 h3 => Eventually.bind (mulCall hp hmul hred hpre st3 h3) fun st4 h4 =>
    stepG hp hpre st4 h4


end

end

end X86.Pilot.SplitEqLanes
