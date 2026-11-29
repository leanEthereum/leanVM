module

public import X86.Pilot.MulUnreduced
public import X86.Pilot.FieldMul
public import X86.Pilot.XmulXAt
public import X86.Pilot.EndRun
public import X86.Pilot.LayerMulAdd
public import X86.Code.F.Field_dot
public meta import X86.Code.F.Field_dot
public meta import X86.Sym

/-!
# Pilot: `field::dot`, eight-lane products then a scalar tail

`dot(a, b)` (`crates/stable_prover/primitives/src/field/mod.rs`): zero if either slice is empty; else the lengths
equal (else `ud2`), the chunks of 8 accumulated unreduced by `F128x8::mul_unreduced` and reduced once (`Acc8::sum`),
then the rest added by `field::mul`. LTO passes `a` in RDI:RSI and `b` in RDX:RCX. The frame is aligned down to 32
bytes; the accumulators, the copied chunks and `mul_unreduced`'s output live there. The vector loop is cut after the
accumulators' spill, so its invariant is the frame's words.
-/

namespace X86.Pilot.FieldDot

open X86.Sym X86.Model X86.Code.F.Field_dot
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.XmulXAt (redX redX_eval)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)

@[expose] public section

def mulL : Label := "_RNvMs_NtNtNtCs6oLncNRssAI_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def fmL : Label := "_RNvNtCs6oLncNRssAI_17stable_primitives5field3mul"

/-- At the entry: the saves' area and the return address, 56 bytes from RSP - 48 (region 0). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- After the alignment: the frame from 32 below RSP (region 0, 32-byte aligned). -/
def SG : SState := (init [864] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- A chunk's addresses. -/
def aS : Sym := .bin .add .W64 (.reg .r14) (.reg .r12)
def bS : Sym := .bin .add .W64 (.reg .rbx) (.reg .r12)
/-- The vector loop's head: the frame, the chunks of `a` (1) and `b` (2). -/
def SL : SState := (((init [864, 128, 128] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias aS 1 0).withAlias bS 2 0
/-- The tail's elements, 8 above their addresses. -/
def eS : Sym := .bin .add .W64 (.reg .r14) (.reg .r13)
def fS : Sym := .bin .add .W64 (.reg .rbx) (.reg .r13)
def ST : SState := (((init [864, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias eS 1 8).withAlias fS 2 8
/-- The exit: the saves' area, RBP 40 into it. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [45, 155, 167] 10 SG
sym_walk wL := run code jumps [] 45 SL
sym_walk wR := run code jumps [45, 155, 167] 66 SG
sym_walk wT := run code jumps [] 155 ST
sym_walk wU := run code jumps [155, 167] 162 SG
sym_walk wX := run code jumps [] 167 SX

def kept6 : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

/-- RSP after the alignment, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 832)

/-- A lane of a `vpxor` of a register with itself: zero. -/
def isZW (s : Sym) : Bool :=
  match s with
  | .vlane (.un .low .W256 (.bin .xor .W128 v v')) _ => v == v'
  | _ => false

/-- Accumulator `p`'s slot (`mul_unreduced`'s output piece `p`: register `p / 2`, coefficient `p % 2`). -/
def sl (p : Nat) : Nat := [96, 160, 128, 224, 192, 288, 256, 64].getD p 0

/-- A slot's word with the output's XORed in. -/
def xpT (p w : Nat) : Sym := .bin .xor .W64 (.load 0 (sl p + 8 * w) 8) (.load 0 (576 + 32 * p + 8 * w) 8)

/-- Lane `w` of the coefficient-`c` sum of the four registers, as the binary XORs them. -/
def yT (c w : Nat) : Sym :=
  if c = 0 then .bin .xor .W64 (.bin .xor .W64 (xpT 2 w) (xpT 0 w)) (.bin .xor .W64 (xpT 4 w) (xpT 6 w))
  else .bin .xor .W64 (.bin .xor .W64 (xpT 3 w) (xpT 1 w)) (.bin .xor .W64 (xpT 5 w) (xpT 7 w))

/-- The two 128-bit lanes XORed. -/
def vT (c : Nat) : VSym :=
  .bin .xor .W128 (.lanes4 (yT c 2) (yT c 3) (.lit 0) (.lit 0)) (.lanes4 (yT c 0) (yT c 1) (yT c 2) (yT c 3))

/-- The zero accumulators' reduction (no chunks). -/
def zV (r : RegMm) : VSym := .bin .xor .W128 (.un (.extract128 1) .W256 (.bin .xor .W128 (.reg r) (.reg r)))
  (.bin .xor .W128 (.reg r) (.reg r))

/-- The tail's counter, `16 (n % 8)`. -/
def cntS (x : Sym) : Sym := .bin .shl .W32 (.bin .and .W64 x (.lit 7)) (.lit 4)
/-- The tail's pointer: `p + 128 (n / 8) + 8`. -/
def bT (x p : Sym) : Sym :=
  .bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .and .W64 (.bin .shl .W64 x (.lit 4)) (.lit 18446744073709551488)) p)

def subS : Sym := .bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    [Reg64.rdi, .rsi, .rdx, .rcx].all (fun q => wE.S0.reg q == some (.reg q)) &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 == .reg (kept6.getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

/-- What every walk past the prologue keeps. -/
def keepG (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 32) && S.reg .rbp == some (.reg .rbp) && S.regions == [864]

theorem wP_ok : ((wP.S0.reg .r15 == some (.lit 0) && wP.S0.reg .r12 == some (.lit 0) && keepG wP.S0 &&
      wP.S0.mem == []) &&
    (wP.S1.reg .r15 == some (.lit 0) && wP.S1.reg .r12 == some (.lit 0) && keepG wP.S1 && wP.S1.mem == []) &&
    (wP.S4.reg .r15 == some (redX (.vlane (zV .mm1) 0) (.vlane (zV .mm1) 1)) &&
      wP.S4.reg .r12 == some (redX (.vlane (zV .mm0) 0) (.vlane (zV .mm0) 1)) &&
      wP.S4.reg .r13 == some (.lit 0) && wP.S4.reg .rbx == some (bT (.reg .rsi) (.reg .rdx)) &&
      wP.S4.reg .r14 == some (bT (.reg .rsi) (.reg .rdi)) && keepG wP.S4 &&
      loadSym wP.S4.mem 0 64 8 == cntS (.reg .rsi) && writesWithin wP.S4 [(0, 64, 72)]) &&
    (wP.S5.reg .r12 == some (.lit 0) && wP.S5.reg .r13 == some (.ptr 0 448) && wP.S5.reg .r14 == some (.reg .rdi) &&
      wP.S5.reg .rbx == some (.reg .rdx) &&
      wP.S5.reg .r15 == some (.bin .shl .W64 (.bin .shr .W64 (.reg .rsi) (.lit 3)) (.lit 7)) && keepG wP.S5 &&
      loadSym wP.S5.mem 0 56 8 == .reg .rsi &&
      (List.range 8).all (fun p => (List.range 4).all fun w => isZW (loadSym wP.S5.mem 0 (sl p + 8 * w) 8)) &&
      writesWithin wP.S5 [(0, 56, 320)])) = true := by decide +kernel

/-- The slots' and the count's words kept. -/
def slotsKept (S : SState) : Bool :=
  (List.range 8).all (fun p => (List.range 4).all fun w =>
    loadSym S.mem 0 (sl p + 8 * w) 8 == .load 0 (sl p + 8 * w) 8) && loadSym S.mem 0 56 8 == .load 0 56 8

theorem wL_ok : (wL.S0.reg .rdi == some (.ptr 0 576) && wL.S0.reg .rsi == some (.ptr 0 320) &&
    wL.S0.reg .rdx == some (.reg .r13) && wL.S0.reg .rsp == some (.ptr 0 24) &&
    kept6.all (fun q => wL.S0.reg q == some (.reg q)) &&
    (List.range 16).all (fun i => loadSym wL.S0.mem 0 (320 + 8 * i) 8 == .load 1 (8 * i) 8 &&
      loadSym wL.S0.mem 0 (448 + 8 * i) 8 == .load 2 (8 * i) 8) &&
    slotsKept wL.S0 && writesWithin wL.S0 [(0, 24, 576)] && wL.S0.regions == [864, 128, 128]) = true := by
  decide +kernel

/-- The test past a chunk. -/
def vC : SBool := (SBool.cmp .eq .W64 (.reg .r15) subS).not
/-- The test past the chunks: no tail. -/
def tC (x : Sym) : SBool := SBool.cmp .eq .W64 (.bin .and .W64 x (.lit 7)) (.lit 0)

/-- The reduced sums. -/
def redOk (S : SState) : Bool :=
  S.reg .r15 == some (redX (.vlane (vT 0) 0) (.vlane (vT 0) 1)) &&
    S.reg .r12 == some (redX (.vlane (vT 1) 0) (.vlane (vT 1) 1))

theorem wR_ok : ((wR.S0.reg .r12 == some subS &&
      [Reg64.r13, .r14, .r15, .rbx].all (fun q => wR.S0.reg q == some (.reg q)) &&
      keepG wR.S0 &&
      (List.range 8).all (fun p => (List.range 4).all fun w => loadSym wR.S0.mem 0 (sl p + 8 * w) 8 == xpT p w) &&
      loadSym wR.S0.mem 0 56 8 == .load 0 56 8 && writesWithin wR.S0 [(0, 64, 320)]) &&
    (redOk wR.S1 && keepG wR.S1 && writesWithin wR.S1 [(0, 64, 72)]) &&
    (redOk wR.S2 && wR.S2.reg .r13 == some (.lit 0) && wR.S2.reg .rbx == some (bT (.load 0 56 8) (.reg .rbx)) &&
      wR.S2.reg .r14 == some (bT (.load 0 56 8) (.reg .r14)) && keepG wR.S2 &&
      loadSym wR.S2.mem 0 64 8 == cntS (.load 0 56 8) && writesWithin wR.S2 [(0, 64, 72)])) = true := by
  decide +kernel

theorem wT_ok : (wT.S0.reg .rdi == some (.load 1 0 8) && wT.S0.reg .rsi == some (.load 1 8 8) &&
    wT.S0.reg .rdx == some (.load 2 0 8) && wT.S0.reg .rcx == some (.load 2 8 8) &&
    wT.S0.reg .rsp == some (.ptr 0 24) && kept6.all (fun q => wT.S0.reg q == some (.reg q)) &&
    loadSym wT.S0.mem 0 64 8 == .load 0 64 8 && writesWithin wT.S0 [(0, 24, 32)] &&
    wT.S0.regions == [864, 16, 16]) = true := by decide +kernel

/-- The tail's step. -/
def uOk (S : SState) : Bool :=
  S.reg .r13 == some (.bin .add .W64 (.lit 16) (.reg .r13)) &&
    S.reg .r15 == some (.bin .xor .W64 (.reg .r15) (.reg .rax)) &&
    S.reg .r12 == some (.bin .xor .W64 (.reg .r12) (.reg .rdx)) &&
    S.reg .r14 == some (.reg .r14) && S.reg .rbx == some (.reg .rbx) && keepG S && S.mem == []

theorem wU_ok : uOk wU.S0 = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.reg .rax == some (.reg .r15) &&
    wX.S0.reg .rdx == some (.reg .r12) &&
    [0, 1, 2, 3, 4, 5].all (fun i => wX.S0.reg (kept6.getD i .rax) == some (.load 0 (8 * i) 8)) &&
    wX.S0.mem == []) = true := by decide +kernel

theorem isZW_eval [Labels] (E : Env) {s : Sym} (h : isZW s = true) : s.eval E = 0 := by
  unfold isZW at h
  split at h
  · rename_i v v' k'
    rw [beq_iff_eq] at h
    subst h
    simp only [Sym.eval, VSym.eval, VBin.apply, VUn.apply, BitVec.xor_self, vext, vlow]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.take]
  · exact absurd h (by decide)

theorem zV0 [Labels] (E : Env) (r : RegMm) : (zV r).eval E = 0 := by
  simp only [zV, VSym.eval, VUn.apply, VBin.apply, BitVec.xor_self]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [vext, vlow, BitVec.lane, BitVec.take]

theorem zV_lane [Labels] (E : Env) (r : RegMm) (k : Nat) : (Sym.vlane (zV r) k).eval E = 0 := by
  simp only [Sym.eval, zV0]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp

/-! ## The model -/

/-- `a`, `b` and their lengths. -/
def aP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def bP (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def nOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def mOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat

/-- Word `h` of element `i` at `P`. -/
def eW (d : DataMem) (P : BitVec 64) (i h : Nat) : BitVec 64 := word d (P + BitVec.ofNat 64 (16 * i + 8 * h))

/-- `f 0 ^ ... ^ f (n - 1)`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0#64
  | n + 1, f => xs n f ^^^ f n

/-- Word `q` of coefficient `c` of element `i`'s unreduced product (`mul_unreduced`). -/
def pw (d : DataMem) (A B : BitVec 64) (i c q : Nat) : BitVec 64 :=
  (kar c (eW d A i 0) (eW d A i 1) (eW d B i 0) (eW d B i 1)).extractLsb' (64 * q) 64

/-- `Acc8::sum`'s lane sum: word `q` of coefficient `c` over the first `nb` chunks. -/
def vsum (d : DataMem) (A B : BitVec 64) (nb c q : Nat) : BitVec 64 :=
  xs nb fun t => xs 8 fun e => pw d A B (8 * t + e) c q

/-- `mul(a[i], b[i])`, `g` the table `G_SPILL`. -/
def tprod (g : V) (d : DataMem) (A B : BitVec 64) (i : Nat) : V :=
  mulF128 g (pair (eW d A i 1) (eW d A i 0)) (pair (eW d B i 1) (eW d B i 0))

def nb (m : MachineData) : Nat := nOf m / 8
def gOf [Host] (m : MachineData) : V := word128 m.dmem FieldMul.tableAddr

/-- Coefficient `c` of `acc.sum()` plus the first `j` products of the tail. -/
def part [Host] (m : MachineData) (c j : Nat) : BitVec 64 :=
  red64 (vsum m.dmem (aP m) (bP m) (nb m) c 0) (vsum m.dmem (aP m) (bP m) (nb m) c 1) ^^^
    xs j fun i => (tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + i)).extractLsb' (64 * c) 64

/-- `dot(a, b)`'s coefficient `c`. -/
def rv [Host] (m : MachineData) (c : Nat) : BitVec 64 := if nOf m = 0 ∨ mOf m = 0 then 0 else part m c (nOf m % 8)

/-- The chunk element a slot's word `w` comes from, piece `p`. -/
def eOf (p w : Nat) : Nat := 2 * (p / 2) + w / 2
/-- Slot `p`'s word `w` after `t` chunks. -/
def accW (m : MachineData) (t p w : Nat) : BitVec 64 :=
  xs t fun t' => pw m.dmem (aP m) (bP m) (8 * t' + eOf p w) (p % 2) (w % 2)

/-- The saves' area, the frame (32 below the aligned RSP), the stack the function may use. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 864
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 944

section
variable [Host]

/-- The precondition: the slices data memory, apart from each other and from 952 bytes of stack below the return
address; equal lengths when both are non-empty (the Rust asserts it); `G_SPILL` as `field::mul` needs it. -/
structure Pre (m : MachineData) : Prop where
  kLo : 944 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 952
  kNw : NoWrap (T m) 952
  aMap : Mapped m.dmem (aP m) (16 * nOf m)
  aNw : NoWrap (aP m) (16 * nOf m)
  bMap : Mapped m.dmem (bP m) (16 * mOf m)
  bNw : NoWrap (bP m) (16 * mOf m)
  aK : Apart (aP m) (16 * nOf m) (T m) 952
  bK : Apart (bP m) (16 * mOf m) (T m) 952
  ab : Apart (aP m) (16 * nOf m) (bP m) (16 * mOf m)
  eq : nOf m ≠ 0 → mOf m ≠ 0 → nOf m = mOf m
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  tK : Apart FieldMul.tableAddr 16 (T m) 952

/-- The postcondition: `dot(a, b)` in RDX:RAX; nothing written but the stack below the return address; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = rv m 0 ∧ m'.regs.get64 .rdx = rv m 1 ∧
    SameOutside m.dmem m'.dmem (InRange (T m) 944) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point past the prologue keeps. -/
structure Fix (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  sv : ∀ i < 6, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) = m.regs.get64 (kept6.getD i .rax)
  ret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (InRange (T m) 944)

/-- At the vector loop's head (past the spill), `t` chunks done. -/
structure VH (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 45)
  lt : t < nb m
  eqn : mOf m = nOf m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (128 * nb m)
  r14 : st.data.regs.get64 .r14 = aP m
  rbx : st.data.regs.get64 .rbx = bP m
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 448
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  nW : word st.data.dmem (G m + BitVec.ofNat 64 56) = m.regs.get64 .rsi
  slots : ∀ p < 8, ∀ w < 4, word st.data.dmem (G m + BitVec.ofNat 64 (sl p + 8 * w)) = accW m t p w
  fix : Fix m st

/-- Back from chunk `t`'s `mul_unreduced`. -/
structure AtR (k : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 66)
  lt : t < nb m
  eqn : mOf m = nOf m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (128 * t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (128 * nb m)
  r14 : st.data.regs.get64 .r14 = aP m
  rbx : st.data.regs.get64 .rbx = bP m
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 448
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  nW : word st.data.dmem (G m + BitVec.ofNat 64 56) = m.regs.get64 .rsi
  slots : ∀ p < 8, ∀ w < 4, word st.data.dmem (G m + BitVec.ofNat 64 (sl p + 8 * w)) = accW m t p w
  out : ∀ p < 8, ∀ w < 4, word st.data.dmem (G m + BitVec.ofNat 64 (576 + 32 * p + 8 * w)) =
    pw m.dmem (aP m) (bP m) (8 * t + eOf p w) (p % 2) (w % 2)
  fix : Fix m st

/-- At the tail loop's head, `j` products added. -/
structure TH (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 155)
  lt : j < nOf m % 8
  eqn : mOf m = nOf m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (16 * j)
  r14 : st.data.regs.get64 .r14 = aP m + BitVec.ofNat 64 (128 * nb m + 8)
  rbx : st.data.regs.get64 .rbx = bP m + BitVec.ofNat 64 (128 * nb m + 8)
  cnt : word st.data.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (16 * (nOf m % 8))
  r15 : st.data.regs.get64 .r15 = part m 0 j
  r12 : st.data.regs.get64 .r12 = part m 1 j
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st

/-- Back from the tail's `mul`. -/
structure AtU (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 162)
  lt : j < nOf m % 8
  eqn : mOf m = nOf m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (16 * j)
  r14 : st.data.regs.get64 .r14 = aP m + BitVec.ofNat 64 (128 * nb m + 8)
  rbx : st.data.regs.get64 .rbx = bP m + BitVec.ofNat 64 (128 * nb m + 8)
  cnt : word st.data.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (16 * (nOf m % 8))
  r15 : st.data.regs.get64 .r15 = part m 0 j
  r12 : st.data.regs.get64 .r12 = part m 1 j
  rax : st.data.regs.get64 .rax = (tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + j)).extractLsb' 0 64
  rdx : st.data.regs.get64 .rdx = (tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + j)).extractLsb' 64 64
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st

/-- At the common exit. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 167)
  r15 : st.data.regs.get64 .r15 = rv m 0
  r12 : st.data.regs.get64 .r12 = rv m 1
  fix : Fix m st

end

/-! ## Arithmetic -/

theorem and_m128 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551488).toNat = 128 * (x.toNat / 128) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (18446744073709551488 : Nat) = (2 ^ 64 - 1) ^^^ (2 ^ 7 - 1) by decide, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 128 * (x.toNat / 128) = (x.toNat >>> 7) <<< 7 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h7 : i < 7
  · simp [h7, show i < 64 by omega, show ¬(7 ≤ i) by omega]
  · by_cases h64 : i < 64
    · simp only [h7, h64, decide_true, decide_false, Bool.xor_false, Bool.and_true, ge_iff_le,
        show 7 ≤ i by omega, Bool.true_and]
      congr 1; omega
    · simp only [h7, h64, decide_false, Bool.xor_false, Bool.and_false, ge_iff_le, show 7 ≤ i by omega,
        decide_true, Bool.true_and]
      rw [show 7 + (i - 7) = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem bT_eval [Labels] (E : Env) (x q : Sym) (hx : (x.eval E).toNat < 2 ^ 60) :
    (bT x q).eval E = q.eval E + BitVec.ofNat 64 (128 * ((x.eval E).toNat / 8) + 8) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (BinOp.apply .and .W64
    (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551488)) (q.eval E)) = _
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  have hq := (q.eval E).isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, and_m128, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits] at hq ⊢
  omega

theorem cnt_eval [Labels] (E : Env) (x : Sym) :
    (cntS x).eval E = BitVec.ofNat 64 (16 * ((x.eval E).toNat % 8)) := by
  show BinOp.apply .shl .W32 (BinOp.apply .and .W64 (x.eval E) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 4) = _
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W32 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem nb_eval [Labels] (E : Env) (x : Sym) :
    (Sym.bin .shl .W64 (.bin .shr .W64 x (.lit 3)) (.lit 7)).eval E =
      BitVec.ofNat 64 (128 * ((x.eval E).toNat / 8)) := by
  show BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (x.eval E) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 7) = _
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, show ∀ y : BitVec 64, y.ushiftRight 3 = y >>> 3 from fun _ => rfl,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 3 = 8 from rfl, show (2 : Nat) ^ 7 = 128 from rfl]
  simp only [Width.bits]
  omega

/-! ## The model's sums -/

theorem xs_xor (n : Nat) (f g : Nat → BitVec 64) : xs n (fun i => f i ^^^ g i) = xs n f ^^^ xs n g := by
  induction n with
  | zero => simp [xs]
  | succ n ih => simp only [xs, ih]; ac_rfl

theorem xs_zero (n : Nat) : xs n (fun _ => 0#64) = 0#64 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xs]; rw [ih]; rfl

theorem xs8 (n : Nat) (F : Nat → Nat → BitVec 64) : xs n (fun t => xs 8 (F t)) =
    xs n (F · 0) ^^^ xs n (F · 1) ^^^ xs n (F · 2) ^^^ xs n (F · 3) ^^^ xs n (F · 4) ^^^ xs n (F · 5) ^^^
      xs n (F · 6) ^^^ xs n (F · 7) := by
  simp only [xs, xs_xor, BitVec.zero_xor]

/-- The accumulators' lanes as the binary XORs them are `Acc8::sum`'s. -/
theorem comb (m : MachineData) (t c q : Nat) (hc : c < 2) (hq : q < 2) :
    ((accW m t (2 + c) (2 + q) ^^^ accW m t c (2 + q)) ^^^ (accW m t (4 + c) (2 + q) ^^^ accW m t (6 + c) (2 + q))) ^^^
      ((accW m t (2 + c) q ^^^ accW m t c q) ^^^ (accW m t (4 + c) q ^^^ accW m t (6 + c) q)) =
    vsum m.dmem (aP m) (bP m) t c q := by
  unfold vsum
  rw [xs8 t (fun t e => pw m.dmem (aP m) (bP m) (8 * t + e) c q)]
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [accW, eOf, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd]
  all_goals ac_rfl

section
variable [Host]

omit [Host] in
theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-- The frame's and the stack's places. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 864 ∧
      (T m).toNat = (rspOf m).toNat - 944 := by
  have h := hpre.kLo
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 864) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by omega)]

theorem nG {m : MachineData} (hpre : Pre m) : NoWrap (G m) 864 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have := (rspOf m).isLt
  unfold NoWrap; omega

theorem mG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) : Mapped d (G m) 864 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have k0 := hpre.kNw
  unfold NoWrap at k0
  exact (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk

/-- Writes in the frame keep `Fix`. -/
theorem fix_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fix m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → InRange (G m) 864 p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have := (rspOf m).isLt
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hnG := nG hpre
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st.data.dmem (SA m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi h => by
    have h' := (inRange_iff hnG).mp (hX _ h)
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h'
    omega
  refine ⟨hrbp.trans hF.rbp, fun i hi => (hw _ (by omega)).trans (hF.sv i hi), (hw 48 (by decide)).trans hF.ret,
    hdf.trans hF.df, hF.kept.trans hk, (hF.frame.trans hf).mono fun p h => ?_⟩
  rcases h with h | h
  · exact h
  · have h' := (inRange_iff hnG).mp (hX _ h)
    exact (inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega)).mpr ⟨by omega, by omega⟩

/-- The frame's environment. -/
abbrev EG (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(G m, 864)] (fun _ => 0) ret

theorem wf_EG {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (EG m d ret).WF :=
  Env.wf_of ⟨⟨mG hpre hk, nG hpre⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem match_EG {m : MachineData} (hpre : Pre m) {d : MachineData} (ret : BitVec 64)
    (hsp : rspOf d = G m + BitVec.ofNat 64 32) : Match (EG m d ret) SG d := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have h0 : Match (EG m d ret) (init [864] [(.rsp, .ptr 0 32)]) d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine h0.withAlign (r := 0) (k := 5) ?_
  rw [Env.base_eq (b := G m) (n := 864) rfl, hg]; omega

theorem ld_EG {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) {o : Nat}
    (ho : o + 8 ≤ 864) : (Sym.load 0 o 8).eval (EG m d ret) = word d.dmem (G m + BitVec.ofNat 64 o) :=
  load_eq (r := 0) rfl (mG hpre hk) ho

/-- A frame walk's writes lie in the frame. -/
theorem frG {m : MachineData} (hpre : Pre m) {d : MachineData} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hm : Match (EG m d ret) S st'.data) (hwf : (EG m d ret).WF) {lo hi : Nat}
    (hw : writesWithin S [(0, lo, hi)] = true) (hlo : lo < hi) (hhi : hi ≤ 864) :
    SameOutside d.dmem st'.data.dmem (InRange (G m) 864) := by
  have hnG := nG hpre
  have h := hm.sameOutside_range hwf hw (r := 0) (sz := 864) (lo := lo) (hi := hi) rfl (hnG.mono hhi)
    (by simp)
  exact h.mono fun p hp => hp.widen (by omega) hnG (by omega)

end

theorem keepG_eq {S : SState} (h : keepG S = true) :
    S.reg .rsp = some (.ptr 0 32) ∧ S.reg .rbp = some (.reg .rbp) ∧ S.regions = [864] := by
  simp only [keepG, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section
variable [Host]

/-- After the prologue. -/
structure P10 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 10)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rdi : st.data.regs.get64 .rdi = aP m
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  rdx : st.data.regs.get64 .rdx = bP m
  rcx : st.data.regs.get64 .rcx = m.regs.get64 .rcx
  fix : Fix m st

/-- **The prologue**: the saves pushed, the frame aligned. -/
theorem pro {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (P10 k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsp1, hbp1⟩, hr4⟩, hsv1⟩, hww1⟩, hrg1⟩ := hok
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hf1 := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by decide))
    (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hreg : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx], st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hr4 q hq))
  refine ⟨hpc1, ?_, hreg .rdi (by simp), hreg .rsi (by simp), hreg .rdx (by simp), hreg .rcx (by simp),
    ⟨(hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40), fun i hi => ?_, ?_, hm1.df, hm1.kept hwf,
      hf1.mono fun p h => ?_⟩⟩
  · rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 832) = _
    rw [show (Sym.ptr 0 0).eval E = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, and_m32, g_add hpre (by decide), hg, hsa, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  · rw [hm1.word hwf (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
    rfl
  · rw [hf1.word fun j hj h => by
      rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      omega, sa48]
    rfl
  · rw [inRange_iff (show NoWrap (SA m) 48 by unfold NoWrap; omega)] at h
    exact (inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega)).mpr ⟨by omega, by omega⟩

theorem n60 {m : MachineData} (hpre : Pre m) : nOf m < 2 ^ 60 := by
  have h := hpre.aNw
  have k0 := hpre.kNw
  have aK := hpre.aK
  unfold NoWrap at h k0
  unfold Apart at aK
  omega

/-- **To the loops**: an empty slice's zero, the first chunk's head, or (no chunk) the tail's. -/
theorem toLoop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hP : P10 k m st) :
    Eventually (step1 Host.exe) (fun s => EX k m s ∨ VH k m 0 s ∨ TH k m 0 s) st := by
  have hn60 := n60 hpre
  have hwf := wf_EG hpre hP.fix.kept 0
  have hm := match_EG hpre 0 hP.rsp
  let E := EG m st.data 0
  have hsi : E.regs .rsi = m.regs.get64 .rsi := hP.rsi
  have hcx : E.regs .rcx = m.regs.get64 .rcx := hP.rcx
  have hz : ∀ (q : Reg64) (b : Bool), E.regs q = m.regs.get64 q →
      (SBool.cmp .eq .W64 (.bin .and .W64 (.reg q) (.reg q)) (.lit 0)).eval E = b →
      (b = true ↔ (m.regs.get64 q).toNat = 0) := by
    intro q b hq hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, hq] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have h7 : ∀ b : Bool, (tC (.reg .rsi)).eval E = b → (b = true ↔ nOf m % 8 = 0) := by
    intro b hb
    simp only [tC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hsi] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at this
      unfold nOf; simpa using this
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      unfold nOf at h; simpa using h
  have h3 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .shr .W64 (.reg .rsi) (.lit 3)) (.lit 0)).eval E = b →
      (b = true ↔ nb m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hsi,
      show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl] at hb
    rw [← hb, beq_iff_eq]
    have e : ((m.regs.get64 .rsi).ushiftRight 3).toNat = nb m := by
      rw [show ∀ y : BitVec 64, y.ushiftRight 3 = y >>> 3 from fun _ => rfl, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]; rfl
    constructor
    · intro h; rw [← e, h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [e, h]; rfl)
  have hne : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rsi) (.reg .rcx))).eval E = b →
      (b = true ↔ nOf m ≠ mOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hsi, hcx] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne]
    unfold nOf mOf
    exact ⟨fun h h' => h (BitVec.eq_of_toNat_eq h'), fun h h' => h (congrArg BitVec.toNat h')⟩
  have hok := wP_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h15a, h12a⟩, hkA⟩, hmA⟩, ⟨⟨⟨h15b, h12b⟩, hkB⟩, hmB⟩⟩, ⟨⟨⟨⟨⟨⟨⟨h15c, h12c⟩, h13c⟩, hbxc⟩, h14c⟩, hkC⟩,
    hcntc⟩, hwwc⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨h12d, h13d⟩, h14d⟩, hbxd⟩, h15d⟩, hkD⟩, hnd⟩, hzd⟩, hwwd⟩⟩ := hok
  have hrbp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := fun S st' hm' hk =>
    hm'.regs .rbp _ (keepG_eq hk).2.1
  have hrsp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      rspOf st'.data = G m + BitVec.ofNat 64 32 := fun S st' hm' hk =>
    (hm'.regs .rsp _ (keepG_eq hk).1).trans (eval_ptr rfl 32)
  have zero : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true → S.mem = [] →
      S.reg .r15 = some (.lit 0) → S.reg .r12 = some (.lit 0) → (nOf m = 0 ∨ mOf m = 0) →
      st'.pc = Host.addrOf (k + 167) →
      EX k m st' := by
    intro S st' hm' hk hmem h15 h12 h0 hpc
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hrv : ∀ c, rv m c = 0 := fun c => by unfold rv; simp [h0]
    exact ⟨hpc, (hm'.regs .r15 _ h15).trans (hrv 0).symm, (hm'.regs .r12 _ h12).trans (hrv 1).symm,
      fix_keep hpre hP.fix (X := fun _ => False) (fun p _ => by rw [hd]) (fun _ h => h.elim) (hrbp S st' hm' hk)
        hm'.df (hm'.kept hwf)⟩
  refine walk_then hp wP hwf (by walk_ret) hP.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), trivial⟩
  · exact zero _ st' hm' hkA hmA h15a h12a (.inl ((hz .rsi _ hsi hc.1).mp rfl)) hpc'
  · exact zero _ st' hm' hkB hmB h15b h12b (.inr ((hz .rcx _ hcx hc.1).mp rfl)) hpc'
  · exfalso
    have h1 := (hne _ hc.1).mp rfl
    have h2 : mOf m ≠ 0 := fun h => absurd ((hz .rcx _ hcx hc.2.1).mpr h) (by decide)
    have h3 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.1).mpr h) (by decide)
    exact h1 (hpre.eq h3 h2)
  · exfalso
    have h1 := (h7 _ hc.1).mp rfl
    have h2 := (h3 _ hc.2.1).mp rfl
    have h4 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.2.2.1).mpr h) (by decide)
    unfold nb at h2
    omega
  · -- No chunk: the tail.
    have h1 : nOf m % 8 ≠ 0 := fun h => absurd ((h7 _ hc.1).mpr h) (by decide)
    have h2 := (h3 _ hc.2.1).mp rfl
    have h4 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.2.2.1).mpr h) (by decide)
    have h5 : mOf m ≠ 0 := fun h => absurd ((hz .rcx _ hcx hc.2.2.2.1).mpr h) (by decide)
    have heq : mOf m = nOf m := (hpre.eq h4 h5).symm
    have hsiN : ((Sym.reg .rsi).eval E).toNat = nOf m := congrArg BitVec.toNat hsi
    have hf := frG hpre hm' hwf hwwc (by decide) (by decide)
    refine ⟨hpc', by omega, heq, (hm'.regs .r13 _ h13c).trans rfl, ?_, ?_, ?_, ?_, ?_,
      hrsp _ st' hm' hkC, fix_keep hpre hP.fix hf (fun _ h => h) (hrbp _ st' hm' hkC) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r14 _ h14c, bT_eval E _ _ (by rw [hsiN]; exact hn60), hsiN]
      exact congrArg (· + _) hP.rdi
    · rw [hm'.regs .rbx _ hbxc, bT_eval E _ _ (by rw [hsiN]; exact hn60), hsiN]
      exact congrArg (· + _) hP.rdx
    · rw [hm'.word hwf (r := 0) (o := 64) (sz := 864) (by rw [(keepG_eq hkC).2.2]; rfl) rfl (by decide), hcntc,
        cnt_eval, hsiN]
    · rw [hm'.regs .r15 _ h15c, redX_eval, zV_lane, zV_lane]
      simp only [part, h2, vsum, xs, BitVec.xor_zero]
      rfl
    · rw [hm'.regs .r12 _ h12c, redX_eval, zV_lane, zV_lane]
      simp only [part, h2, vsum, xs, BitVec.xor_zero]
      rfl
  · -- The first chunk's head.
    have h2 : nb m ≠ 0 := fun h => absurd ((h3 _ hc.1).mpr h) (by decide)
    have h4 : nOf m ≠ 0 := fun h => absurd ((hz .rsi _ hsi hc.2.2.2.1).mpr h) (by decide)
    have h5 : mOf m ≠ 0 := fun h => absurd ((hz .rcx _ hcx hc.2.2.1).mpr h) (by decide)
    have hsiN : ((Sym.reg .rsi).eval E).toNat = nOf m := congrArg BitVec.toNat hsi
    have hf := frG hpre hm' hwf hwwd (by decide) (by decide)
    have hrg := (keepG_eq hkD).2.2
    refine ⟨hpc', by omega, (hpre.eq h4 h5).symm, (hm'.regs .r12 _ h12d).trans rfl, ?_,
      (hm'.regs .r14 _ h14d).trans hP.rdi, (hm'.regs .rbx _ hbxd).trans hP.rdx,
      (hm'.regs .r13 _ h13d).trans (eval_ptr rfl 448), hrsp _ st' hm' hkD, ?_, fun p hp w hw => ?_,
      fix_keep hpre hP.fix hf (fun _ h => h) (hrbp _ st' hm' hkD) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r15 _ h15d, nb_eval, hsiN]
      rfl
    · rw [hm'.word hwf (r := 0) (o := 56) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hnd]
      exact hsi
    · have hz' := List.all_eq_true.mp (List.all_eq_true.mp hzd p (List.mem_range.mpr hp)) w (List.mem_range.mpr hw)
      have hsl : sl p + 8 * w + 8 ≤ 864 := by
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
          p = 7 := by omega
        all_goals simp only [sl, List.getD_cons_zero, List.getD_cons_succ]; omega
      rw [hm'.word hwf (r := 0) (o := sl p + 8 * w) (sz := 864) (by rw [hrg]; rfl) rfl hsl, isZW_eval E hz']
      rfl

end

section
variable [Host]

/-- Chunk `t`'s environment: the frame, `a`'s and `b`'s chunk. -/
abbrev EL (m d : MachineData) (t : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(G m, 864), (aP m + BitVec.ofNat 64 (128 * t), 128), (bP m + BitVec.ofNat 64 (128 * t), 128)]
    (fun _ => 0) ret

/-- **A chunk**: copied into the frame, `mul_unreduced` called. -/
theorem vcall {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : VH k m t st) :
    Eventually (step1 Host.exe) (AtR k m t) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have k0 := hpre.kNw
  have a0 := hpre.aNw
  have b0 := hpre.bNw
  have aK := hpre.aK
  have bK := hpre.bK
  have ab := hpre.ab
  unfold NoWrap at k0 a0 b0
  unfold Apart at aK bK ab
  have hlt := hH.lt
  have heq := hH.eqn
  rw [heq] at b0 bK ab
  have hnb : 128 * t + 128 ≤ 16 * nOf m := by unfold nb at hlt; omega
  have hA : (aP m + BitVec.ofNat 64 (128 * t)).toNat = (aP m).toNat + 128 * t := toNat_add_ofNat _ _ (by omega)
  have hB : (bP m + BitVec.ofNat 64 (128 * t)).toNat = (bP m).toNat + 128 * t := toNat_add_ofNat _ _ (by omega)
  have hkd := hH.fix.kept
  have hbM : Mapped m.dmem (bP m) (16 * nOf m) := heq ▸ hpre.bMap
  have hbN : NoWrap (bP m) (16 * nOf m) := by unfold NoWrap; omega
  have hmA : Mapped st.data.dmem (aP m + BitVec.ofNat 64 (128 * t)) 128 := (hpre.aMap.shift hnb).of_kept hkd
  have hmB : Mapped st.data.dmem (bP m + BitVec.ofNat 64 (128 * t)) 128 := (hbM.shift hnb).of_kept hkd
  have hnA : NoWrap (aP m + BitVec.ofNat 64 (128 * t)) 128 := hpre.aNw.shift hnb (by decide)
  have hnB : NoWrap (bP m + BitVec.ofNat 64 (128 * t)) 128 := hbN.shift hnb (by decide)
  let E := EL m st.data t (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨mG hpre hkd, nG hpre⟩, ⟨hmA, hnA⟩, ⟨hmB, hnB⟩, trivial⟩ (by
      have h1 : Apart (G m) 864 (aP m + BitVec.ofNat 64 (128 * t)) 128 := by unfold Apart; rw [hA]; omega
      have h2 : Apart (G m) 864 (bP m + BitVec.ofNat 64 (128 * t)) 128 := by unfold Apart; rw [hB]; omega
      have h3 : Apart (aP m + BitVec.ofNat 64 (128 * t)) 128 (bP m + BitVec.ofNat 64 (128 * t)) 128 := by
        unfold Apart; rw [hA, hB]; omega
      simp [E, h1, h2, h3])
  have h0 : Match E (init [864, 128, 128] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SL st.data := by
    refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 864) rfl, hg]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r12) = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := aP m + BitVec.ofNat 64 (128 * t)) (n := 128) rfl, hH.r14, hH.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12) = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := bP m + BitVec.ofNat 64 (128 * t)) (n := 128) rfl, hH.rbx, hH.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hk6⟩, hcp⟩, hsk⟩, hww⟩, hrg⟩ := hok
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hnG := nG hpre
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 864) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 864) (lo := 24) (hi := 576) rfl (hnG.mono (by decide))
      (by decide)
    exact h.mono fun p hp => hp.widen (by decide) hnG (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hreg : ∀ q ∈ kept6, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk6 q hq))
  have hs1 : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 320 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 320)
  have hr1 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 448 := (hm1.regs .rdx _ hdx).trans hH.r13
  have ho1 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 576 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 576)
  have hk1' : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have gs := g_add hpre (o := 320) (by decide)
  have gr := g_add hpre (o := 448) (by decide)
  have go := g_add hpre (o := 576) (by decide)
  have gk := g_add hpre (o := 24) (by decide)
  have hmT : ∀ o n', o + n' ≤ 864 → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n' := fun o n' h =>
    (mG hpre hk1).shift h
  have hpreM : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1]; exact hmT 320 128 (by decide)
    · rw [hs1]; unfold NoWrap; omega
    · rw [hr1]; exact hmT 448 128 (by decide)
    · rw [hr1]; unfold NoWrap; omega
    · rw [ho1]; exact hmT 576 256 (by decide)
    · rw [ho1]; unfold NoWrap; omega
    · rw [hk1']; exact hmT 24 8 (by decide)
    · rw [hk1']; unfold NoWrap; omega
    · rw [hs1, gs, hg]; omega
    · rw [hr1, gr, hg]; omega
    · rw [ho1, go, hg]; omega
    · rw [hs1, hr1]; unfold Apart; omega
    · rw [hs1, ho1]; unfold Apart; omega
    · rw [hs1, hk1']; unfold Apart; omega
    · rw [hr1, ho1]; unfold Apart; omega
    · rw [hr1, hk1']; unfold Apart; omega
    · rw [ho1, hk1']; unfold Apart; omega
  -- A chunk's words in the frame, as `a`'s and `b`'s.
  have hcpA : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (320 + (16 * e + 8 * h))) =
      eW m.dmem (aP m) (8 * t + e) h := fun e he h hh => by
    have hc := List.all_eq_true.mp hcp (2 * e + h) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [show 320 + (16 * e + 8 * h) = 320 + 8 * (2 * e + h) by omega,
      hm1.word hwf (r := 0) (o := 320 + 8 * (2 * e + h)) (sz := 864) (by rw [hrg]; rfl) rfl (by omega), hc.1]
    show E.load 1 (8 * (2 * e + h)) 8 = _
    rw [load_eq (r := 1) rfl hmA (by omega)]
    unfold eW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * t + 8 * (2 * e + h) = 16 * (8 * t + e) + 8 * h by omega]
    exact hH.fix.frame.word fun i hi hin => by
      rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega
  have hcpB : ∀ e < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (448 + (16 * e + 8 * h))) =
      eW m.dmem (bP m) (8 * t + e) h := fun e he h hh => by
    have hc := List.all_eq_true.mp hcp (2 * e + h) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [show 448 + (16 * e + 8 * h) = 448 + 8 * (2 * e + h) by omega,
      hm1.word hwf (r := 0) (o := 448 + 8 * (2 * e + h)) (sz := 864) (by rw [hrg]; rfl) rfl (by omega), hc.2]
    show E.load 2 (8 * (2 * e + h)) 8 = _
    rw [load_eq (r := 2) rfl hmB (by omega)]
    unfold eW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * t + 8 * (2 * e + h) = 16 * (8 * t + e) + 8 * h by omega]
    exact hH.fix.frame.word fun i hi hin => by
      rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega
  -- The slots and the count, kept by the walk.
  have hkw : ∀ o, o + 8 ≤ 864 → loadSym wL.S0.mem 0 o 8 = .load 0 o 8 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho h => by
    rw [hm1.word hwf (r := 0) (o := o) (sz := 864) (by rw [hrg]; rfl) rfl ho, h]
    exact load_eq (r := 0) rfl (mG hpre hkd) ho
  have hsk' := hsk
  simp only [slotsKept, Bool.and_eq_true, beq_iff_eq] at hsk'
  obtain ⟨hsl, hn56⟩ := hsk'
  refine call_leaf hpc1 hmul hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  rw [ho1] at hfQ
  have hk2 : ∀ o, o + 8 ≤ 576 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st1.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => hfQ.word fun i hi hin => by
    rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 576) 256 by unfold NoWrap; omega), go,
      toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hsl8 : ∀ p < 8, ∀ w < 4, sl p + 8 * w + 8 ≤ 320 := fun p hp w hw => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨
      p = 7 := by omega
    all_goals simp only [sl, List.getD_cons_zero, List.getD_cons_succ]; omega
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
  refine ⟨hpc2, hlt, heq, (hcs .r12 rfl).trans ((hreg .r12 (by simp [kept6])).trans hH.r12),
    (hcs .r15 rfl).trans ((hreg .r15 (by simp [kept6])).trans hH.r15),
    (hcs .r14 rfl).trans ((hreg .r14 (by simp [kept6])).trans hH.r14),
    (hcs .rbx rfl).trans ((hreg .rbx (by simp [kept6])).trans hH.rbx),
    (hcs .r13 rfl).trans ((hreg .r13 (by simp [kept6])).trans hH.r13),
    hsp2.trans (by rw [hk1', BitVec.add_assoc]; rfl),
    (hk2 56 (by decide)).trans ((hkw 56 (by decide) hn56).trans hH.nW), fun p hp w hw => ?_, fun p hp w hw => ?_,
    fix_keep hpre hH.fix (hf1.trans hfQ) (fun q hq => hq.elim id fun h => ?_)
      ((hcs .rbp rfl).trans (hreg .rbp (by simp [kept6]))) (hsvQ.2.2.trans hm1.df) ((hm1.kept hwf).trans hsvQ.2.1)⟩
  · have hs := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hsl p (List.mem_range.mpr hp)) w
      (List.mem_range.mpr hw))
    rw [hk2 _ (by have := hsl8 p hp w hw; omega), hkw _ (by have := hsl8 p hp w hw; omega) hs]
    exact hH.slots p hp w hw
  · have hq := hout (eOf p w) (by unfold eOf; omega) (p % 2) (by omega) (w % 2) (by omega)
    rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add, show 576 + (64 * (eOf p w / 2) + 32 * (p % 2) + 16 * (eOf p w % 2) +
      8 * (w % 2)) = 576 + 32 * p + 8 * w by unfold eOf; omega] at hq
    rw [hq]
    unfold pw MulUnreduced.aW MulUnreduced.bW
    simp only [hs1, hr1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hcpA _ (by unfold eOf; omega) 0 (by decide), hcpA _ (by unfold eOf; omega) 1 (by decide),
      hcpB _ (by unfold eOf; omega) 0 (by decide), hcpB _ (by unfold eOf; omega) 1 (by decide)]
  · rw [inRange_iff (show NoWrap (G m + BitVec.ofNat 64 576) 256 by unfold NoWrap; omega), go] at h
    exact (inRange_iff hnG).mpr ⟨by omega, by omega⟩

end

theorem sl_le : ∀ p < 8, ∀ w < 4, sl p + 8 * w + 8 ≤ 320 := by decide

theorem vT_lane [Labels] (E : Env) (c : Nat) {k : Nat} (hk : k < 2) :
    (Sym.vlane (vT c) k).eval E = (yT c (2 + k)).eval E ^^^ (yT c k).eval E := by
  show ((vT c).eval E).extractLsb' (64 * k) 64 = _
  rw [vT, xor128 E _ _ hk, lanes4_lane E _ _ _ _ (by omega), lanes4_lane E _ _ _ _ (by omega)]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals rfl

theorem yT0_eval [Labels] (E : Env) (w : Nat) :
    (yT 0 w).eval E = ((xpT 2 w).eval E ^^^ (xpT 0 w).eval E) ^^^ ((xpT 4 w).eval E ^^^ (xpT 6 w).eval E) := by
  simp only [yT, ↓reduceIte, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem yT1_eval [Labels] (E : Env) (w : Nat) :
    (yT 1 w).eval E = ((xpT 3 w).eval E ^^^ (xpT 1 w).eval E) ^^^ ((xpT 5 w).eval E ^^^ (xpT 7 w).eval E) := by
  simp only [yT, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte, Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem redOk_eq {S : SState} (h : redOk S = true) :
    S.reg .r15 = some (redX (.vlane (vT 0) 0) (.vlane (vT 0) 1)) ∧
      S.reg .r12 = some (redX (.vlane (vT 1) 0) (.vlane (vT 1) 1)) := by
  simp only [redOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h

section
variable [Host]

/-- **Back from a chunk**: the products XORed into the accumulators; the next chunk, or the sums reduced and the
tail's head or the exit. -/
theorem vback {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState)
    (hA : AtR k m t st) : Eventually (step1 Host.exe) (fun s => VH k m (t + 1) s ∨ TH k m 0 s ∨ EX k m s) st := by
  have hlt := hA.lt
  have heq := hA.eqn
  have hn60 := n60 hpre
  have hwf := wf_EG hpre hA.fix.kept 0
  have hm := match_EG hpre 0 hA.rsp
  let E := EG m st.data 0
  have hld : ∀ o, o + 8 ≤ 864 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => ld_EG hpre hA.fix.kept 0 ho
  have hxp : ∀ p, p < 8 → ∀ w, w < 4 → (xpT p w).eval E = accW m (t + 1) p w := fun p hp w hw => by
    show BinOp.apply .xor .W64 ((Sym.load 0 (sl p + 8 * w) 8).eval E) ((Sym.load 0 (576 + 32 * p + 8 * w) 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hld _ (by have := sl_le p hp w hw; omega), hld _ (by omega), hA.slots p hp w hw, hA.out p hp w hw]
    rfl
  have hred : ∀ c < 2, (redX (.vlane (vT c) 0) (.vlane (vT c) 1)).eval E =
      red64 (vsum m.dmem (aP m) (bP m) (t + 1) c 0) (vsum m.dmem (aP m) (bP m) (t + 1) c 1) := by
    intro c hc
    rw [redX_eval, vT_lane E c (by decide), vT_lane E c (by decide), ← comb m (t + 1) c 0 hc (by decide),
      ← comb m (t + 1) c 1 hc (by decide)]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · simp (disch := decide) only [yT0_eval, hxp]
    · simp (disch := decide) only [yT1_eval, hxp]
  have hn : (Sym.load 0 56 8).eval E = m.regs.get64 .rsi := (hld 56 (by decide)).trans hA.nW
  have hnN : ((Sym.load 0 56 8).eval E).toNat = nOf m := by rw [hn]; rfl
  have hnb : nb m < 2 ^ 57 := by unfold nb; omega
  have hvC : ∀ b : Bool, vC.eval E = b → (b = true ↔ t + 1 < nb m) := by
    intro b hb
    simp only [vC, subS, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [show E.regs .r15 = _ from hA.r15, show E.regs .r12 = _ from hA.r12] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne]
    have e : BitVec.ofNat 64 (128 * t) - BitVec.ofNat 64 18446744073709551488 = BitVec.ofNat 64 (128 * (t + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [e]
    constructor
    · intro h
      rcases Nat.lt_or_ge (t + 1) (nb m) with h' | h'
      · exact h'
      · exact absurd (by rw [show nb m = t + 1 by omega]) h
    · intro h h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have htC : ∀ b : Bool, (tC (.load 0 56 8)).eval E = b → (b = true ↔ nOf m % 8 = 0) := by
    intro b hb
    simp only [tC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [show E.load 0 56 8 = _ from hn] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod] at this
      unfold nOf; simpa using this
    · intro h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      unfold nOf at h; simpa using h
  have hok := wR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h12a, hlA⟩, hkA⟩, hsA⟩, hnA⟩, hwA⟩, ⟨⟨hrB, hkB⟩, hwB⟩⟩, ⟨⟨⟨⟨⟨⟨hrC, h13C⟩, hbxC⟩, h14C⟩, hkC⟩, hcC⟩,
    hwC⟩⟩ := hok
  have hrbp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := fun S st' hm' hk =>
    hm'.regs .rbp _ (keepG_eq hk).2.1
  have hrsp : ∀ (S : SState) (st' : MachineState), Match E S st'.data → keepG S = true →
      rspOf st'.data = G m + BitVec.ofNat 64 32 := fun S st' hm' hk =>
    (hm'.regs .rsp _ (keepG_eq hk).1).trans (eval_ptr rfl 32)
  have hpart : ∀ c < 2, nb m = t + 1 → part m c 0 = red64 (vsum m.dmem (aP m) (bP m) (t + 1) c 0)
      (vsum m.dmem (aP m) (bP m) (t + 1) c 1) := fun c _ h => by
    simp only [part, h, xs, BitVec.xor_zero]
  have hn0 : nOf m ≠ 0 := by unfold nb at hlt; omega
  refine walk_then hp wR hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), trivial⟩
  · -- The next chunk.
    have h1 := (hvC _ hc.1).mp rfl
    have hreg : ∀ q ∈ [Reg64.r13, .r14, .r15, .rbx], st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hlA q hq))
    have hrg := (keepG_eq hkA).2.2
    refine ⟨hpc', h1, heq, ?_, (hreg .r15 (by simp)).trans hA.r15, (hreg .r14 (by simp)).trans hA.r14,
      (hreg .rbx (by simp)).trans hA.rbx, (hreg .r13 (by simp)).trans hA.r13, hrsp _ st' hm' hkA, ?_,
      fun p hp w hw => ?_, fix_keep hpre hA.fix (frG hpre hm' hwf hwA (by decide) (by decide)) (fun _ h => h)
        (hrbp _ st' hm' hkA) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r12 _ h12a]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 18446744073709551488) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hA.r12]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Width.bits]
      omega
    · rw [hm'.word hwf (r := 0) (o := 56) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hnA, hld 56 (by decide)]
      exact hA.nW
    · have hs := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hsA p (List.mem_range.mpr hp)) w
        (List.mem_range.mpr hw))
      rw [hm'.word hwf (r := 0) (o := sl p + 8 * w) (sz := 864) (by rw [hrg]; rfl) rfl
        (by have := sl_le p hp w hw; omega), hs, hxp p hp w hw]
  · -- No tail: the exit.
    have h1 := (htC _ hc.1).mp rfl
    have h2 : t + 1 = nb m := by
      have := hvC _ hc.2.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hr15, hr12⟩ := redOk_eq hrB
    have hrv : ∀ c < 2, rv m c = red64 (vsum m.dmem (aP m) (bP m) (t + 1) c 0)
        (vsum m.dmem (aP m) (bP m) (t + 1) c 1) := fun c hc => by
      unfold rv
      simp only [hn0, heq, false_or, ↓reduceIte, h1]
      exact hpart c hc h2.symm
    exact ⟨hpc', (hm'.regs .r15 _ hr15).trans ((hred 0 (by decide)).trans (hrv 0 (by decide)).symm),
      (hm'.regs .r12 _ hr12).trans ((hred 1 (by decide)).trans (hrv 1 (by decide)).symm),
      fix_keep hpre hA.fix (frG hpre hm' hwf hwB (by decide) (by decide)) (fun _ h => h) (hrbp _ st' hm' hkB)
        hm'.df (hm'.kept hwf)⟩
  · -- The tail's head.
    have h1 : nOf m % 8 ≠ 0 := fun h => absurd ((htC _ hc.1).mpr h) (by decide)
    have h2 : t + 1 = nb m := by
      have := hvC _ hc.2.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hr15, hr12⟩ := redOk_eq hrC
    have hrg := (keepG_eq hkC).2.2
    refine ⟨hpc', by omega, heq, (hm'.regs .r13 _ h13C).trans rfl, ?_, ?_, ?_,
      (hm'.regs .r15 _ hr15).trans ((hred 0 (by decide)).trans (hpart 0 (by decide) h2.symm).symm),
      (hm'.regs .r12 _ hr12).trans ((hred 1 (by decide)).trans (hpart 1 (by decide) h2.symm).symm),
      hrsp _ st' hm' hkC, fix_keep hpre hA.fix (frG hpre hm' hwf hwC (by decide) (by decide)) (fun _ h => h)
        (hrbp _ st' hm' hkC) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r14 _ h14C, bT_eval E _ _ (by rw [hnN]; exact hn60), hnN]
      exact congrArg (· + _) hA.r14
    · rw [hm'.regs .rbx _ hbxC, bT_eval E _ _ (by rw [hnN]; exact hn60), hnN]
      exact congrArg (· + _) hA.rbx
    · rw [hm'.word hwf (r := 0) (o := 64) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hcC, cnt_eval, hnN]

end

section
variable [Host]

/-- Tail element `i`'s environment: the frame, `a[i]` and `b[i]`. -/
abbrev ET (m d : MachineData) (i : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(G m, 864), (aP m + BitVec.ofNat 64 (16 * i), 16), (bP m + BitVec.ofNat 64 (16 * i), 16)]
    (fun _ => 0) ret

/-- **A tail element**: `mul(a[i], b[i])` called. -/
theorem tcall {k : Nat} (hp : Placed code k) (hfm : Spec (Labels.label fmL) FieldMul.Pre FieldMul.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState) (hH : TH k m j st) :
    Eventually (step1 Host.exe) (AtU k m j) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have hl := hpre.kLo
  have k0 := hpre.kNw
  have a0 := hpre.aNw
  have b0 := hpre.bNw
  have aK := hpre.aK
  have bK := hpre.bK
  have ab := hpre.ab
  have tK := hpre.tK
  have t0 := hpre.tNw
  unfold NoWrap at k0 a0 b0 t0
  unfold Apart at aK bK ab tK
  have hlt := hH.lt
  have heq := hH.eqn
  rw [heq] at b0 bK ab
  have hi : 16 * (8 * nb m + j) + 16 ≤ 16 * nOf m := by unfold nb; omega
  have hA : (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))).toNat = (aP m).toNat + 16 * (8 * nb m + j) :=
    toNat_add_ofNat _ _ (by omega)
  have hB : (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))).toNat = (bP m).toNat + 16 * (8 * nb m + j) :=
    toNat_add_ofNat _ _ (by omega)
  have hkd := hH.fix.kept
  have hbM : Mapped m.dmem (bP m) (16 * nOf m) := heq ▸ hpre.bMap
  have hbN : NoWrap (bP m) (16 * nOf m) := by unfold NoWrap; omega
  have hmA : Mapped st.data.dmem (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := (hpre.aMap.shift hi).of_kept hkd
  have hmB : Mapped st.data.dmem (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := (hbM.shift hi).of_kept hkd
  have hnA : NoWrap (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := hpre.aNw.shift hi (by decide)
  have hnB : NoWrap (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := hbN.shift hi (by decide)
  let E := ET m st.data (8 * nb m + j) (Host.addrOf (k + 162)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨mG hpre hkd, nG hpre⟩, ⟨hmA, hnA⟩, ⟨hmB, hnB⟩, trivial⟩ (by
      have h1 : Apart (G m) 864 (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := by unfold Apart; rw [hA]; omega
      have h2 : Apart (G m) 864 (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 := by unfold Apart; rw [hB]; omega
      have h3 : Apart (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j)))
          16 := by unfold Apart; rw [hA, hB]; omega
      simp [E, h1, h2, h3])
  have h0 : Match E (init [864, 16, 16] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  have hadd : ∀ P : BitVec 64, P + BitVec.ofNat 64 (128 * nb m + 8) + BitVec.ofNat 64 (16 * j) =
      P + BitVec.ofNat 64 (16 * (8 * nb m + j)) + BitVec.ofInt 64 8 := fun P => by
    rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, show 128 * nb m + 8 + 16 * j = 16 * (8 * nb m + j) + 8 by omega]
  have hm : Match E ST st.data := by
    refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 864) rfl, hg]; omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .r13) = E.base 1 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := aP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) (n := 16) rfl, hH.r14, hH.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hadd _
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r13) = E.base 2 + BitVec.ofInt 64 8
      rw [Env.base_eq (b := bP m + BitVec.ofNat 64 (16 * (8 * nb m + j))) (n := 16) rfl, hH.rbx, hH.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hadd _
  have hok := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hcx⟩, hsp⟩, hk6⟩, hc64⟩, hww⟩, hrg⟩ := hok
  refine walk_then hp wT hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hnG := nG hpre
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 864) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 864) (lo := 24) (hi := 32) rfl (hnG.mono (by decide))
      (by decide)
    exact h.mono fun p hp => hp.widen (by decide) hnG (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hreg : ∀ q ∈ kept6, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk6 q hq))
  have hk1' : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have gk := g_add hpre (o := 24) (by decide)
  -- The element's words, as `a`'s and `b`'s.
  have hel : ∀ (P : BitVec 64) (r o h : Nat), (o = 8 * h) → h < 2 → (16 * nOf m ≤ 16 * nOf m) →
      ([(G m, 864), (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j)), 16), (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j)),
        16)] : List (BitVec 64 × Nat))[r]? = some (P + BitVec.ofNat 64 (16 * (8 * nb m + j)), 16) →
      Mapped st.data.dmem (P + BitVec.ofNat 64 (16 * (8 * nb m + j))) 16 →
      (∀ i < 8, ¬InRange (T m) 944 (P + BitVec.ofNat 64 (16 * (8 * nb m + j) + 8 * h) + BitVec.ofNat 64 i)) →
      (Sym.load r o 8).eval E = eW m.dmem P (8 * nb m + j) h := fun P r o h ho hh _ hr hmP hT => by
    subst ho
    show (ET m st.data (8 * nb m + j) (Host.addrOf (k + 162)).toBitVec).load r (8 * h) 8 = _
    rw [load_eq (r := r) hr hmP (by omega)]
    unfold eW
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hH.fix.frame.word fun i hi => hT i (by omega)
  have hTa : ∀ h < 2, ∀ i < 8, ¬InRange (T m) 944 (aP m + BitVec.ofNat 64 (16 * (8 * nb m + j) + 8 * h) +
      BitVec.ofNat 64 i) := fun h hh i hi hin => by
    rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
      toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hTb : ∀ h < 2, ∀ i < 8, ¬InRange (T m) 944 (bP m + BitVec.ofNat 64 (16 * (8 * nb m + j) + 8 * h) +
      BitVec.ofNat 64 i) := fun h hh i hi hin => by
    rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega),
      toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hdi1 : st1.data.regs.get64 .rdi = eW m.dmem (aP m) (8 * nb m + j) 0 :=
    (hm1.regs .rdi _ hdi).trans (hel (aP m) 1 0 0 rfl (by decide) (Nat.le_refl _) rfl hmA (hTa 0 (by decide)))
  have hsi1 : st1.data.regs.get64 .rsi = eW m.dmem (aP m) (8 * nb m + j) 1 :=
    (hm1.regs .rsi _ hsi).trans (hel (aP m) 1 8 1 rfl (by decide) (Nat.le_refl _) rfl hmA (hTa 1 (by decide)))
  have hdx1 : st1.data.regs.get64 .rdx = eW m.dmem (bP m) (8 * nb m + j) 0 :=
    (hm1.regs .rdx _ hdx).trans (hel (bP m) 2 0 0 rfl (by decide) (Nat.le_refl _) rfl hmB (hTb 0 (by decide)))
  have hcx1 : st1.data.regs.get64 .rcx = eW m.dmem (bP m) (8 * nb m + j) 1 :=
    (hm1.regs .rcx _ hcx).trans (hel (bP m) 2 8 1 rfl (by decide) (Nat.le_refl _) rfl hmB (hTb 1 (by decide)))
  have hg1 : word128 st1.data.dmem FieldMul.tableAddr = gOf m :=
    (hH.fix.frame.trans hf1).word128 fun i hi hin => by
      rcases hin with hin | hin
      · rw [inRange_iff (show NoWrap (T m) 944 by unfold NoWrap; omega), toNat_add_ofNat _ _ (by omega)] at hin
        omega
      · rw [inRange_iff hnG, toNat_add_ofNat _ _ (by omega)] at hin
        omega
  have hpreF : FieldMul.Pre st1.data := by
    refine ⟨hpre.tMap.of_kept hk1, hpre.tNw, hpre.tAl, ?_, ?_, ?_⟩
    · rw [hk1']; exact (mG hpre hk1).shift (by decide)
    · rw [hk1']; unfold NoWrap; omega
    · rw [hk1']; unfold Apart; rw [gk]; omega
  refine call_leaf hpc1 hfm hpreF fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hax2, hdx2, hd2, hsv2⟩ := hQ
  have hprod : FieldMul.prod st1.data = tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + j) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b tprod
    rw [hg1]
    simp only [reg, hdi1, hsi1, hdx1, hcx1]
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsv2.1
  refine ⟨hpc2, hlt, heq, (hcs .r13 rfl).trans ((hreg .r13 (by simp [kept6])).trans hH.r13),
    (hcs .r14 rfl).trans ((hreg .r14 (by simp [kept6])).trans hH.r14),
    (hcs .rbx rfl).trans ((hreg .rbx (by simp [kept6])).trans hH.rbx), ?_,
    (hcs .r15 rfl).trans ((hreg .r15 (by simp [kept6])).trans hH.r15),
    (hcs .r12 rfl).trans ((hreg .r12 (by simp [kept6])).trans hH.r12),
    hax2.trans (by rw [hprod]), hdx2.trans (by rw [hprod]), hsp2.trans (by rw [hk1', BitVec.add_assoc]; rfl),
    fix_keep hpre hH.fix (X := fun p => InRange (G m) 864 p) (by
        intro p hp'; rw [hd2]; exact hf1 p hp') (fun _ h => h)
      ((hcs .rbp rfl).trans (hreg .rbp (by simp [kept6]))) (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1)⟩
  rw [hd2, hm1.word hwf (r := 0) (o := 64) (sz := 864) (by rw [hrg]; rfl) rfl (by decide), hc64]
  exact (load_eq (r := 0) rfl (mG hpre hkd) (by decide)).trans hH.cnt

/-- **Back from a tail element**: its product added; the next element or the exit. -/
theorem tback {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState)
    (hU : AtU k m j st) : Eventually (step1 Host.exe) (fun s => TH k m (j + 1) s ∨ EX k m s) st := by
  have hlt := hU.lt
  have heq := hU.eqn
  have hwf := wf_EG hpre hU.fix.kept 0
  have hm := match_EG hpre 0 hU.rsp
  let E := EG m st.data 0
  have hcnd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.load 0 64 8) (.bin .add .W64 (.lit 16) (.reg .r13)))).eval E
      = b → (b = true ↔ j + 1 < nOf m % 8) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hb
    rw [show E.load 0 64 8 = _ from (ld_EG hpre hU.fix.kept 0 (o := 64) (by decide)).trans hU.cnt,
      show E.regs .r13 = _ from hU.r13] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne]
    have e : BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * j) = BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [← BitVec.ofNat_add, show 16 + 16 * j = 16 * (j + 1) by omega]
    rw [e]
    constructor
    · intro h
      rcases Nat.lt_or_ge (j + 1) (nOf m % 8) with h' | h'
      · exact h'
      · exact absurd (by rw [show nOf m % 8 = j + 1 by omega]) h
    · intro h h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
  have hok := wU_ok
  simp only [uOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h13, h15⟩, h12⟩, h14⟩, hbx⟩, hk⟩, hmem⟩ := hok
  have hsum : ∀ c < 2, ∀ (st' : MachineState), Match E wU.S0 st'.data →
      BinOp.apply .xor .W64 (part m c j) ((tprod (gOf m) m.dmem (aP m) (bP m) (8 * nb m + j)).extractLsb' (64 * c) 64) =
        part m c (j + 1) := fun c _ _ _ => by
    simp only [BinOp.apply, low_W64, ext_W64, part, xs, BitVec.xor_assoc]
  have hfix : ∀ st' : MachineState, Match E wU.S0 st'.data → Fix m st' := fun st' hm' =>
    fix_keep hpre hU.fix (X := fun _ => False) (fun p _ => by rw [Match.dmem_eq hm' hwf hmem]; rfl)
      (fun _ h => h.elim)
      (hm'.regs .rbp _ (keepG_eq hk).2.1) hm'.df (hm'.kept hwf)
  have h15v : ∀ st' : MachineState, Match E wU.S0 st'.data → st'.data.regs.get64 .r15 = part m 0 (j + 1) :=
    fun st' hm' => by
      rw [hm'.regs .r15 _ h15]
      show BinOp.apply .xor .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rax) = _
      rw [hU.r15, hU.rax]
      exact hsum 0 (by decide) st' hm'
  have h12v : ∀ st' : MachineState, Match E wU.S0 st'.data → st'.data.regs.get64 .r12 = part m 1 (j + 1) :=
    fun st' hm' => by
      rw [hm'.regs .r12 _ h12]
      show BinOp.apply .xor .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .rdx) = _
      rw [hU.r12, hU.rdx]
      exact hsum 1 (by decide) st' hm'
  refine walk_then hp wU hwf (by walk_ret) hU.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have h1 := (hcnd _ hc.1).mp rfl
    refine ⟨hpc', h1, heq, ?_, (hm'.regs .r14 _ h14).trans hU.r14, (hm'.regs .rbx _ hbx).trans hU.rbx, ?_,
      h15v st' hm', h12v st' hm', (hm'.regs .rsp _ (keepG_eq hk).1).trans (eval_ptr rfl 32), hfix st' hm'⟩
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r13) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hU.r13, ← BitVec.ofNat_add, show 16 + 16 * j = 16 * (j + 1) by omega]
    · rw [Match.dmem_eq hm' hwf hmem]
      exact hU.cnt
  · have h1 : j + 1 = nOf m % 8 := by
      have := hcnd _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hn0 : nOf m ≠ 0 := fun h => by rw [h] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    have hrv : ∀ c, rv m c = part m c (j + 1) := fun c => by
      unfold rv
      simp only [hn0, heq, false_or, ↓reduceIte, h1]
    exact ⟨hpc', (h15v st' hm').trans (hrv 0).symm, (h12v st' hm').trans (hrv 1).symm, hfix st' hm'⟩

/-- **The exit**: the saves popped, the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  have hok := wX_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hsp, hax⟩, hdx⟩, hsv⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 (kept6.getD i .rax) = m.regs.get64 (kept6.getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, (hm'.regs .rax _ hax).trans hX.r15, (hm'.regs .rdx _ hdx).trans hX.r12, hd ▸ hX.fix.frame,
    fun q hq => ?_, hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    rw [hpc0, hld 48 (by decide), hX.fix.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
      cases q <;> simp_all [calleeSaved]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg 0 (by decide)
    · exact hreg 1 (by decide)
    · exact hreg 2 (by decide)
    · exact hreg 3 (by decide)
    · exact hreg 4 (by decide)
    · exact hreg 5 (by decide)

/-- The loops' measure and invariant. -/
def Inv (k : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop :=
  (∃ t, VH k m t st ∧ n = 2 * (nOf m % 8) + 3 * (nb m - t) + 1) ∨
    (∃ t, AtR k m t st ∧ n = 2 * (nOf m % 8) + 3 * (nb m - t)) ∨
    (∃ j, TH k m j st ∧ n = 2 * (nOf m % 8 - j)) ∨ (∃ j, AtU k m j st ∧ n = 2 * (nOf m % 8 - j) - 1)

/-- **The contract**: placed anywhere, `dot` returns the dot product of its two slices. -/
theorem spec {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hfm : Spec (Labels.label fmL) FieldMul.Pre FieldMul.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (pro hp hpre) fun st hP => Eventually.bind (toLoop hp hpre st hP) fun st h => ?_
  have step : ∀ n st, Inv k m n st →
      Eventually (step1 Host.exe) (fun s' => EX k m s' ∨ ∃ n' < n, Inv k m n' s') st := fun n st h => by
    rcases h with ⟨t, hH, rfl⟩ | ⟨t, hA, rfl⟩ | ⟨j, hT, rfl⟩ | ⟨j, hU, rfl⟩
    · exact Eventually.mono (vcall hp hmul hpre st hH) fun st' h' =>
        .inr ⟨_, by omega, .inr (.inl ⟨t, h', rfl⟩)⟩
    · refine Eventually.mono (vback hp hpre st hA) fun st' h' => ?_
      have hlt := hA.lt
      rcases h' with h' | h' | h'
      · exact .inr ⟨_, by omega, .inl ⟨t + 1, h', rfl⟩⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inl ⟨0, h', rfl⟩))⟩
      · exact .inl h'
    · have hlt := hT.lt
      exact Eventually.mono (tcall hp hfm hpre st hT) fun st' h' =>
        .inr ⟨_, by omega, .inr (.inr (.inr ⟨j, h', rfl⟩))⟩
    · have hlt := hU.lt
      refine Eventually.mono (tback hp hpre st hU) fun st' h' => ?_
      rcases h' with h' | h'
      · exact .inr ⟨_, by have := h'.lt; omega, .inr (.inr (.inl ⟨j + 1, h', rfl⟩))⟩
      · exact .inl h'
  have hfin : ∀ s, EX k m s → Eventually (step1 Host.exe) (fun s' => s'.pc = retOf m ∧
      rspOf s'.data = rspOf m + 8#64 ∧ Post m s'.data) s := fun s hX =>
    Eventually.mono (exit hp hpre s hX) fun _ h => h
  rcases h with hX | hH | hT
  · exact hfin st hX
  · exact Eventually.bind (Sym.loop (Q := EX k m) (Inv k m) step (.inl ⟨0, hH, rfl⟩ : Inv k m _ st)) hfin
  · exact Eventually.bind (Sym.loop (Q := EX k m) (Inv k m) step (.inr (.inr (.inl ⟨0, hT, rfl⟩)) : Inv k m _ st))
      hfin

end

end

end X86.Pilot.FieldDot
