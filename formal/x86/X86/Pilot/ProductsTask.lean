module

public import X86.Pilot.FoldStateTask
public import X86.Pilot.GkrKnown
public import X86.Spec.Kit
public import X86.Code.F.New_call_17
public meta import X86.Code.F.New_call_17
public meta import X86.Sym

/-!
# Pilot: the pool task of `gkr::products`, a lookup then three products per item

`products` (`crates/stable_prover/lean_vm_core/src/gkr.rs`): `parallel::map_collect(n, |k| eight_products(values, ones,
k))`, `eight_products` the identity eight times when `32 k >= values.len()` or rows `8k..8k + 8` are `known`, else the
eight lanes `(v[4p] * v[4p + 1]) * (v[4p + 2] * v[4p + 3])` of `v = values[32k..][..32]`. The task runs items `s..e`
(RSI, RDX) of the closure at RDI: `values` (address, length at 0 and 8), `ones` (16, 24), the output (32). Per item it
calls `gkr::known`, then `F128x8::mul_unreduced` and `Acc8::reduce` three times. The frame is aligned down to 32 bytes.
-/

namespace X86.Pilot.ProductsTask

open X86.Sym X86.Code.F.New_call_17
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub offE)
open X86.Pilot.FoldStateTask (mulL redL keepW frR ofN_eq toN subW lt64 shl7)

@[expose] public section

def knL : Label := "_RNvNtCs4nM0eZA0bsD_19stable_lean_vm_core3gkr5known"

/-- At the entry: the saves' area and the return address, 56 bytes from RSP - 48 (region 0). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- After the prologue: the frame from 32 below RSP (region 0, 32-byte aligned), the closure (1). -/
def SP : SState := (init [1280, 40] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]).withAlign 0 5
/-- An item's head, its store, the walks between calls: the frame. -/
def SH : SState := (init [1280] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- Back from a product: R13 the accumulator. -/
def SR : SState := (init [1280] [(.rsp, .ptr 0 32), (.r13, .ptr 0 992)]).withAlign 0 5
/-- Back from `known`: the frame (0), the item's 32 values (1), at the saved RDX - 8 and R15 - 24. -/
def SK : SState := (((init [1280, 512] [(.rsp, .ptr 0 32)]).withAlias (.load 0 48 8) 1 8).withAlias (.reg .r15) 1 24).withAlign
  0 5
/-- The second pair of children: the values at RBX - 40 and R14 - 56. -/
def SG : SState := (((init [1280, 512] [(.rsp, .ptr 0 32)]).withAlias (.reg .rbx) 1 40).withAlias (.reg .r14) 1 56).withAlign
  0 5
/-- The item's output, at the output's address plus `128 k`. -/
def oT : Sym := .bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.reg .r12) (.lit 7))
def SO : SState := ((init [1280, 128] [(.rsp, .ptr 0 32)]).withAlias oT 1 0).withAlign 0 5
/-- The exit: the saves' area, RBP 40 into it. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [33, 133] 10 SP
sym_walk wH := run code jumps [113] 33 SH
sym_walk wK := run code jumps [113] 46 SK
sym_walk wR1 := run code jumps [] 80 SR
sym_walk wG := run code jumps [] 83 SG
sym_walk wR2 := run code jumps [] 102 SR
sym_walk wM := run code jumps [] 105 SR
sym_walk wR3 := run code jumps [] 109 SR
sym_walk wB := run code jumps [113] 112 SH
sym_walk wT := run code jumps [33, 133] 113 SO
sym_walk wX := run code jumps [] 133 SX

/-- RSP after the alignment, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1248)
/-- A value pointer as the binary keeps it: `c` plus `512 k` plus `values`. -/
def vpS (c : Nat) : Sym := .bin .add .W64 (.lit c) (.bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.lit 9)) (.load 1 0 8))

/-- The callee-saved registers the walks keep. -/
def keepR : List Reg64 := [.rbp, .r12, .r14, .r15, .rbx]

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) && wE.S0.reg .rdi == some (.reg .rdi) &&
    wE.S0.reg .rsi == some (.reg .rsi) && wE.S0.reg .rdx == some (.reg .rdx) &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wP_0 : (wP.S0.reg .rbp == some (.reg .rbp) && writesWithin wP.S0 [(0, 88, 96)] &&
    wP.S0.regions == [1280, 40]) = true := by decide +kernel

theorem wP_1 : (wP.S1.reg .r12 == some (.reg .rsi) && wP.S1.reg .rdx == some (vpS 8) && wP.S1.reg .r15 == some (vpS 24) &&
    wP.S1.reg .rbx == some (vpS 40) && wP.S1.reg .r14 == some (vpS 56) && wP.S1.reg .rsp == some (.ptr 0 32) &&
    wP.S1.reg .rbp == some (.reg .rbp) &&
    loadSym wP.S1.mem 0 56 8 == .load 1 24 8 && loadSym wP.S1.mem 0 64 8 == .load 1 16 8 &&
    loadSym wP.S1.mem 0 72 8 == .load 1 32 8 && loadSym wP.S1.mem 0 80 8 == .load 1 8 8 &&
    loadSym wP.S1.mem 0 88 8 == .reg .rdx && writesWithin wP.S1 [(0, 56, 96)] && wP.S1.regions == [1280, 40]) = true := by
  decide +kernel

/-- The identity, eight times from frame offset 96. -/
def onesOk (S : SState) : Bool :=
  (List.range 8).all fun p => loadSym S.mem 0 (96 + 16 * p) 8 == .lit 1 && loadSym S.mem 0 (104 + 16 * p) 8 == .lit 0

theorem wH_0 : (keepR.all (fun q => wH.S0.reg q == some (.reg q)) && wH.S0.reg .rdx == some (.reg .rdx) &&
    wH.S0.reg .rsp == some (.ptr 0 32) && onesOk wH.S0 && writesWithin wH.S0 [(0, 96, 224)] &&
    wH.S0.regions == [1280]) = true := by decide +kernel

/-- The item's remaining values, `values.len() - 32 k`. -/
def remS : Sym := .bin .sub .W64 (.load 0 80 8) (.bin .shl .W64 (.reg .r12) (.lit 5))

theorem wH_1 : (keepR.all (fun q => wH.S1.reg q == some (.reg q)) && wH.S1.reg .rdi == some (.load 0 64 8) &&
    wH.S1.reg .rsi == some (.load 0 56 8) && wH.S1.reg .rdx == some (.bin .mul .W64 (.reg .r12) (.lit 8)) &&
    wH.S1.reg .rcx == some (.lit 8) && wH.S1.reg .rsp == some (.ptr 0 24) && wH.S1.reg .r13 == some remS &&
    loadSym wH.S1.mem 0 48 8 == .reg .rdx && writesWithin wH.S1 [(0, 24, 32), (0, 48, 56)] &&
    wH.S1.regions == [1280]) = true := by decide +kernel

/-- Child `c`'s lanes from frame offset `o`: lane `p` the value `4 p + c` of the item's (region 1 at `16 (4 p + c)`). -/
def childOk (S : SState) (o c : Nat) : Bool :=
  (List.range 8).all fun p => (List.range 2).all fun h =>
    loadSym S.mem 0 (o + 16 * p + 8 * h) 8 == .load 1 (64 * p + 16 * c + 8 * h) 8

theorem wK_1 : (keepR.all (fun q => wK.S1.reg q == some (.reg q)) && wK.S1.reg .rdi == some (.ptr 0 992) &&
    wK.S1.reg .rsi == some (.ptr 0 480) && wK.S1.reg .rdx == some (.ptr 0 608) && wK.S1.reg .rsp == some (.ptr 0 24) &&
    wK.S1.reg .r13 == some (.ptr 0 992) && childOk wK.S1 480 0 && childOk wK.S1 608 1 &&
    writesWithin wK.S1 [(0, 24, 32), (0, 480, 736)] && wK.S1.regions == [1280, 512]) = true := by decide +kernel

theorem wK_2 : (keepR.all (fun q => wK.S2.reg q == some (.reg q)) && wK.S2.reg .rdx == some (.load 0 48 8) &&
    wK.S2.reg .rsp == some (.ptr 0 32) && onesOk wK.S2 && writesWithin wK.S2 [(0, 96, 224)] &&
    wK.S2.regions == [1280, 512]) = true := by decide +kernel

/-- A walk to `reduce` with the accumulator and the result at frame offset `o`. -/
def redOk (S : SState) (o : Nat) : Bool :=
  keepR.all (fun q => S.reg q == some (.reg q)) && S.reg .rdi == some (.ptr 0 o) && S.reg .rsi == some (.ptr 0 992) &&
    S.reg .rsp == some (.ptr 0 24) && S.reg .r13 == some (.ptr 0 992) && writesWithin S [(0, 24, 32)] &&
    S.regions == [1280]

theorem wR1_ok : redOk wR1.S0 224 = true := by decide +kernel
theorem wR2_ok : redOk wR2.S0 352 = true := by decide +kernel
theorem wR3_ok : redOk wR3.S0 96 = true := by decide +kernel

theorem wG_ok : (keepR.all (fun q => wG.S0.reg q == some (.reg q)) && wG.S0.reg .rdi == some (.ptr 0 992) &&
    wG.S0.reg .rsi == some (.ptr 0 736) && wG.S0.reg .rdx == some (.ptr 0 864) && wG.S0.reg .rsp == some (.ptr 0 24) &&
    wG.S0.reg .r13 == some (.ptr 0 992) && childOk wG.S0 736 2 && childOk wG.S0 864 3 &&
    writesWithin wG.S0 [(0, 24, 32), (0, 736, 992)] && wG.S0.regions == [1280, 512]) = true := by decide +kernel

theorem wM_ok : (keepR.all (fun q => wM.S0.reg q == some (.reg q)) && wM.S0.reg .rdi == some (.ptr 0 992) &&
    wM.S0.reg .rsi == some (.ptr 0 224) && wM.S0.reg .rdx == some (.ptr 0 352) && wM.S0.reg .rsp == some (.ptr 0 24) &&
    wM.S0.reg .r13 == some (.ptr 0 992) && writesWithin wM.S0 [(0, 24, 32)] && wM.S0.regions == [1280]) = true := by
  decide +kernel

theorem wB_ok : (keepR.all (fun q => wB.S0.reg q == some (.reg q)) && wB.S0.reg .rdx == some (.load 0 48 8) &&
    wB.S0.reg .rsp == some (.ptr 0 32) && wB.S0.mem == []) = true := by decide +kernel

theorem wT_ok : (wT.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    wT.S0.reg .rdx == some (.bin .add .W64 (.lit 512) (.reg .rdx)) &&
    wT.S0.reg .r15 == some (.bin .add .W64 (.lit 512) (.reg .r15)) &&
    wT.S0.reg .rbx == some (.bin .add .W64 (.lit 512) (.reg .rbx)) &&
    wT.S0.reg .r14 == some (.bin .add .W64 (.lit 512) (.reg .r14)) && wT.S0.reg .rsp == some (.ptr 0 32) &&
    wT.S0.reg .rbp == some (.reg .rbp) &&
    (List.range 16).all (fun w => loadSym wT.S0.mem 1 (8 * w) 8 == .load 0 (96 + 8 * w) 8) &&
    writesWithin wT.S0 [(1, 0, 128)] && wT.S0.regions == [1280, 128]) = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) &&
    [0, 1, 2, 3, 4, 5].all (fun i => wX.S0.reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) ==
      some (.load 0 (8 * i) 8)) && wX.S0.mem == []) = true := by decide +kernel

/-! ## The model -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def vP (m : MachineData) : BitVec 64 := word m.dmem (clOf m)
def vNw (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def oP (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def oNw (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def uP (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 32)
def vN (m : MachineData) : Nat := (vNw m).toNat
def oN (m : MachineData) : Nat := (oNw m).toNat

/-- Item `k`'s 32 values, value `x`'s limb `h`. -/
def vB (m : MachineData) (k : Nat) : BitVec 64 := vP m + BitVec.ofNat 64 (512 * k)
def vw (m : MachineData) (k x h : Nat) : BitVec 64 := word m.dmem (vB m k + BitVec.ofNat 64 (16 * x + 8 * h))
/-- Rows `8k..8k + 8` all in `ones`. -/
def kn (m : MachineData) (k : Nat) : Bool :=
  GkrKnown.known m.dmem (oP m) (oN m) (BitVec.ofNat 64 (8 * k)) (BitVec.ofNat 64 8)
/-- Lane `p`'s products, coefficient `c`: `v[4p] * v[4p + 1]`, `v[4p + 2] * v[4p + 3]`, and theirs. -/
def p01 (m : MachineData) (k p c : Nat) : BitVec 64 :=
  mulE (vw m k (4 * p) 0) (vw m k (4 * p) 1) (vw m k (4 * p + 1) 0) (vw m k (4 * p + 1) 1) c
def p23 (m : MachineData) (k p c : Nat) : BitVec 64 :=
  mulE (vw m k (4 * p + 2) 0) (vw m k (4 * p + 2) 1) (vw m k (4 * p + 3) 0) (vw m k (4 * p + 3) 1) c
def prd (m : MachineData) (k p c : Nat) : BitVec 64 := mulE (p01 m k p 0) (p01 m k p 1) (p23 m k p 0) (p23 m k p 1) c
/-- `F128::ONE`'s coefficient `c`. -/
def one (c : Nat) : BitVec 64 := if c = 0 then 1 else 0
/-- `eight_products(values, ones, k)`, lane `p`, coefficient `c`. -/
def outW (m : MachineData) (k p c : Nat) : BitVec 64 :=
  if vN m ≤ 32 * k ∨ kn m k = true then one c else prd m k p c
/-- Item `k`'s output. -/
def uE (m : MachineData) (k : Nat) : BitVec 64 := uP m + BitVec.ofNat 64 (128 * k)

/-- The saves' area, the frame (32 below the aligned RSP), the stack the task may use. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1280
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1360

/-- Items `s..k` written. -/
def Prog (m : MachineData) (d : DataMem) (k : Nat) : Prop :=
  ∀ k', sOf m ≤ k' → k' < k → ∀ p < 8, ∀ c < 2, word d (uE m k' + BitVec.ofNat 64 (16 * p + 8 * c)) = outW m k' p c

section
variable [Host]

/-- The precondition: the items' 32-value offsets below `2^64` (`eight_products`' shifts), each item's values whole
when it has any (the Rust's `values` is padded to a multiple of 128; else the binary's `ud2`); the stack, the closure,
`values`, `ones`, the range's outputs and `reduce`'s table data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  eB : 512 * eOf m < 2 ^ 64
  vL : ∀ k, sOf m ≤ k → k < eOf m → 32 * k < vN m → 32 * k + 32 ≤ vN m
  kLo : 1360 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1368
  kNw : NoWrap (T m) 1368
  cMap : Mapped m.dmem (clOf m) 40
  cNw : NoWrap (clOf m) 40
  vMap : Mapped m.dmem (vP m) (16 * vN m)
  vNw' : NoWrap (vP m) (16 * vN m)
  oMap : Mapped m.dmem (oP m) (16 * oN m)
  oNw' : NoWrap (oP m) (16 * oN m)
  uMap : Mapped m.dmem (uE m (sOf m)) (128 * (eOf m - sOf m))
  uNw : NoWrap (uE m (sOf m)) (128 * (eOf m - sOf m))
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  t0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  cK : Apart (clOf m) 40 (T m) 1368
  vK : Apart (vP m) (16 * vN m) (T m) 1368
  oK : Apart (oP m) (16 * oN m) (T m) 1368
  uK : Apart (uE m (sOf m)) (128 * (eOf m - sOf m)) (T m) 1368
  tK : Apart AccReduce.T 16 (T m) 1368
  vU : Apart (vP m) (16 * vN m) (uE m (sOf m)) (128 * (eOf m - sOf m))
  oU : Apart (oP m) (16 * oN m) (uE m (sOf m)) (128 * (eOf m - sOf m))
  tU : Apart AccReduce.T 16 (uE m (sOf m)) (128 * (eOf m - sOf m))

/-- The postcondition: each item's eight products; nothing written but the outputs and the stack below the return
address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ k, sOf m ≤ k → k < eOf m → ∀ p < 8, ∀ c < 2,
    word m'.dmem (uE m k + BitVec.ofNat 64 (16 * p + 8 * c)) = outW m k p c) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (uE m (sOf m)) (128 * (eOf m - sOf m)) p ∨ InRange (T m) 1360 p) ∧
    Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point after the prologue keeps: RBP, the saves, the return address. -/
structure Fix (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  sv : ∀ i < 6, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
    m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)
  ret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem

/-- The frame's constants. -/
structure Cst (m : MachineData) (st : MachineState) : Prop where
  c56 : word st.data.dmem (G m + BitVec.ofNat 64 56) = oNw m
  c64 : word st.data.dmem (G m + BitVec.ofNat 64 64) = oP m
  c72 : word st.data.dmem (G m + BitVec.ofNat 64 72) = uP m
  c80 : word st.data.dmem (G m + BitVec.ofNat 64 80) = vNw m
  c88 : word st.data.dmem (G m + BitVec.ofNat 64 88) = m.regs.get64 .rdx

/-- Written so far: the outputs below item `k`, and the stack. -/
def Fr (m : MachineData) (k : Nat) (p : BitVec 64) : Prop :=
  ((uE m (sOf m)).toNat ≤ p.toNat ∧ p.toNat < (uE m (sOf m)).toNat + 128 * (k - sOf m)) ∨
    ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 1360)

/-- What every point of item `k` keeps. -/
structure Base (m : MachineData) (k : Nat) (st : MachineState) : Prop where
  ke : k ≤ eOf m
  fix : Fix m st
  cst : Cst m st
  frame : SameOutside m.dmem st.data.dmem (Fr m k)
  done : Prog m st.data.dmem k

/-- At item `k`'s head. -/
structure OH (kk : Nat) (m : MachineData) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 33)
  ge : sOf m ≤ k
  lt : k < eOf m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 k
  rdx : st.data.regs.get64 .rdx = vB m k + BitVec.ofNat 64 8
  r15 : st.data.regs.get64 .r15 = vB m k + BitVec.ofNat 64 24
  rbx : st.data.regs.get64 .rbx = vB m k + BitVec.ofNat 64 40
  r14 : st.data.regs.get64 .r14 = vB m k + BitVec.ofNat 64 56
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  base : Base m k st

/-- Back from `known`. -/
structure AtK (kk : Nat) (m : MachineData) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 46)
  ge : sOf m ≤ k
  lt : k < eOf m
  vlt : 32 * k < vN m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (vN m - 32 * k)
  al : low .W8 (st.data.regs.get64 .rax) = if kn m k then 1 else 0
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 k
  r15 : st.data.regs.get64 .r15 = vB m k + BitVec.ofNat 64 24
  rbx : st.data.regs.get64 .rbx = vB m k + BitVec.ofNat 64 40
  r14 : st.data.regs.get64 .r14 = vB m k + BitVec.ofNat 64 56
  w48 : word st.data.dmem (G m + BitVec.ofNat 64 48) = vB m k + BitVec.ofNat 64 8
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  base : Base m k st

/-- Between the products, at `pcO`: the item has values and is not known. -/
structure Mid (kk : Nat) (m : MachineData) (k pcO : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + pcO)
  ge : sOf m ≤ k
  lt : k < eOf m
  vl : 32 * k + 32 ≤ vN m
  nk : kn m k = false
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 k
  r15 : st.data.regs.get64 .r15 = vB m k + BitVec.ofNat 64 24
  rbx : st.data.regs.get64 .rbx = vB m k + BitVec.ofNat 64 40
  r14 : st.data.regs.get64 .r14 = vB m k + BitVec.ofNat 64 56
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 992
  w48 : word st.data.dmem (G m + BitVec.ofNat 64 48) = vB m k + BitVec.ofNat 64 8
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  base : Base m k st

/-- The accumulator at frame offset 992: the Karatsuba products of `a`'s and `b`'s elements. -/
def AccD (m : MachineData) (a b : Nat → Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, ∀ q < 2, word d (G m + BitVec.ofNat 64 (992 + offE e c q)) =
    (MulUnreduced.kar c (a e 0) (a e 1) (b e 0) (b e 1)).extractLsb' (64 * q) 64

/-- Eight elements at frame offset `o`. -/
def ElD (m : MachineData) (o : Nat) (f : Nat → Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ e < 8, ∀ c < 2, word d (G m + BitVec.ofNat 64 (o + 16 * e + 8 * c)) = f e c

/-- At the store. -/
structure AtS (kk : Nat) (m : MachineData) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 113)
  ge : sOf m ≤ k
  lt : k < eOf m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 k
  rdx : st.data.regs.get64 .rdx = vB m k + BitVec.ofNat 64 8
  r15 : st.data.regs.get64 .r15 = vB m k + BitVec.ofNat 64 24
  rbx : st.data.regs.get64 .rbx = vB m k + BitVec.ofNat 64 40
  r14 : st.data.regs.get64 .r14 = vB m k + BitVec.ofNat 64 56
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  base : Base m k st
  res : ElD m 96 (outW m k) st.data.dmem

/-- Past the last item. -/
structure EX (kk : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 133)
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (uE m (sOf m)) (128 * (eOf m - sOf m)) p ∨ InRange (T m) 1360 p)
  done : Prog m st.data.dmem (eOf m)

end

/-! ## Geometry -/

theorem geo {m : MachineData} (hpre : (rspOf m).toNat ≥ 1360) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 1280 ∧
      (T m).toNat = (rspOf m).toNat - 1360 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem g_add {m : MachineData} (h : (rspOf m).toNat ≥ 1360) {o : Nat} (ho : o ≤ 1280) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨hsa, hg, ht⟩ := geo h
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by omega)]

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [Host]

theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat % 32 = 0 ∧ (T m).toNat ≤ (G m).toNat ∧ (G m).toNat + 1280 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T m).toNat + 1360 = (rspOf m).toNat ∧ (T m).toNat + 1368 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem mapT {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 1280) :
    Mapped d (G m + BitVec.ofNat 64 o) n ∧ NoWrap (G m + BitVec.ofNat 64 o) n := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have e := g_add hpre.kLo (o := o) (by omega)
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (b := G m + BitVec.ofNat 64 o) (n' := n) (by rw [e]; omega)
    (by rw [e]; omega)).of_kept hk, by unfold NoWrap; rw [e]; omega⟩

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 1280 ∧ NoWrap (G m) 1280 := by
  have h := mapT hpre hk (o := 0) (n := 1280) (by decide)
  rwa [BitVec.add_zero] at h

/-- A frame word keeps its value outside a write. -/
theorem keepG {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 1280)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 8 ≤ p.toNat) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hg := g_add hpre.kLo (o := o) (by omega)
  exact keepW hf (by omega) fun p hp => by rw [hg]; exact hX p hp

/-- Eight frame elements keep their values outside a write. -/
theorem elKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 128 ≤ 1280) (hX : ∀ p, X p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 128 ≤ p.toNat)
    {f : Nat → Nat → BitVec 64} (h : ElD m o f d) : ElD m o f d' := fun e he c hc => by
  rw [keepG hpre hf (o := o + 16 * e + 8 * c) (by omega) fun p hp => by have := hX p hp; omega]
  exact h e he c hc

/-- An output word's address. -/
theorem uE_nat {m : MachineData} (hpre : Pre m) {k : Nat} (h1 : sOf m ≤ k) (h2 : k < eOf m) {o : Nat} (ho : o < 128) :
    (uE m k + BitVec.ofNat 64 o).toNat = (uE m (sOf m)).toNat + 128 * (k - sOf m) + o := by
  have u0 := hpre.uNw
  unfold NoWrap at u0
  have hk : uE m k = uE m (sOf m) + BitVec.ofNat 64 (128 * (k - sOf m)) := by
    unfold uE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * sOf m + 128 * (k - sOf m) = 128 * k by omega]
  have h3 : 128 * (k - sOf m) + 128 ≤ 128 * (eOf m - sOf m) := by omega
  rw [hk, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The loop's frame writes: the calls' return slot, the saved pointer, the elements. -/
def LW (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 56) ∨ ((G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1280)

theorem base_keep {m : MachineData} (hpre : Pre m) {k : Nat} {st st' : MachineState} (hB : Base m k st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → LW m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Base m k st' := by
  obtain ⟨hga, h1, h2, h3, h4, h5⟩ := gp hpre
  have uK := hpre.uK
  have u0 := hpre.uNw
  unfold Apart at uK
  unfold NoWrap at u0
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; have := hX p hp; unfold LW at this; omega
  have hc : ∀ o, 56 ≤ o → o + 8 ≤ 96 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1' h2' => keepG hpre hf (by omega) fun p hp => by have := hX p hp; unfold LW at this; omega
  refine ⟨hB.ke, ⟨hrbp.trans hB.fix.rbp, fun i hi => (hw _ (by omega)).trans (hB.fix.sv i hi), (hw 48 (by decide)).trans hB.fix.ret,
    hdf.trans hB.fix.df, hB.fix.kept.trans hk⟩,
    ⟨(hc 56 (by decide) (by decide)).trans hB.cst.c56, (hc 64 (by decide) (by decide)).trans hB.cst.c64,
      (hc 72 (by decide) (by decide)).trans hB.cst.c72, (hc 80 (by decide) (by decide)).trans hB.cst.c80,
      (hc 88 (by decide) (by decide)).trans hB.cst.c88⟩,
    (hB.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (by have := hX p h; unfold LW at this; omega), ?_⟩
  intro k' g1 g2 p hp c hc'
  have hke := hB.ke
  have e := uE_nat hpre g1 (Nat.lt_of_lt_of_le g2 hB.ke) (o := 16 * p + 8 * c) (by omega)
  rw [keepW hf (by rw [e]; omega) fun q hq => by have := hX q hq; unfold LW at this; rw [e]; omega]
  exact hB.done k' g1 g2 p hp c hc'

end

/-! ## Helpers -/

theorem al_test {x : BitVec 64} {b : Bool} (h : low .W8 x = if b then 1 else 0) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = !b := by
  simp only [CmpOp.apply, BinOp.apply, low_ext, BitVec.and_self, h]
  cases b <;> decide

/-- A walk's frame writes inside `lo..hi`. -/
theorem inLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun q => decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : g + lo ≤ x ∧ x < g + hi := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- A walk's frame writes missing `o..o + n`. -/
theorem outLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {o n : Nat}
    (hl : lim.all (fun q => decide (q.2.2 ≤ o) || decide (o + n ≤ q.2.1)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : x < g + o ∨ g + o + n ≤ x := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- A walk's frame writes, the loop's. -/
theorem lwLim {m : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => (decide (24 ≤ q.2.1) && decide (q.2.2 ≤ 56)) || (decide (96 ≤ q.2.1) && decide (q.2.2 ≤ 1280))) = true)
    {p : BitVec 64} (h : ∃ q ∈ lim, (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) : LW m p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold LW
  omega

/-! ## `known` reads only its ranges -/

theorem halve_spec (d : DataMem) (P key : BitVec 64) : ∀ size base, 1 ≤ size →
    base ≤ GkrKnown.halve d P key size base ∧ GkrKnown.halve d P key size base < base + size := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base h1
    have e := GkrKnown.halve.eq_def d P key size base
    by_cases hs : size ≤ 1
    · simp only [hs, ↓reduceIte] at e
      rw [e]
      omega
    · simp only [hs, ↓reduceIte] at e
      rw [e]
      by_cases hc : (word d (P + BitVec.ofNat 64 (16 * (base + size / 2) + 8))).toNat < key.toNat
      · simp only [hc, ↓reduceIte]
        have := ih (size - size / 2) (by omega) (base + size / 2) (by omega)
        omega
      · simp only [hc, ↓reduceIte]
        have := ih (size - size / 2) (by omega) base (by omega)
        omega

theorem halve_congr {d d' : DataMem} {P key : BitVec 64} {len : Nat}
    (h : ∀ o, o + 8 ≤ 16 * len → word d' (P + BitVec.ofNat 64 o) = word d (P + BitVec.ofNat 64 o)) :
    ∀ size base, base + size ≤ len → GkrKnown.halve d' P key size base = GkrKnown.halve d P key size base := by
  intro size
  induction size using Nat.strongRecOn with
  | ind size ih =>
    intro base h1
    rw [GkrKnown.halve.eq_def d' P key size base, GkrKnown.halve.eq_def d P key size base]
    by_cases hs : size ≤ 1
    · simp only [hs, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      rw [h _ (by omega)]
      by_cases hc : (word d (P + BitVec.ofNat 64 (16 * (base + size / 2) + 8))).toNat < key.toNat
      · simp only [hc, ↓reduceIte]
        exact ih _ (by omega) _ (by omega)
      · simp only [hc, ↓reduceIte]
        exact ih _ (by omega) _ (by omega)

theorem known_congr {d d' : DataMem} {P : BitVec 64} {len : Nat} {first n : BitVec 64}
    (h : ∀ o, o + 8 ≤ 16 * len → word d' (P + BitVec.ofNat 64 o) = word d (P + BitVec.ofNat 64 o)) :
    GkrKnown.known d' P len first n = GkrKnown.known d P len first n := by
  have hs : GkrKnown.search d' P (first + n) len = GkrKnown.search d P (first + n) len := by
    unfold GkrKnown.search
    by_cases h0 : len = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      have hb := halve_spec d P (first + n) len 0 (by omega)
      rw [halve_congr h len 0 (by omega), h _ (by omega)]
  unfold GkrKnown.known
  simp only [hs]
  by_cases hi : GkrKnown.search d P (first + n) len < len
  · rw [h _ (by omega)]
  · simp only [hi, decide_false, Bool.false_and]

section
variable [Host]

/-! ## The callees' contracts over the frame -/

theorem mulPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {oS oR : Nat}
    (hs : MulUnreduced.selfOf d = G m + BitVec.ofNat 64 oS) (hr : MulUnreduced.rhsOf d = G m + BitVec.ofNat 64 oR)
    (ho : MulUnreduced.outOf d = G m + BitVec.ofNat 64 992) (hsp : rspOf d = G m + BitVec.ofNat 64 24)
    (h1 : oS % 32 = 0) (h2 : oR % 32 = 0) (h3 : 32 ≤ oS) (h4 : 32 ≤ oR) (h5 : oS + 128 ≤ 992) (h6 : oR + 128 ≤ 992)
    (h7 : oS + 128 ≤ oR ∨ oR + 128 ≤ oS) : MulUnreduced.Pre d := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have eS := g_add hpre.kLo (o := oS) (by omega)
  have eR := g_add hpre.kLo (o := oR) (by omega)
  have eO := g_add hpre.kLo (o := 992) (by decide)
  have eK := g_add hpre.kLo (o := 24) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact (mapT hpre hk (by omega)).1
  · rw [hs]; exact (mapT hpre hk (by omega)).2
  · rw [hr]; exact (mapT hpre hk (by omega)).1
  · rw [hr]; exact (mapT hpre hk (by omega)).2
  · rw [ho]; exact (mapT hpre hk (by decide)).1
  · rw [ho]; exact (mapT hpre hk (by decide)).2
  · rw [hsp]; exact (mapT hpre hk (by decide)).1
  · rw [hsp]; exact (mapT hpre hk (by decide)).2
  · rw [hs, eS]; omega
  · rw [hr, eR]; omega
  · rw [ho, eO]; omega
  · rw [hs, hr]; unfold Apart; rw [eS, eR]; omega
  · rw [hs, ho]; unfold Apart; rw [eS, eO]; omega
  · rw [hs, hsp]; unfold Apart; rw [eS, eK]; omega
  · rw [hr, ho]; unfold Apart; rw [eR, eO]; omega
  · rw [hr, hsp]; unfold Apart; rw [eR, eK]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega

theorem redPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {oO : Nat}
    (ha : AccReduce.accOf d = G m + BitVec.ofNat 64 992) (ho : AccReduce.outOf d = G m + BitVec.ofNat 64 oO)
    (hsp : rspOf d = G m + BitVec.ofNat 64 24) (h1 : oO % 32 = 0) (h2 : 32 ≤ oO) (h3 : oO + 128 ≤ 992)
    (ht : ∀ o, o + 8 ≤ 16 → word d.dmem (AccReduce.T + BitVec.ofNat 64 o) = word m.dmem (AccReduce.T + BitVec.ofNat 64 o)) :
    AccReduce.Pre d := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have eA := g_add hpre.kLo (o := 992) (by decide)
  have eO := g_add hpre.kLo (o := oO) (by omega)
  have eK := g_add hpre.kLo (o := 24) (by decide)
  have tK := hpre.tK
  have t0' := hpre.tNw
  unfold Apart at tK
  unfold NoWrap at t0'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.tMap.of_kept hk, hpre.tNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact (mapT hpre hk (by decide)).1
  · rw [ha]; exact (mapT hpre hk (by decide)).2
  · rw [ho]; exact (mapT hpre hk (by omega)).1
  · rw [ho]; exact (mapT hpre hk (by omega)).2
  · rw [hsp]; exact (mapT hpre hk (by decide)).1
  · rw [hsp]; exact (mapT hpre hk (by decide)).2
  · have := ht 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; exact hpre.t0
  · rw [ht 8 (by decide)]; exact hpre.t1
  · rw [ha, eA]; omega
  · rw [ho, eO]; omega
  · rw [ha, ho]; unfold Apart; rw [eA, eO]; omega
  · rw [ha, hsp]; unfold Apart; rw [eA, eK]; omega
  · rw [ha]; unfold Apart; rw [eA]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega
  · rw [ho]; unfold Apart; rw [eO]; omega
  · rw [hsp]; unfold Apart; rw [eK]; omega

/-- `mul_unreduced`'s products, from its operands' elements in the frame. -/
theorem mulGet {m : MachineData} (hpre : Pre m) {d d' : MachineData} {oS oR : Nat}
    (hs : MulUnreduced.selfOf d = G m + BitVec.ofNat 64 oS) (hr : MulUnreduced.rhsOf d = G m + BitVec.ofNat 64 oR)
    (ho : MulUnreduced.outOf d = G m + BitVec.ofNat 64 992) {a b : Nat → Nat → BitVec 64}
    (ha : ElD m oS a d.dmem) (hb : ElD m oR b d.dmem) (hQ : MulUnreduced.Post d d') :
    AccD m a b d'.dmem ∧ SameOutside d.dmem d'.dmem (fun p => (G m).toNat + 992 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1248) ∧
      Saved d d' := by
  obtain ⟨hout, hf, hsv⟩ := hQ
  have eO := g_add hpre.kLo (o := 992) (by decide)
  refine ⟨fun e he c hc q hq => ?_, hf.mono fun p h => ?_, hsv⟩
  · have h0 := hout e he c hc q hq
    rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
    rw [show 992 + offE e c q = 992 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h0]
    have hA : ∀ h < 2, MulUnreduced.aW d e h = a e h := fun h hh => by
      unfold MulUnreduced.aW
      rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add, show oS + (16 * e + 8 * h) = oS + 16 * e + 8 * h by omega]
      exact ha e he h hh
    have hB : ∀ h < 2, MulUnreduced.bW d e h = b e h := fun h hh => by
      unfold MulUnreduced.bW
      rw [hr, BitVec.add_assoc, ← BitVec.ofNat_add, show oR + (16 * e + 8 * h) = oR + 16 * e + 8 * h by omega]
      exact hb e he h hh
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
  · rw [ho, inRange_iff (mapT hpre (Kept.refl _) (o := 992) (n := 256) (by decide)).2, eO] at h
    exact ⟨h.1, by omega⟩

/-- `reduce`'s products, from the accumulator. -/
theorem redGet {m : MachineData} (hpre : Pre m) {d d' : MachineData} {oO : Nat} (hoO : oO + 128 ≤ 992)
    (ha : AccReduce.accOf d = G m + BitVec.ofNat 64 992) (ho : AccReduce.outOf d = G m + BitVec.ofNat 64 oO)
    {a b : Nat → Nat → BitVec 64} (hacc : AccD m a b d.dmem) (hQ : AccReduce.Post d d') :
    ElD m oO (fun e c => mulE (a e 0) (a e 1) (b e 0) (b e 1) c) d'.dmem ∧
      SameOutside d.dmem d'.dmem (fun p => (G m).toNat + oO ≤ p.toNat ∧ p.toNat < (G m).toNat + oO + 128) ∧ Saved d d' := by
  obtain ⟨hout, hf, hsv⟩ := hQ
  have eO := g_add hpre.kLo (o := oO) (by omega)
  refine ⟨fun e he c hc => ?_, hf.mono fun p h => ?_, hsv⟩
  · have h0 := hout e he c hc
    rw [ho, BitVec.add_assoc, ← BitVec.ofNat_add, show oO + (16 * e + 8 * c) = oO + 16 * e + 8 * c by omega] at h0
    rw [h0]
    have hw : ∀ h < 2, AccReduce.accW d e c h = (MulUnreduced.kar c (a e 0) (a e 1) (b e 0) (b e 1)).extractLsb' (64 * h) 64 :=
      fun h hh => by
        unfold AccReduce.accW
        rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hacc e he c hc h hh
    rw [hw 0 (by decide), hw 1 (by decide)]
    rfl
  · rw [ho, inRange_iff (mapT hpre (Kept.refl _) (o := oO) (n := 128) (by omega)).2, eO] at h
    exact ⟨h.1, by omega⟩

/-! ## Environments -/

theorem envF {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 32) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) ret) SH st.data ∧
      ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) ret) =
        word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hga, _, _, _, _, _⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  refine ⟨Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _), ?_, fun o ho => load_eq (r := 0) rfl hmG ho⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) ret) (init [1280] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega)

theorem matchR {m : MachineData} (hpre : Pre m) {st : MachineState} (hsp : rspOf st.data = G m + BitVec.ofNat 64 32)
    (h13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 992) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) ret) SR st.data := by
  obtain ⟨hga, _, _, _, _, _⟩ := gp hpre
  have h0 : Match (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) ret)
      (init [1280] [(.rsp, .ptr 0 32), (.r13, .ptr 0 992)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, h13.trans (eval_ptr rfl 992).symm, trivial⟩ trivial
      trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega)

theorem vB_nat {m : MachineData} (hpre : Pre m) {k : Nat} (hv : 32 * k + 32 ≤ vN m) {o : Nat} (ho : o < 512) :
    (vB m k + BitVec.ofNat 64 o).toNat = (vP m).toNat + 512 * k + o := by
  have v0 := hpre.vNw'
  unfold NoWrap at v0
  unfold vB
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame and item `k`'s values. -/
theorem wfV {m : MachineData} (hpre : Pre m) {k : Nat} (hv : 32 * k + 32 ≤ vN m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d [(G m, 1280), (vB m k, 512)] (fun _ => 0) ret).WF := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have vK := hpre.vK
  have v0 := hpre.vNw'
  unfold Apart at vK
  unfold NoWrap at v0
  have e := vB_nat hpre hv (o := 0) (by decide)
  rw [BitVec.add_zero] at e
  have a1 : Apart (G m) 1280 (vB m k) 512 := by unfold Apart; omega
  have n1 : NoWrap (vB m k) 512 := by unfold NoWrap; omega
  have m1 : Mapped d.dmem (vB m k) 512 :=
    (mapped_sub hpre.vMap hpre.vNw' (b := vB m k) (n' := 512) (by omega) (by omega)).of_kept hk
  exact Env.wf_of ⟨⟨hmG, hnG⟩, ⟨m1, n1⟩, trivial⟩ (by simp [a1])

/-- Item `k`'s values keep the input's, outside the frame written so far. -/
theorem vkeep {m : MachineData} (hpre : Pre m) {k : Nat} (hv : 32 * k + 32 ≤ vN m) {j : Nat} {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m j)) (hj : j ≤ eOf m) {o : Nat} (ho : o + 8 ≤ 512) :
    word d (vB m k + BitVec.ofNat 64 o) = word m.dmem (vB m k + BitVec.ofNat 64 o) := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have vK := hpre.vK
  have vU := hpre.vU
  have v0 := hpre.vNw'
  have u0 := hpre.uNw
  unfold Apart at vK vU
  unfold NoWrap at v0 u0
  have e := vB_nat hpre hv (o := o) (by omega)
  exact keepW hf (by rw [e]; omega) fun p hp => by rw [e]; rcases hp with hp | hp <;> omega

omit [Host] in
theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

omit [Host] in
theorem mul8 (k : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 k) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * k) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

/-- Item `k`'s ones: `ones`' ranges keep the input's. -/
theorem onesKeep {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j ≤ eOf m) {d d' : DataMem}
    (hf0 : SameOutside m.dmem d (Fr m j)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → LW m p)
    {o : Nat} (ho : o + 8 ≤ 16 * oN m) : word d' (oP m + BitVec.ofNat 64 o) = word m.dmem (oP m + BitVec.ofNat 64 o) := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have oK := hpre.oK
  have oU := hpre.oU
  have o0 := hpre.oNw'
  have u0 := hpre.uNw
  unfold Apart at oK oU
  unfold NoWrap at o0 u0
  have e : (oP m + BitVec.ofNat 64 o).toNat = (oP m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [keepW hf (by rw [e]; omega) fun p hp => by have := hX p hp; unfold LW at this; rw [e]; omega,
    keepW hf0 (by rw [e]; omega) fun p hp => by rw [e]; rcases hp with h | h <;> omega]

/-- **An item's head**: the identity when it has no values, else `known`. -/
theorem ohead {kk : Nat} (hp : Placed code kk) (hkn : Spec (Labels.label knL) GkrKnown.Pre GkrKnown.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hH : OH kk m k st) :
    Eventually (step1 Host.exe) (fun st' => AtS kk m k st' ∨ AtK kk m k st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk1 := hH.ge
  have hk2 := hH.lt
  have heB := hpre.eB
  have hke := hH.base.ke
  obtain ⟨hwf, hm, hld⟩ := envF hpre hH.base.fix.kept hH.rsp (Host.addrOf (kk + 46)).toBitVec
  have h80 := (hld 80 (by decide)).trans hH.base.cst.c80
  have hsh : BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * k) := by
    rw [hH.r12, shl5, lt64 (by omega)]
  have hx : (BitVec.ofNat 64 (32 * k)).toNat = 32 * k := lt64 (by omega)
  have hcv : ∀ b : Bool, ((SBool.cmp .ult .W64 (.load 0 80 8) (.bin .shl .W64 (.reg .r12) (.lit 5))).or
      (SBool.cmp .eq .W64 (.load 0 80 8) (.bin .shl .W64 (.reg .r12) (.lit 5)))).eval
      (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) (Host.addrOf (kk + 46)).toBitVec) = b →
      (b = true ↔ vN m ≤ 32 * k) := by
    intro b hb
    have e1 : (CmpOp.apply .ult .W64 ((Sym.load 0 80 8).eval
        (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) (Host.addrOf (kk + 46)).toBitVec))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5)) ||
      CmpOp.apply .eq .W64 ((Sym.load 0 80 8).eval
        (Env.ofMachine st.data [(G m, 1280)] (fun _ => 0) (Host.addrOf (kk + 46)).toBitVec))
        (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5))) = b := hb
    rw [h80, hsh] at e1
    rw [← e1]
    simp only [CmpOp.apply, low_W64, BitVec.ult, hx, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    unfold vN
    constructor
    · rintro (h | h)
      · omega
      · have := congrArg BitVec.toNat h
        rw [hx] at this
        omega
    · intro h
      rcases Nat.lt_or_ge (vNw m).toNat (32 * k) with h' | h'
      · exact .inl h'
      · exact .inr (BitVec.eq_of_toNat_eq (by rw [hx]; omega))
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- No values: the identity.
    have hz := (hcv _ hc.1).mp rfl
    ok_split wH_0 with hkr hdx hsp0 hon hww hrg
    have hf := frR hm' hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hkq : ∀ q ∈ keepR, st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    refine ⟨hpc', hk1, hk2, (hkq .r12 (by simp [keepR])).trans hH.r12, (hm'.regs .rdx _ hdx).trans hH.rdx,
      (hkq .r15 (by simp [keepR])).trans hH.r15, (hkq .rbx (by simp [keepR])).trans hH.rbx,
      (hkq .r14 (by simp [keepR])).trans hH.r14, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 32),
      base_keep hpre hH.base hf (fun p hp => lwLim (by decide) hp) (hkq .rbp (by simp [keepR])) hm'.df (hm'.kept hwf),
      fun e he c hc => ?_⟩
    rw [hm'.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl (o := 96 + 16 * e + 8 * c) (by omega)]
    unfold onesOk at hon
    have := List.all_eq_true.mp hon e (List.mem_range.mpr he)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    unfold outW
    simp only [hz, true_or, ↓reduceIte]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [show 96 + 16 * e + 8 * 0 = 96 + 16 * e by omega, this.1]; rfl
    · rw [show 96 + 16 * e + 8 * 1 = 104 + 16 * e by omega, this.2]; rfl
  · -- `known`.
    have hlt : 32 * k < vN m := by
      have := hcv _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    ok_split wH_1 with hkr hdi hsi hdx hcx hsp hr13 h48 hww hrg
    have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hk1m : Kept m.dmem st1.data.dmem := hH.base.fix.kept.trans (hm1.kept hwf)
    have hdi1 : st1.data.regs.get64 .rdi = oP m := (hm1.regs .rdi _ hdi).trans ((hld 64 (by decide)).trans hH.base.cst.c64)
    have hsi1 : st1.data.regs.get64 .rsi = oNw m := (hm1.regs .rsi _ hsi).trans ((hld 56 (by decide)).trans hH.base.cst.c56)
    have hln1 : GkrKnown.lenOf st1.data = oN m := by unfold GkrKnown.lenOf; rw [hsi1]; rfl
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
    have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * k) := by
      rw [hm1.regs .rdx _ hdx]
      show BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 8) = _
      rw [hH.r12, mul8]
    have hcx1 : st1.data.regs.get64 .rcx = BitVec.ofNat 64 8 := hm1.regs .rcx _ hcx
    have oK := hpre.oK
    have o0 := hpre.oNw'
    unfold Apart at oK
    unfold NoWrap at o0
    have hpreK : GkrKnown.Pre st1.data := by
      have eK := g_add hpre.kLo (o := 24) (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hdi1, hln1]; exact hpre.oMap.of_kept hk1m
      · rw [hdi1, hln1]; exact hpre.oNw'
      · rw [hsp1]; exact (mapT hpre hk1m (by decide)).1
      · rw [hsp1]; exact (mapT hpre hk1m (by decide)).2
      · rw [hdi1, hln1, hsp1]; unfold Apart; rw [eK]; omega
    refine call_leaf hpc1 hkn hpreK fun st2 hpc2 hsp2 hQ => .done _ (.inr ?_)
    obtain ⟨hal, hd2, hsv2⟩ := hQ
    rw [hdi1, hln1, hdx1, hcx1,
      known_congr (fun o ho => onesKeep hpre hke hH.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)] at hal
    have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    have hcs := hsv2.1
    have hf : SameOutside st.data.dmem st2.data.dmem
        (fun q => ∃ p ∈ [(0, 24, 32), (0, 48, 56)], (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2) := by
      rw [hd2]; exact hf1
    refine ⟨hpc2, hk1, hk2, hlt, ?_, hal, (hcs .r12 rfl).trans ((hkq .r12 (by simp [keepR])).trans hH.r12),
      (hcs .r15 rfl).trans ((hkq .r15 (by simp [keepR])).trans hH.r15),
      (hcs .rbx rfl).trans ((hkq .rbx (by simp [keepR])).trans hH.rbx),
      (hcs .r14 rfl).trans ((hkq .r14 (by simp [keepR])).trans hH.r14), ?_,
      hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl),
      base_keep hpre hH.base hf (fun p hp => lwLim (by decide) hp) ((hcs .rbp rfl).trans (hkq .rbp (by simp [keepR])))
        (hsv2.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv2.2.1)⟩
    · rw [hcs .r13 rfl, hm1.regs .r13 _ hr13]
      show BinOp.apply .sub .W64 ((Sym.load 0 80 8).eval _) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 5)) = _
      rw [h80, hsh, subW _ (by unfold vN at hlt; omega)]
      rfl
    · rw [hd2, hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl (o := 48) (by decide), h48]
      exact hH.rdx

/-! ## The products -/

/-- The writes between the calls: the return slot, the elements. -/
def LW2 (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨ ((G m).toNat + 96 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1280)

omit [Host] in
theorem lw2Lim {m : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => (decide (24 ≤ q.2.1) && decide (q.2.2 ≤ 32)) || (decide (96 ≤ q.2.1) && decide (q.2.2 ≤ 1280))) = true)
    {p : BitVec 64} (h : ∃ q ∈ lim, (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) : LW2 m p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold LW2
  omega

/-- Item `k`'s children, value `4 e + c`'s limb `h`. -/
def ch0 (m : MachineData) (k : Nat) (e h : Nat) : BitVec 64 := vw m k (4 * e) h
def ch1 (m : MachineData) (k : Nat) (e h : Nat) : BitVec 64 := vw m k (4 * e + 1) h
def ch2 (m : MachineData) (k : Nat) (e h : Nat) : BitVec 64 := vw m k (4 * e + 2) h
def ch3 (m : MachineData) (k : Nat) (e h : Nat) : BitVec 64 := vw m k (4 * e + 3) h

theorem mid_after {kk : Nat} {m : MachineData} (hpre : Pre m) {k p0 p1 : Nat} {st st2 : MachineState}
    (hM : Mid kk m k p0 st) (hpc : st2.pc = Host.addrOf (kk + p1)) (hsp : rspOf st2.data = G m + BitVec.ofNat 64 32)
    (hkq : ∀ q ∈ keepR, st2.data.regs.get64 q = st.data.regs.get64 q)
    (h13 : st2.data.regs.get64 .r13 = G m + BitVec.ofNat 64 992) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st2.data.dmem X) (hX : ∀ p, X p → LW2 m p) (hdf : st2.data.df = st.data.df)
    (hk : Kept st.data.dmem st2.data.dmem) : Mid kk m k p1 st2 :=
  ⟨hpc, hM.ge, hM.lt, hM.vl, hM.nk, (hkq .r12 (by simp [keepR])).trans hM.r12, (hkq .r15 (by simp [keepR])).trans hM.r15,
    (hkq .rbx (by simp [keepR])).trans hM.rbx, (hkq .r14 (by simp [keepR])).trans hM.r14, h13,
    (keepG hpre hf (o := 48) (by decide) fun p hp => by have := hX p hp; unfold LW2 at this; omega).trans hM.w48, hsp,
    base_keep hpre hM.base hf (fun p hp => by have := hX p hp; unfold LW2 at this; unfold LW; omega)
      (hkq .rbp (by simp [keepR])) hdf hk⟩

/-- A call of `mul_unreduced` on frame elements. -/
theorem mulCall {kk : Nat} (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post) {m : MachineData}
    (hpre : Pre m) {i oS oR : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env kk st1 (.call mulL i))
    (hk : Kept m.dmem st1.data.dmem) (hs : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 oS)
    (hr : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 oR)
    (ho : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 992) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 24)
    (h1 : oS % 32 = 0) (h2 : oR % 32 = 0) (h3 : 32 ≤ oS) (h4 : 32 ≤ oR) (h5 : oS + 128 ≤ 992) (h6 : oR + 128 ≤ 992)
    (h7 : oS + 128 ≤ oR ∨ oR + 128 ≤ oS) {a b : Nat → Nat → BitVec 64} (ha : ElD m oS a st1.data.dmem)
    (hb : ElD m oR b st1.data.dmem) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (kk + i) → rspOf st2.data = G m + BitVec.ofNat 64 32 →
      AccD m a b st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + 992 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1248) →
      Saved st1.data st2.data → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st1 :=
  call_leaf hpc1 hmul (mulPre hpre hk hs hr ho hsp h1 h2 h3 h4 h5 h6 h7) fun st2 hpc2 hsp2 hQ => by
    obtain ⟨h1', h2', h3'⟩ := mulGet hpre hs hr ho ha hb hQ
    exact cont st2 hpc2 (hsp2.trans (by rw [hsp, BitVec.add_assoc]; rfl)) h1' h2' h3'

/-- A call of `reduce` of the accumulator into frame elements. -/
theorem redCall {kk : Nat} (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData}
    (hpre : Pre m) {i oO : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env kk st1 (.call redL i))
    (hk : Kept m.dmem st1.data.dmem) (ha : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 992)
    (ho : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 oO) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 24)
    (h1 : oO % 32 = 0) (h2 : 32 ≤ oO) (h3 : oO + 128 ≤ 992)
    (ht : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) = word m.dmem (AccReduce.T + BitVec.ofNat 64 o))
    {a b : Nat → Nat → BitVec 64} (hacc : AccD m a b st1.data.dmem) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (kk + i) → rspOf st2.data = G m + BitVec.ofNat 64 32 →
      ElD m oO (fun e c => mulE (a e 0) (a e 1) (b e 0) (b e 1) c) st2.data.dmem →
      SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + oO ≤ p.toNat ∧ p.toNat < (G m).toNat + oO + 128) →
      Saved st1.data st2.data → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st1 :=
  call_leaf hpc1 hred (redPre hpre hk ha ho hsp h1 h2 h3 ht) fun st2 hpc2 hsp2 hQ => by
    obtain ⟨h1', h2', h3'⟩ := redGet hpre h3 ha ho hacc hQ
    exact cont st2 hpc2 (hsp2.trans (by rw [hsp, BitVec.add_assoc]; rfl)) h1' h2' h3'

/-- `reduce`'s table keeps the input's, outside the frame written so far and frame writes. -/
theorem tabKeep {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j ≤ eOf m) {d d' : DataMem}
    (hf0 : SameOutside m.dmem d (Fr m j)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → LW m p)
    {o : Nat} (ho : o + 8 ≤ 16) :
    word d' (AccReduce.T + BitVec.ofNat 64 o) = word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have tK := hpre.tK
  have tU := hpre.tU
  have t0 := hpre.tNw
  have u0 := hpre.uNw
  unfold Apart at tK tU
  unfold NoWrap at t0 u0
  have e : (AccReduce.T + BitVec.ofNat 64 o).toNat = AccReduce.T.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [keepW hf (by rw [e]; omega) fun p hp => by have := hX p hp; unfold LW at this; rw [e]; omega,
    keepW hf0 (by rw [e]; omega) fun p hp => by rw [e]; rcases hp with h | h <;> omega]

/-- A child's lanes, gathered into the frame from the item's values (region 1). -/
theorem childEl {m : MachineData} (hpre : Pre m) {k : Nat} (hv : 32 * k + 32 ≤ vN m) {j : Nat} (hj : j ≤ eOf m)
    {st : MachineState} (hfr : SameOutside m.dmem st.data.dmem (Fr m j)) (hkd : Kept m.dmem st.data.dmem)
    {ret : BitVec 64} {S : SState}
    {st1 : MachineState} (hwf : (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) ret).WF)
    (hm1 : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) ret) S st1.data)
    (hrg : S.regions = [1280, 512]) {o c : Nat} (hoc : o + 128 ≤ 1280) (hc : c < 4) (hok : childOk S o c = true) :
    ElD m o (fun e h => vw m k (4 * e + c) h) st1.data.dmem := fun e he h hh => by
  have hmV : Mapped st.data.dmem (vB m k) 512 := by
    have v0 := hpre.vNw'
    unfold NoWrap at v0
    have e0 := vB_nat hpre hv (o := 0) (by decide)
    rw [BitVec.add_zero] at e0
    exact (mapped_sub hpre.vMap hpre.vNw' (b := vB m k) (n' := 512) (by omega) (by omega)).of_kept hkd
  rw [hm1.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl (o := o + 16 * e + 8 * h) (by omega)]
  unfold childOk at hok
  rw [beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hok e (List.mem_range.mpr he)) h (List.mem_range.mpr hh))]
  show (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) ret).load 1 (64 * e + 16 * c + 8 * h) 8 = _
  rw [load_eq (r := 1) rfl hmV (by omega), vkeep hpre hv hfr hj (by omega)]
  unfold vw
  rw [show 64 * e + 16 * c + 8 * h = 16 * (4 * e + c) + 8 * h by omega]

omit [Host] in
theorem keepR_cs : ∀ q ∈ keepR, calleeSaved q = true := by
  intro q hq
  simp only [keepR, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem accKeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + 992 ∨ (G m).toNat + 1248 ≤ p.toNat) {a b : Nat → Nat → BitVec 64}
    (h : AccD m a b d) : AccD m a b d' := fun e he c hc q hq => by
  rw [keepG hpre hf (o := 992 + offE e c q) (by unfold offE; omega) fun p hp => by have := hX p hp; unfold offE; omega]
  exact h e he c hc q hq

/-- **Back from `known`**: the identity when the rows are known, else the first children's product. -/
theorem kstep {kk : Nat} (hp : Placed code kk) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hK : AtK kk m k st) :
    Eventually (step1 Host.exe) (fun st' => AtS kk m k st' ∨
      (Mid kk m k 80 st' ∧ AccD m (ch0 m k) (ch1 m k) st'.data.dmem)) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk1 := hK.ge
  have hk2 := hK.lt
  have hke := hK.base.ke
  have hv := hpre.vL k hk1 hk2 hK.vlt
  have hkd := hK.base.fix.kept
  have hvn : vN m < 2 ^ 64 := (vNw m).isLt
  obtain ⟨hmG, hnG⟩ := mapG hpre hkd
  have hwf := wfV hpre hv hkd (Host.addrOf (kk + 80)).toBitVec
  have hm : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec) SK
      st.data := by
    have h0 : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec)
        (init [1280, 512] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hK.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec).load 0 48 8 =
        (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec).base 1 +
          BitVec.ofInt 64 8
      rw [load_eq (r := 0) rfl hmG (by decide), hK.w48, Env.base_eq (b := vB m k) (n := 512) rfl,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    · show st.data.regs.get64 .r15 = _ + BitVec.ofInt 64 24
      rw [Env.base_eq (b := vB m k) (n := 512) rfl, hK.r15, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl]
    · rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega
  have hx : (BitVec.ofNat 64 (vN m - 32 * k)).toNat = vN m - 32 * k := lt64 (by omega)
  refine walk_then hp wK hwf (by walk_ret) hK.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st' ⟨hm', hc2, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- A short item: impossible.
    exfalso
    have h : (CmpOp.apply .ult .W64 (BitVec.ofNat 64 (vN m - 32 * k)) (BitVec.ofNat 64 31) ||
        CmpOp.apply .eq .W64 (BitVec.ofNat 64 (vN m - 32 * k)) (BitVec.ofNat 64 31)) = true := by
      have := hc0.1
      rw [← hK.r13]
      exact this
    simp only [CmpOp.apply, low_W64, BitVec.ult, hx, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · rw [lt64 (by decide)] at h; omega
    · have := congrArg BitVec.toNat h
      rw [hx, lt64 (by decide)] at this
      omega
  · -- Not known: the first product.
    have hnk : kn m k = false := by
      have h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
          (BitVec.ofNat 64 0) = true := hc1.2.1
      rw [al_test hK.al] at h
      simpa using h
    ok_split wK_1 with hkr hdi hsi hdx hsp hr13 hc0' hc1' hww hrg
    have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hk1m : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
    have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    have hA := childEl hpre hv hke hK.base.frame hkd hwf hm1 hrg (o := 480) (c := 0) (by decide) (by decide) hc0'
    have hB := childEl hpre hv hke hK.base.frame hkd hwf hm1 hrg (o := 608) (c := 1) (by decide) (by decide) hc1'
    refine mulCall hmul hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 480))
      ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 608)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 992))
      ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hA hB fun st2 hpc2 hsp2 hacc hfQ hsv => .done _ (.inr ⟨?_, hacc⟩)
    have hX : ∀ p : BitVec 64, ((∃ q ∈ [(0, 24, 32), (0, 480, 736)], (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) ∨ ((G m).toNat + 992 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1248)) → LW2 m p :=
      fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega
    have hcs := hsv.1
    refine ⟨hpc2, hk1, hk2, hv, hnk, (hcs .r12 rfl).trans ((hkq .r12 (by simp [keepR])).trans hK.r12),
      (hcs .r15 rfl).trans ((hkq .r15 (by simp [keepR])).trans hK.r15),
      (hcs .rbx rfl).trans ((hkq .rbx (by simp [keepR])).trans hK.rbx),
      (hcs .r14 rfl).trans ((hkq .r14 (by simp [keepR])).trans hK.r14),
      (hcs .r13 rfl).trans ((hm1.regs .r13 _ hr13).trans (eval_ptr rfl 992)),
      (keepG hpre (hf1.trans hfQ) (o := 48) (by decide) fun p hp => by
        have := hX p hp; unfold LW2 at this; omega).trans hK.w48, hsp2,
      base_keep hpre hK.base (hf1.trans hfQ) (fun p hp => by have := hX p hp; unfold LW2 at this; unfold LW; omega)
        ((hcs .rbp rfl).trans (hkq .rbp (by simp [keepR]))) (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)⟩
  · -- Known: the identity.
    have hkn : kn m k = true := by
      have h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
          (BitVec.ofNat 64 0) = false := hc2.1
      rw [al_test hK.al] at h
      simpa using h
    ok_split wK_2 with hkr hdx hsp0 hon hww hrg
    have hf := frR hm' hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hkq : ∀ q ∈ keepR, st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
    refine ⟨hpc', hk1, hk2, (hkq .r12 (by simp [keepR])).trans hK.r12, ?_,
      (hkq .r15 (by simp [keepR])).trans hK.r15, (hkq .rbx (by simp [keepR])).trans hK.rbx,
      (hkq .r14 (by simp [keepR])).trans hK.r14, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 32),
      base_keep hpre hK.base hf (fun p hp => lwLim (by decide) hp) (hkq .rbp (by simp [keepR])) hm'.df (hm'.kept hwf),
      fun e he c hc => ?_⟩
    · rw [hm'.regs .rdx _ hdx]
      show (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 80)).toBitVec).load 0 48 8 = _
      rw [load_eq (r := 0) rfl hmG (by decide)]
      exact hK.w48
    · rw [hm'.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl (o := 96 + 16 * e + 8 * c) (by omega)]
      unfold onesOk at hon
      have := List.all_eq_true.mp hon e (List.mem_range.mpr he)
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      unfold outW
      simp only [hkn, or_true, ↓reduceIte]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · rw [show 96 + 16 * e + 8 * 0 = 96 + 16 * e by omega, this.1]; rfl
      · rw [show 96 + 16 * e + 8 * 1 = 104 + 16 * e by omega, this.2]; rfl

/-- **The first reduction**: `v[4p] * v[4p + 1]`. -/
theorem r1 {kk : Nat} (hp : Placed code kk) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 80 st)
    (hA : AccD m (ch0 m k) (ch1 m k) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => Mid kk m k 83 st' ∧ ElD m 224 (p01 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 83)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 83)).toBitVec
  have hok := wR1_ok
  unfold redOk at hok
  ok_split hok with hkr hdi hsi hsp h13 hww hrg
  refine walk_then hp wR1 hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine redCall hred hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 224)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide)
    (by decide) (by decide)
    (fun o ho => tabKeep hpre hM.base.ke hM.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)
    (accKeep hpre hf1 (fun p hp => outLim (o := 992) (n := 256) (by decide) hp) hA)
    fun st2 hpc2 hsp2 hel hfQ hsv => .done _ ⟨?_, hel⟩
  exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
    ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
    (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
    (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)

/-- **The second children's product.** -/
theorem g2 {kk : Nat} (hp : Placed code kk) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 83 st)
    (hP : ElD m 224 (p01 m k) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => Mid kk m k 102 st' ∧ ElD m 224 (p01 m k) st'.data.dmem ∧
      AccD m (ch2 m k) (ch3 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hkd := hM.base.fix.kept
  have hv := hM.vl
  have hwf := wfV hpre hv hkd (Host.addrOf (kk + 102)).toBitVec
  have hm : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 102)).toBitVec) SG
      st.data := by
    have h0 : Match (Env.ofMachine st.data [(G m, 1280), (vB m k, 512)] (fun _ => 0) (Host.addrOf (kk + 102)).toBitVec)
        (init [1280, 512] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show st.data.regs.get64 .rbx = _ + BitVec.ofInt 64 40
      rw [Env.base_eq (b := vB m k) (n := 512) rfl, hM.rbx, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
    · show st.data.regs.get64 .r14 = _ + BitVec.ofInt 64 56
      rw [Env.base_eq (b := vB m k) (n := 512) rfl, hM.r14, show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl]
    · rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega
  ok_split wG_ok with hkr hdi hsi hdx hsp h13 hc2 hc3 hww hrg
  refine walk_then hp wG hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hkd.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  have hA := childEl hpre hv hM.base.ke hM.base.frame hkd hwf hm1 hrg (o := 736) (c := 2) (by decide) (by decide) hc2
  have hB := childEl hpre hv hM.base.ke hM.base.frame hkd hwf hm1 hrg (o := 864) (c := 3) (by decide) (by decide) hc3
  refine mulCall hmul hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 736))
    ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 864)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 992))
    ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hA hB fun st2 hpc2 hsp2 hacc hfQ hsv => .done _ ⟨?_, ?_, hacc⟩
  · exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
      ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
      (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
      (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)
  · exact elKeep hpre (hf1.trans hfQ) (o := 224) (by decide)
      (fun p hp => hp.elim (fun h => outLim (o := 224) (n := 128) (by decide) h) fun h => by omega) hP

/-- **The second reduction**: `v[4p + 2] * v[4p + 3]`. -/
theorem r2 {kk : Nat} (hp : Placed code kk) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 102 st)
    (hP : ElD m 224 (p01 m k) st.data.dmem) (hA : AccD m (ch2 m k) (ch3 m k) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => Mid kk m k 105 st' ∧ ElD m 224 (p01 m k) st'.data.dmem ∧
      ElD m 352 (p23 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 105)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 105)).toBitVec
  have hok := wR2_ok
  unfold redOk at hok
  ok_split hok with hkr hdi hsi hsp h13 hww hrg
  refine walk_then hp wR2 hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine redCall hred hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 352)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide)
    (by decide) (by decide)
    (fun o ho => tabKeep hpre hM.base.ke hM.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)
    (accKeep hpre hf1 (fun p hp => outLim (o := 992) (n := 256) (by decide) hp) hA)
    fun st2 hpc2 hsp2 hel hfQ hsv => .done _ ⟨?_, ?_, hel⟩
  · exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
      ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
      (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
      (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)
  · exact elKeep hpre (hf1.trans hfQ) (o := 224) (by decide)
      (fun p hp => hp.elim (fun h => outLim (o := 224) (n := 128) (by decide) h) fun h => by omega) hP

/-- **The last product**: the two products' product. -/
theorem m3 {kk : Nat} (hp : Placed code kk) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 105 st)
    (hP : ElD m 224 (p01 m k) st.data.dmem) (hQ' : ElD m 352 (p23 m k) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => Mid kk m k 109 st' ∧ AccD m (p01 m k) (p23 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 109)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 109)).toBitVec
  ok_split wM_ok with hkr hdi hsi hdx hsp h13 hww hrg
  refine walk_then hp wM hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine mulCall hmul hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 224))
    ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 352)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 992))
    ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (elKeep hpre hf1 (o := 224) (by decide) (fun p hp => outLim (o := 224) (n := 128) (by decide) hp) hP)
    (elKeep hpre hf1 (o := 352) (by decide) (fun p hp => outLim (o := 352) (n := 128) (by decide) hp) hQ')
    fun st2 hpc2 hsp2 hacc hfQ hsv => .done _ ⟨?_, hacc⟩
  exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
    ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
    (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
    (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)

/-- **The last reduction**: the item's eight products. -/
theorem r3 {kk : Nat} (hp : Placed code kk) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 109 st)
    (hA : AccD m (p01 m k) (p23 m k) st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => Mid kk m k 112 st' ∧ ElD m 96 (prd m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 112)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 112)).toBitVec
  have hok := wR3_ok
  unfold redOk at hok
  ok_split hok with hkr hdi hsi hsp h13 hww hrg
  refine walk_then hp wR3 hwf (by walk_ret) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine redCall hred hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 96)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide)
    (by decide) (by decide)
    (fun o ho => tabKeep hpre hM.base.ke hM.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)
    (accKeep hpre hf1 (fun p hp => outLim (o := 992) (n := 256) (by decide) hp) hA)
    fun st2 hpc2 hsp2 hel hfQ hsv => .done _ ⟨?_, hel⟩
  exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
    ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
    (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
    (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)

/-- **To the store**, the products in place. -/
theorem bstep {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState)
    (hM : Mid kk m k 112 st) (hR : ElD m 96 (prd m k) st.data.dmem) :
    Eventually (step1 Host.exe) (AtS kk m k) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, hm, hld⟩ := envF hpre hM.base.fix.kept hM.rsp 0
  ok_split wB_ok with hkr hdx hsp hmem
  refine walk_then hp wB hwf (by walk_ret) hM.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hkq : ∀ q ∈ keepR, st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  have hf : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := fun p _ => by rw [hd]
  refine ⟨hpc', hM.ge, hM.lt, (hkq .r12 (by simp [keepR])).trans hM.r12,
    (hm'.regs .rdx _ hdx).trans ((hld 48 (by decide)).trans hM.w48), (hkq .r15 (by simp [keepR])).trans hM.r15,
    (hkq .rbx (by simp [keepR])).trans hM.rbx, (hkq .r14 (by simp [keepR])).trans hM.r14,
    (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
    base_keep hpre hM.base hf (fun _ h => h.elim) (hkq .rbp (by simp [keepR])) hm'.df (hd ▸ Kept.refl _),
    fun e he c hc => ?_⟩
  rw [hd, hR e he c hc]
  unfold outW
  have hv := hM.vl
  simp only [hM.nk, Bool.false_eq_true, or_false, show ¬vN m ≤ 32 * k by omega, ↓reduceIte]

omit [Host] in
theorem shl9 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 9) = BitVec.ofNat 64 (512 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 9) = 9 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

omit [Host] in
/-- The next item's value pointers. -/
theorem vB_next (m : MachineData) (k c : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 512) (vB m k + BitVec.ofNat 64 c) = vB m (k + 1) + BitVec.ofNat 64 c := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold vB
  rw [show 512 * (k + 1) = 512 * k + 512 by omega, BitVec.ofNat_add]
  ac_rfl

/-- What an item's store keeps, the item written. -/
theorem base_next {m : MachineData} (hpre : Pre m) {k : Nat} (hk0 : sOf m ≤ k) (hk : k < eOf m) {st st' : MachineState}
    (hB : Base m k st)
    (hf : SameOutside st.data.dmem st'.data.dmem (fun q => (uE m k).toNat ≤ q.toNat ∧ q.toNat < (uE m k).toNat + 128))
    (hw : ∀ p < 8, ∀ c < 2, word st'.data.dmem (uE m k + BitVec.ofNat 64 (16 * p + 8 * c)) = outW m k p c)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hkp : Kept st.data.dmem st'.data.dmem) : Base m (k + 1) st' := by
  obtain ⟨hga, h1, h2, h3, h4, h5⟩ := gp hpre
  have uK := hpre.uK
  have u0 := hpre.uNw
  unfold Apart at uK
  unfold NoWrap at u0
  have eu := uE_nat hpre hk0 hk (o := 0) (by decide)
  rw [BitVec.add_zero] at eu
  have hw' : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hc : ∀ o, 56 ≤ o → o + 8 ≤ 96 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1' h2' => keepG hpre hf (by omega) fun p hp => by omega
  refine ⟨by omega, ⟨hrbp.trans hB.fix.rbp, fun i hi => (hw' _ (by omega)).trans (hB.fix.sv i hi),
    (hw' 48 (by decide)).trans hB.fix.ret, hdf.trans hB.fix.df, hB.fix.kept.trans hkp⟩,
    ⟨(hc 56 (by decide) (by decide)).trans hB.cst.c56, (hc 64 (by decide) (by decide)).trans hB.cst.c64,
      (hc 72 (by decide) (by decide)).trans hB.cst.c72, (hc 80 (by decide) (by decide)).trans hB.cst.c80,
      (hc 88 (by decide) (by decide)).trans hB.cst.c88⟩,
    (hB.frame.trans hf).mono fun p hp => ?_, fun k' g1 g2 p hp c hc' => ?_⟩
  · rcases hp with (h | h) | h
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr h
    · exact .inl ⟨by omega, by omega⟩
  · rcases Nat.lt_or_ge k' k with h | h
    · have e := uE_nat hpre g1 (by omega) (o := 16 * p + 8 * c) (by omega)
      rw [keepW hf (by rw [e]; omega) fun q hq => by rw [e]; omega]
      exact hB.done k' g1 h p hp c hc'
    · obtain rfl : k' = k := by omega
      exact hw p hp c hc'

/-- **An item's store**: the next item's head, or past the last. -/
theorem tail {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState)
    (hS : AtS kk m k st) : Eventually (step1 Host.exe) (fun st' => OH kk m (k + 1) st' ∨ EX kk m st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk1 := hS.ge
  have hk2 := hS.lt
  have heB := hpre.eB
  have hkd := hS.base.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hkd
  have uK := hpre.uK
  have u0 := hpre.uNw
  unfold Apart at uK
  unfold NoWrap at u0
  have eu := uE_nat hpre hk1 hk2 (o := 0) (by decide)
  rw [BitVec.add_zero] at eu
  have hmU : Mapped st.data.dmem (uE m k) 128 :=
    (mapped_sub hpre.uMap hpre.uNw (b := uE m k) (n' := 128) (by omega) (by omega)).of_kept hkd
  have hnU : NoWrap (uE m k) 128 := by unfold NoWrap; omega
  let E := Env.ofMachine st.data [(G m, 1280), (uE m k, 128)] (fun _ => 0) 0
  have a1 : Apart (G m) 1280 (uE m k) 128 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmU, hnU⟩, trivial⟩ (by simp [E, a1])
  have hld : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hm : Match E SO st.data := by
    have h0 : Match E (init [1280, 128] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hS.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show BinOp.apply .add .W64 ((Sym.load 0 72 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 7)) = E.base 1 + BitVec.ofInt 64 0
      rw [hld 72 (by decide), hS.base.cst.c72, hS.r12, shl7, lt64 (by omega), Env.base_eq (b := uE m k) (n := 128) rfl,
        show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega
  ok_split wT_ok with h12 hdx h15 hbx h14 hsp hbp hout hww hrg
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.load 0 88 8))).eval E =
      b → (b = true ↔ k + 1 ≠ eOf m) := by
    intro b hb
    have e1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1))
        ((Sym.load 0 88 8).eval E))) = b := hb
    rw [hld 88 (by decide), hS.base.cst.c88, hS.r12] at e1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add] at e1
    rw [← e1, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofN_eq (by omega)]
    rfl
  have common : ∀ st' : MachineState, Match E wT.S0 st'.data → st'.pc = st'.pc →
      SameOutside st.data.dmem st'.data.dmem (fun q => (uE m k).toNat ≤ q.toNat ∧ q.toNat < (uE m k).toNat + 128) ∧
      (∀ p < 8, ∀ c < 2, word st'.data.dmem (uE m k + BitVec.ofNat 64 (16 * p + 8 * c)) = outW m k p c) := by
    intro st' hm' _
    refine ⟨(frR hm' hwf hww (r := 1) (b := uE m k) (sz := 128) rfl (by decide)).mono fun q ⟨r, hr, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact ⟨by simp only at h1; omega, by simp only at h2; omega⟩, fun p hp c hc => ?_⟩
    rw [hm'.word hwf (r := 1) (sz := 128) (by rw [hrg]; rfl) rfl (o := 16 * p + 8 * c) (by omega),
      show 16 * p + 8 * c = 8 * (2 * p + c) by omega,
      beq_iff_eq.mp (List.all_eq_true.mp hout (2 * p + c) (List.mem_range.mpr (by omega))),
      show (Sym.load 0 (96 + 8 * (2 * p + c)) 8).eval E = _ from hld _ (by omega),
      show 96 + 8 * (2 * p + c) = 96 + 16 * p + 8 * c by omega]
    exact hS.res p hp c hc
  refine walk_then hp wT hwf (by walk_ret) hS.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn : k + 1 < eOf m := by have := (hcond _ hc.1).mp rfl; omega
    obtain ⟨hf, hw⟩ := common st' hm' rfl
    refine ⟨hpc', by omega, hn, ?_, ?_, ?_, ?_, ?_, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      base_next hpre hk1 hk2 hS.base hf hw (hm'.regs .rbp _ hbp) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r12 _ h12]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hS.r12]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hm'.regs .rdx _ hdx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .rdx) = _
      rw [hS.rdx, vB_next]
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .r15) = _
      rw [hS.r15, vB_next]
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .rbx) = _
      rw [hS.rbx, vB_next]
    · rw [hm'.regs .r14 _ h14]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .r14) = _
      rw [hS.r14, vB_next]
  · have hn : k + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hf, hw⟩ := common st' hm' rfl
    have hB := base_next hpre hk1 hk2 hS.base hf hw (hm'.regs .rbp _ hbp) hm'.df (hm'.kept hwf)
    refine ⟨hpc', hB.fix, hB.frame.mono fun p hp => ?_, hn ▸ hB.done⟩
    rcases hp with h | h
    · exact .inl ((inRange_iff hpre.uNw).mpr ⟨h.1, by omega⟩)
    · exact .inr ((inRange_iff (show NoWrap (T m) 1360 by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)

/-- **Past the last item**: the pops and the return. -/
theorem exit {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX kk m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hsv hmem
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, ⟨fun i h1' h2' p hp c hc => hd ▸ hX.done i h1' h2' p hp c hc, hd ▸ hX.frame, fun q hq => ?_,
    hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩⟩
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

/-- **The entry**: the prologue, the closure read, the first item's head (or no items). -/
theorem entry {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => OH kk m (sOf m) st ∨ EX kk m st) ⟨m, Host.addrOf kk⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hdi1 hsi1 hdx1 hsv1 hww1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := fun p hp => by
    have := inLim (lo := 0) (hi := 48) (by decide) hp
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 1248) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold G
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
    omega
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hm1.regs .rdi _ hdi1
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs .rdx _ hdx1
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have cK := hpre.cK
  have c0 := hpre.cNw
  unfold Apart at cK
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 1280), (clOf m, 40)] (fun _ => 0) 0
  have a1 : Apart (G m) 1280 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [1280, 40] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega)
  have hok0 := wP_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hok0
  obtain ⟨⟨hbp0, hww0⟩, hrg0⟩ := hok0
  ok_split wP_1 with r12' rdx' r15' rbx' r14' rsp' rbp' m56 m64 m72 m80 m88 wwm rgm
  have hs : sOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 1280) →
      st'.data.regs.get64 .rbp = st1.data.regs.get64 .rbp → st'.data.df = st1.data.df →
      Kept st1.data.dmem st'.data.dmem → Fix m st' := by
    intro st' X hf hX hb hdf hk
    have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st1.data.dmem (SA m + BitVec.ofNat 64 o) :=
      fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
    refine ⟨hb.trans hrbp1, fun i hi => ?_, ?_, hdf.trans hm1.df, hk1.trans hk⟩
    · rw [hw _ (by omega), hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
      rfl
    · rw [hw 48 (by decide), keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega, sa48]
  refine Eventually.bind (walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩) fun st h => .done _ h
  · -- No items.
    have hes := (hcond _ hc.1).mp rfl
    have hf := frR hm' hwfP hww0 (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 88, 96)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96 := fun p hp => inLim (by decide) hp
    refine ⟨hpc', hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ hbp0) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun p hp => .inr ?_, fun i h1 h2 => absurd h2 (by omega)⟩
    rw [inRange_iff (show NoWrap (T m) 1360 by unfold NoWrap; omega)]
    rcases hp with hp | hp
    · have := hX1 p hp; omega
    · have := hX p hp; omega
  · -- The first item's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frR hm' hwfP wwm (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 56, 96)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96 := fun p hp => inLim (by decide) hp
    have hsi : m.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) := toN _
    have hw : ∀ o, o + 8 ≤ 1280 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 1280) (by rw [rgm]; rfl) rfl ho
    have e0 : (Sym.load 1 0 8).eval EP = vP m := (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    have hvp : ∀ c, (vpS c).eval EP = vB m (sOf m) + BitVec.ofNat 64 c := fun c => by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (st1.data.regs.get64 .rsi) (BitVec.ofNat 64 9)) ((Sym.load 1 0 8).eval EP)) = _
      rw [hrsi1, hsi, shl9, e0, lt64 hs]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold vB
      ac_rfl
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .r12 _ r12').trans (hrsi1.trans hsi), (hm'.regs .rdx _ rdx').trans (hvp 8),
      (hm'.regs .r15 _ r15').trans (hvp 24), (hm'.regs .rbx _ rbx').trans (hvp 40),
      (hm'.regs .r14 _ r14').trans (hvp 56), (hm'.regs .rsp _ rsp').trans (eval_ptr rfl 32),
      ⟨by omega, hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ rbp') hm'.df (hm'.kept hwfP),
        ⟨?_, ?_, ?_, ?_, ?_⟩, (hf1.trans hf).mono fun p hp => .inr ?_, ?_⟩⟩
    · rw [hw 56 (by decide), m56]; exact hl1 24 (by decide)
    · rw [hw 64 (by decide), m64]; exact hl1 16 (by decide)
    · rw [hw 72 (by decide), m72]; exact hl1 32 (by decide)
    · rw [hw 80 (by decide), m80]; exact hl1 8 (by decide)
    · rw [hw 88 (by decide), m88]; exact hrdx1
    · rcases hp with hp | hp
      · have := hX1 p hp; omega
      · have := hX p hp; omega
    · intro k' h1 h2
      omega

/-- **The contract**: placed anywhere, the task writes each item's eight products. -/
theorem spec {kk : Nat} (hp : Placed code kk) (hkn : Spec (Labels.label knL) GkrKnown.Pre GkrKnown.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf kk) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun hO => ?_) fun hX => exit hp hpre st hX
  refine Sym.loop (Q := Ret m) (fun n st => ∃ k, OH kk m k st ∧ n = eOf m - k) (fun n st hI => ?_) ⟨_, hO, rfl⟩
  obtain ⟨k, hO, hn⟩ := hI
  have hlt := hO.lt
  have after : ∀ st', AtS kk m k st' → Eventually (step1 Host.exe)
      (fun s => Ret m s ∨ ∃ n' < n, ∃ k', OH kk m k' s ∧ n' = eOf m - k') st' := fun st' hS =>
    Eventually.bind (tail hp hpre st' hS) fun s h => h.elim
      (fun hO' => .done _ (.inr ⟨eOf m - (k + 1), by omega, k + 1, hO', rfl⟩))
      fun hX => Eventually.mono (exit hp hpre s hX) fun _ h => .inl h
  exact Eventually.bind (ohead hp hkn hpre st hO) fun st1 h1 => h1.elim (after st1) fun hK =>
    Eventually.bind (kstep hp hmul hpre st1 hK) fun st2 h2 => h2.elim (after st2) fun ⟨hM, hA⟩ =>
      Eventually.bind (r1 hp hred hpre st2 hM hA) fun st3 ⟨hM3, hP⟩ =>
      Eventually.bind (g2 hp hmul hpre st3 hM3 hP) fun st4 ⟨hM4, hP4, hA4⟩ =>
      Eventually.bind (r2 hp hred hpre st4 hM4 hP4 hA4) fun st5 ⟨hM5, hP5, hQ5⟩ =>
      Eventually.bind (m3 hp hmul hpre st5 hM5 hP5 hQ5) fun st6 ⟨hM6, hA6⟩ =>
      Eventually.bind (r3 hp hred hpre st6 hM6 hA6) fun st7 ⟨hM7, hR7⟩ =>
      Eventually.bind (bstep hp hpre st7 hM7 hR7) fun st8 hS => after st8 hS

end

end

end X86.Pilot.ProductsTask
