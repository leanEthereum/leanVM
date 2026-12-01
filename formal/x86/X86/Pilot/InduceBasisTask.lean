module

public import X86.Pilot.FieldAxpy
public import X86.Pilot.MbuFrame
public import X86.Pilot.AccReduce
public import X86.Pilot.EndRun
public import X86.Pilot.DaDigestModel
public import X86.Spec.Kit
public import X86.Code.F.New_call_def13893
public meta import X86.Code.F.New_call_def13893
public meta import X86.Sym

/-!
# Pilot: the pool task of `whir_induce::induce_basis` (closure #1)

`parallel::chunks_mut(basis, 1 << lo, |j_hi, out| ...)` (`crates/stable_prover/pcs/src/whir_induce.rs`) over the task
range `s..e`: `axpy(out, lambda, &eq[j_hi << lo..][..out.len()])`, then for each chunk of eight, the unreduced
products `high_t[j_hi] * low_t[8k + e]` summed over the tables and reduced, added in. Walks: the prologue, the task head
to `axpy`, back from it, the chunk head to the first `mul_base_unreduced` (or past an empty table list), a table turn
from one product to the next, the reduction's call, and per chunk length the add-in. The accumulators cross a table
turn in their spill slots, so every invariant but the one before `reduce` is frame words.
-/

namespace X86.Pilot.InduceBasisTask

open X86.Sym X86.Model X86.Code.F.New_call_def13893
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.FieldMul (tableAddr)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

def axpyL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field4axpy"
def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x818mul_base_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-- At the entry: the saves' area and the return address, 56 bytes from RSP - 48 (region 0). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- After the prologue: the frame from 96 below the aligned RSP (region 0, 32-byte aligned), the closure (1). -/
def SP : SState := (init [896, 64] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]).withAlign 0 5
/-- A task's head: the frame, `lo` (1, at the frame's word 152), `lambda` (2, at word 136). -/
def SH : SState :=
  (((init [896, 8, 16] [(.rsp, .ptr 0 96)]).withAlias (.load 0 152 8) 1 0).withAlias (.load 0 136 8) 2 0).withAlign 0 5
/-- The frame alone. -/
def SF : SState := (init [896] [(.rsp, .ptr 0 96)]).withAlign 0 5
/-- The table entry, `high[i]` and the chunk's low words, as the chunk head and a table turn address them. -/
def tC : Sym := .load 1 8 8
def tT : Sym := .bin .add .W64 (.reg .r15) (.bin .add .W64 (.lit 48) (.reg .r13))
def hiS (r : Nat) : Sym := .bin .add .W64 (.load r 32 8) (.bin .shl .W64 (.reg .r14) (.lit 4))
def loC (r : Nat) : Sym := .bin .add .W64 (.load r 8 8) (.bin .mul .W64 (.bin .mul .W64 (.reg .rcx) (.lit 8)) (.lit 8))
def loT (r : Nat) : Sym := .bin .add .W64 (.load r 8 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))
/-- The chunk head: the frame, the tables' header (1, at RBX), the first entry (2), its `high[i]` (3), low words (4). -/
def SC : SState := ((((init [896, 24, 48, 16, 64] [(.rsp, .ptr 0 96), (.rbx, .ptr 1 0)]).withAlias tC 2 0).withAlias
  (hiS 2) 3 0).withAlias (loC 2) 4 0).withAlign 0 5
/-- A table turn: the frame, the next entry (1), its `high[i]` (2), low words (3). -/
def SQ : SState := ((((init [896, 48, 16, 64] [(.rsp, .ptr 0 96)]).withAlias tT 1 0).withAlias (hiS 1) 2 0).withAlias
  (loT 1) 3 0).withAlign 0 5
/-- The accumulator registers before `reduce`: register `q` in YMM `8 - q`, its lanes variables `4q .. 4q + 3`. -/
def accV (q : Nat) : VSym := .lanes4 (.var (4 * q)) (.var (4 * q + 1)) (.var (4 * q + 2)) (.var (4 * q + 3))
def ymmR : Nat → RegMm
  | 0 => .mm8 | 1 => .mm7 | 2 => .mm6 | 3 => .mm5 | 4 => .mm4 | 5 => .mm3 | 6 => .mm2 | _ => .mm1
def SZ : SState := (List.range 8).foldl (fun S q => S.setVReg (ymmR q) (some (accV q))) SF
/-- After `reduce`, `mn` elements left in the chunk: the frame, the chunk's `mn` elements (1). -/
def SR (mn : Nat) : SState :=
  (init [896, 16 * mn] [(.rsp, .ptr 0 96), (.r12, .ptr 1 0), (.r13, .ptr 1 (16 * mn))]).withAlign 0 5
/-- The exit: the saves' area, RBP 40 into it. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [30, 202] 10 SP
sym_walk wH := run code jumps [] 30 SH
sym_walk wA := run code jumps [30, 202, 61] 58 SF
sym_walk wC := run code jumps [144] 61 SC
sym_walk wT := run code jumps [144] 115 SQ
sym_walk wZ := run code jumps [] 144 SZ
def wR (mn : Nat) : Option (List Leaf) := run code jumps [61, 30, 202] 167 (SR mn)
sym_walk wX := run code jumps [] 202 SX

/-! ## The walks' leaves, decided -/

def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 800)
def keepB : List Reg64 := [.rbp]

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) && wE.S0.reg .rdi == some (.reg .rdi) &&
    wE.S0.reg .rsi == some (.reg .rsi) && wE.S0.reg .rdx == some (.reg .rdx) &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

/-- The frame's constants as the prologue writes them: closure word `o` at frame offset `f`. -/
def cstSlots : List (Nat × Nat) := [(128, 8), (136, 0), (144, 40), (152, 24), (160, 16), (168, 56), (176, 48), (192, 32)]

theorem wP_0 : (wP.S0.reg .rbp == some (.reg .rbp) && wP.S0.reg .rsp == some (.ptr 0 96) &&
    loadSym wP.S0.mem 0 184 8 == .reg .rdx && writesWithin wP.S0 [(0, 184, 192)] &&
    wP.S0.regions == [896, 64]) = true := by decide +kernel

theorem wP_1 : (wP.S1.reg .rbp == some (.reg .rbp) && wP.S1.reg .rsp == some (.ptr 0 96) &&
    wP.S1.reg .r14 == some (.reg .rsi) && wP.S1.reg .rbx == some (.load 1 32 8) &&
    loadSym wP.S1.mem 0 184 8 == .reg .rdx && cstSlots.all (fun p => loadSym wP.S1.mem 0 p.1 8 == .load 1 p.2 8) &&
    writesWithin wP.S1 [(0, 128, 200)] && wP.S1.regions == [896, 64]) = true := by decide +kernel

/-- `min(W, len - W i)`, as the binary computes it at the task head. -/
def olS : Sym := .ite (.cmp .ult .W64 (.load 0 176 8) (.bin .sub .W64 (.load 0 168 8) (.bin .mul .W64 (.reg .r14)
  (.load 0 176 8)))) (.load 0 176 8) (.bin .sub .W64 (.load 0 168 8) (.bin .mul .W64 (.reg .r14) (.load 0 176 8)))
/-- `i << lo`. -/
def ixS : Sym := .bin .shl .W64 (.reg .r14) (.bin .merge .W8 (.load 0 152 8) (.un .trunc .W8 (.load 1 0 1)))
def obS : Sym := .bin .add .W64 (.load 0 144 8) (.bin .shl .W64 (.bin .mul .W64 (.reg .r14) (.load 0 176 8)) (.lit 4))
def ebS : Sym := .bin .add .W64 (.load 0 128 8) (.bin .shl .W64 ixS (.lit 4))

theorem wH_2 : (wH.S2.reg .rdi == some obS && wH.S2.reg .r12 == some obS && wH.S2.reg .rsi == some olS &&
    wH.S2.reg .r9 == some olS && wH.S2.reg .r15 == some olS && wH.S2.reg .r8 == some ebS &&
    wH.S2.reg .rcx == some (.load 2 8 8) && wH.S2.reg .rdx == some (.load 2 0 8) &&
    wH.S2.reg .rsp == some (.ptr 0 88) && wH.S2.reg .rbx == some (.reg .rbx) && wH.S2.reg .r14 == some (.reg .r14) &&
    wH.S2.reg .rbp == some (.reg .rbp) && writesWithin wH.S2 [(0, 88, 96)] && wH.S2.regions == [896, 8, 16]) = true := by
  decide +kernel

theorem wA_0 : (wA.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && wA.S0.reg .rsp == some (.ptr 0 96) &&
    wA.S0.reg .rbx == some (.reg .rbx) && wA.S0.reg .rbp == some (.reg .rbp) && wA.S0.mem == []) = true := by
  decide +kernel

theorem wA_1 : (wA.S1.reg .rcx == some (.lit 0) && wA.S1.reg .rsp == some (.ptr 0 96) &&
    [Reg64.rbx, .rbp, .r12, .r14, .r15].all (fun q => wA.S1.reg q == some (.reg q)) && wA.S1.mem == []) = true := by
  decide +kernel

/-- The chunk's frame words the chunk head writes: `k` at 120, `min(rem, 8)` at 200, `rem` at 216, the chunk at 208. -/
def mnS : Sym := .ite (.cmp .ult .W64 (.reg .r15) (.lit 8)) (.reg .r15) (.lit 8)
def chunkOk (S : SState) : Bool :=
  loadSym S.mem 0 120 8 == .reg .rcx && loadSym S.mem 0 200 8 == mnS && loadSym S.mem 0 216 8 == .reg .r15 &&
    loadSym S.mem 0 208 8 == .reg .r12

/-- A zeroed YMM register, as the executor folds `vxorps` of a register with itself. -/
def zR (_q : Nat) : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)

theorem wC_0 : (chunkOk wC.S0 && wC.S0.reg .rsp == some (.ptr 0 96) && wC.S0.reg .r14 == some (.reg .r14) &&
    wC.S0.reg .rbp == some (.reg .rbp) && (List.range 8).all (fun q => wC.S0.vreg (ymmR q) == some (zR q)) &&
    writesWithin wC.S0 [(0, 120, 128), (0, 200, 224)] && wC.S0.regions == [896, 24, 48, 16, 64]) = true := by
  decide +kernel

/-- The broadcast of `high[i]` (region `r`) at 480: its words `h0, h1, h0, h1, ...`. -/
def bcS (r j : Nat) : Sym := .vlane (.un .low .W256 (.un .broadcast128 .W256 (.lanes4 (.load r 0 8) (.load r 8 8) (.lit 0)
  (.lit 0)))) (j % 4)
/-- The low words (region `r`) in YMM0 and YMM1. -/
def lo0 (r : Nat) : VSym := .lanes4 (.load r 0 8) (.load r 8 8) (.load r 16 8) (.load r 24 8)
def lo1 (r : Nat) : VSym := .lanes4 (.load r 32 8) (.load r 40 8) (.load r 48 8) (.load r 56 8)
/-- A call to `mul_base_unreduced`: input at 480, output at 224, the return address at 88, the broadcast from region
`r`, the low words from region `l`, spill slot `j` (at `608 + 8 j`) holding `sp j`. -/
def mulOk (S : SState) (r l : Nat) (sp : Nat → Sym) : Bool :=
  S.reg .rdi == some (.ptr 0 224) && S.reg .rsi == some (.ptr 0 480) && S.reg .rsp == some (.ptr 0 88) &&
    S.reg .r14 == some (.reg .r14) && S.reg .rbp == some (.reg .rbp) &&
    S.vreg .mm0 == some (lo0 l) && S.vreg .mm1 == some (lo1 l) &&
    (List.range 16).all (fun j => loadSym S.mem 0 (480 + 8 * j) 8 == bcS r j) &&
    (List.range 32).all (fun j => loadSym S.mem 0 (608 + 8 * j) 8 == sp j)

def zSp (_j : Nat) : Sym := .lit 0
def xSp (j : Nat) : Sym := .bin .xor .W64 (.load 0 (608 + 8 * j) 8) (.load 0 (224 + 8 * j) 8)
def r12C : Sym := .bin .add .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.load 1 16 8)
  (.lit 4)) (.lit 2))

theorem wC_4 : (mulOk wC.S4 3 4 zSp && chunkOk wC.S4 && wC.S4.reg .r13 == some (.lit 0) &&
    wC.S4.reg .r15 == some (.load 1 8 8) && wC.S4.reg .rbx == some (.bin .mul .W64 (.reg .rcx) (.lit 8)) &&
    wC.S4.reg .r12 == some r12C &&
    writesWithin wC.S4 [(0, 88, 96), (0, 120, 128), (0, 200, 224), (0, 480, 864)] &&
    wC.S4.regions == [896, 24, 48, 16, 64]) = true := by decide +kernel

theorem wT_3 : (mulOk wT.S3 2 3 xSp && wT.S3.reg .r13 == some (.bin .add .W64 (.lit 48) (.reg .r13)) &&
    [Reg64.rbx, .r12, .r15].all (fun q => wT.S3.reg q == some (.reg q)) &&
    writesWithin wT.S3 [(0, 88, 96), (0, 480, 864)] && wT.S3.regions == [896, 48, 16, 64]) = true := by decide +kernel

/-- The accumulator register `q` after a table turn: its spill slot's lanes XOR the product's. -/
def xR (q : Nat) : VSym := .lanes4 (xSp (4 * q)) (xSp (4 * q + 1)) (xSp (4 * q + 2)) (xSp (4 * q + 3))

theorem wT_4 : (wT.S4.reg .rsp == some (.ptr 0 96) && wT.S4.reg .r14 == some (.reg .r14) &&
    wT.S4.reg .rbp == some (.reg .rbp) && (List.range 8).all (fun q => wT.S4.vreg (ymmR q) == some (xR q)) &&
    wT.S4.mem == [] && wT.S4.regions == [896, 48, 16, 64]) = true := by decide +kernel

theorem wZ_0 : (wZ.S0.reg .rdi == some (.ptr 0 480) && wZ.S0.reg .rsi == some (.ptr 0 224) &&
    wZ.S0.reg .rsp == some (.ptr 0 88) && wZ.S0.reg .r14 == some (.reg .r14) && wZ.S0.reg .rbp == some (.reg .rbp) &&
    wZ.S0.reg .r12 == some (.load 0 208 8) &&
    wZ.S0.reg .r13 == some (.bin .add .W64 (.load 0 208 8) (.bin .shl .W64 (.load 0 200 8) (.lit 4))) &&
    wZ.S0.reg .r15 == some (.bin .sub .W64 (.load 0 216 8) (.load 0 200 8)) &&
    wZ.S0.reg .rbx == some (.bin .add .W64 (.load 0 208 8) (.bin .shl .W32 (.un .trunc .W32 (.load 0 200 8)) (.lit 4))) &&
    (List.range 32).all (fun j => loadSym wZ.S0.mem 0 (224 + 8 * j) 8 == .var j) &&
    loadSym wZ.S0.mem 0 120 8 == .bin .add .W64 (.load 0 120 8) (.lit 1) &&
    writesWithin wZ.S0 [(0, 88, 96), (0, 120, 128), (0, 224, 480)] && wZ.S0.regions == [896]) = true := by
  decide +kernel

/-- The add-in's conditions: more of the chunk, the next task, the range's end. -/
def c15 : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0))
def cE : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.load 0 184 8))

/-- After `reduce`, `mn` elements: element word `o` gets the reduced word at `480 + o`. -/
def addOk (S : SState) (mn : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 96) && S.reg .rbp == some (.reg .rbp) &&
    (List.range (2 * mn)).all (fun w => loadSym S.mem 1 (8 * w) 8 ==
      .bin .xor .W64 (.load 1 (8 * w) 8) (.load 0 (480 + 8 * w) 8)) &&
    writesWithin S [(1, 0, 16 * mn), (0, 256, 400)] && S.regions == [896, 16 * mn]

def rOk (mn : Nat) : Bool :=
  match wR mn with
  | some [l0, l1, l2] =>
    l0.stop == .at 61 && l1.stop == .at 30 && l2.stop == .at 202 &&
      l0.conds == [(c15, true)] && l1.conds == [(cE, true), (c15, false)] && l2.conds == [(cE, false), (c15, false)] &&
      addOk l0.S mn && addOk l1.S mn && l0.S.reg .r12 == some (.reg .rbx) &&
      l0.S.reg .rbx == some (.load 0 192 8) && l0.S.reg .rcx == some (.load 0 120 8) &&
      l0.S.reg .r14 == some (.reg .r14) && l0.S.reg .r15 == some (.reg .r15) &&
      l1.S.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1))
  | _ => false

theorem r_ok : ∀ n < 8, rOk (n + 1) = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) &&
    [0, 1, 2, 3, 4, 5].all (fun i => wX.S0.reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) ==
      some (.load 0 (8 * i) 8)) && wX.S0.mem == []) = true := by decide +kernel

/-! ## The model -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`: `&lambda` (0), `eq` (8, 16), `&lo` (24), `&tables` (32), `basis` (40), `1 << lo` (48), its
length (56). -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def lamP (m : MachineData) : BitVec 64 := cw m 0
def eqP (m : MachineData) : BitVec 64 := cw m 8
def eqN (m : MachineData) : Nat := (cw m 16).toNat
def loQ (m : MachineData) : BitVec 64 := cw m 24
def tbQ (m : MachineData) : BitVec 64 := cw m 32
def bP (m : MachineData) : BitVec 64 := cw m 40
def Wn (m : MachineData) : Nat := (cw m 48).toNat
def bN (m : MachineData) : Nat := (cw m 56).toNat
/-- `lo`'s shift count, as `SHLX` reads it. -/
def sh (m : MachineData) : Nat := (word m.dmem (loQ m)).toNat % 64
/-- The tables: entry `t` at `tD + 48 t`, its `low` (pointer at 8, length at 16) and `high` (32, 40). -/
def tD (m : MachineData) : BitVec 64 := word m.dmem (tbQ m + BitVec.ofNat 64 8)
def tN (m : MachineData) : Nat := (word m.dmem (tbQ m + BitVec.ofNat 64 16)).toNat
def tE (m : MachineData) (t : Nat) : BitVec 64 := tD m + BitVec.ofNat 64 (48 * t)
def lowP (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (tE m t + BitVec.ofNat 64 8)
def lowN (m : MachineData) (t : Nat) : Nat := (word m.dmem (tE m t + BitVec.ofNat 64 16)).toNat
def highP (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (tE m t + BitVec.ofNat 64 32)
def highN (m : MachineData) (t : Nat) : Nat := (word m.dmem (tE m t + BitVec.ofNat 64 40)).toNat
/-- Task `i`'s chunk: its length and base; `eq`'s slice at `i << lo` (wrapping). -/
def oL (m : MachineData) (i : Nat) : Nat := min (Wn m) (bN m - Wn m * i)
def oB (m : MachineData) (i : Nat) : BitVec 64 := bP m + BitVec.ofNat 64 (16 * (Wn m * i))
def ix (m : MachineData) (i : Nat) : Nat := (BitVec.ofNat 64 i <<< sh m).toNat
def eB (m : MachineData) (i : Nat) : BitVec 64 := eqP m + BitVec.ofNat 64 (16 * ix m i)
def lamV (m : MachineData) : V := pair (word m.dmem (lamP m + BitVec.ofNat 64 8)) (word m.dmem (lamP m))
section
variable [XHostV]

/-- `out[j] + lambda * eq[(i << lo) + j]`, `axpy`'s value. -/
def axV (m : MachineData) (i j : Nat) : V :=
  word128 m.dmem (oB m i + BitVec.ofNat 64 (16 * j)) ^^^
    mulF128 (word128 m.dmem tableAddr) (lamV m) (word128 m.dmem (eB m i + BitVec.ofNat 64 (16 * j)))
/-- Half `h` of `high_t[i].c * low_t[x]`, and the sum over tables `< n`. -/
def prodH (m : MachineData) (t i x c h : Nat) : BitVec 64 :=
  (BitVec.clmul (word m.dmem (highP m t + BitVec.ofNat 64 (16 * i + 8 * c)))
    (word m.dmem (lowP m t + BitVec.ofNat 64 (8 * x)))).extractLsb' (64 * h) 64
def acc (m : MachineData) (n i x c h : Nat) : BitVec 64 := (List.range n).foldl (fun a t => a ^^^ prodH m t i x c h) 0
/-- Element `j`'s coefficient `c` of task `i` after the task: `axpy`'s value plus the reduced sum. -/
def newW (m : MachineData) (i j c : Nat) : BitVec 64 :=
  (axV m i j).extractLsb' (64 * c) 64 ^^^ red64 (acc m (tN m) i j c 0) (acc m (tN m) i j c 1)
/-- Accumulator word `w` of chunk `k`: element `2 (w / 8) + w / 2 % 2`, coefficient `w / 4 % 2`, half `w % 2`. -/
def eOfW (w : Nat) : Nat := 2 * (w / 8) + w / 2 % 2
def accK (m : MachineData) (n i k w : Nat) : BitVec 64 := acc m n i (8 * k + eOfW w) (w / 4 % 2) (w % 2)

/-! ## The stack -/

def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame: 896 bytes below the aligned area (the callees' frames included). -/
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 896
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 976

/-- Written by tasks `s .. i` and the stack. -/
def Wr (m : MachineData) (i : Nat) (p : BitVec 64) : Prop :=
  (∃ i', sOf m ≤ i' ∧ i' < i ∧ InRange (oB m i') (16 * oL m i') p) ∨ InRange (T m) 976 p

/-- Tasks `s .. i` done, and task `i`'s first `j` elements. -/
def Done (m : MachineData) (d : DataMem) (i j : Nat) : Prop :=
  ∀ i', sOf m ≤ i' → i' ≤ i → ∀ j', (if i' < i then j' < oL m i' else j' < j) → ∀ c < 2,
    word d (oB m i' + BitVec.ofNat 64 (16 * j' + 8 * c)) = newW m i' j' c

/-- The precondition: the tasks' chunks inside `basis`, their `eq` slices inside `eq`, `i < high_t.len()` and eight low
words for every chunk (else the Rust panics); the stack, the closure, `lo`, `lambda`, the tables, their `low` and `high`,
`eq`, `basis` and the two `G_SPILL` tables data memory, apart where read and written, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  wPos : 0 < Wn m
  bB : ∀ i, sOf m ≤ i → i < eOf m → Wn m * i < bN m
  eqB : ∀ i, sOf m ≤ i → i < eOf m → ix m i + oL m i ≤ eqN m
  hiB : ∀ i, sOf m ≤ i → i < eOf m → ∀ t < tN m, i < highN m t
  loB : ∀ i, sOf m ≤ i → i < eOf m → ∀ t < tN m, ∀ k, 8 * k < oL m i → 8 * k + 8 ≤ lowN m t
  kLo : 976 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 984
  kNw : NoWrap (T m) 984
  cMap : Mapped m.dmem (clOf m) 64
  cNw : NoWrap (clOf m) 64
  oMap : Mapped m.dmem (loQ m) 8
  oNw : NoWrap (loQ m) 8
  aMap : Mapped m.dmem (lamP m) 16
  aNw : NoWrap (lamP m) 16
  hMap : Mapped m.dmem (tbQ m) 24
  hNw : NoWrap (tbQ m) 24
  dMap : Mapped m.dmem (tD m) (48 * tN m)
  dNw : NoWrap (tD m) (48 * tN m)
  lMap : ∀ t < tN m, Mapped m.dmem (lowP m t) (8 * lowN m t)
  lNw : ∀ t < tN m, NoWrap (lowP m t) (8 * lowN m t)
  gMap : ∀ t < tN m, Mapped m.dmem (highP m t) (16 * highN m t)
  gNw : ∀ t < tN m, NoWrap (highP m t) (16 * highN m t)
  qMap : Mapped m.dmem (eqP m) (16 * eqN m)
  qNw : NoWrap (eqP m) (16 * eqN m)
  bMap : Mapped m.dmem (bP m) (16 * bN m)
  bNw : NoWrap (bP m) (16 * bN m)
  xMap : Mapped m.dmem tableAddr 16
  xNw : NoWrap tableAddr 16
  xAl : tableAddr.toNat % 2 ^ 4 = 0
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  r0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  r1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  -- The stack apart from everything.
  kC : Apart (T m) 984 (clOf m) 64
  kO : Apart (T m) 984 (loQ m) 8
  kA : Apart (T m) 984 (lamP m) 16
  kH : Apart (T m) 984 (tbQ m) 24
  kD : Apart (T m) 984 (tD m) (48 * tN m)
  kL : ∀ t < tN m, Apart (T m) 984 (lowP m t) (8 * lowN m t)
  kG : ∀ t < tN m, Apart (T m) 984 (highP m t) (16 * highN m t)
  kQ : Apart (T m) 984 (eqP m) (16 * eqN m)
  kB : Apart (T m) 984 (bP m) (16 * bN m)
  kX : Apart (T m) 984 tableAddr 16
  kR : Apart (T m) 984 AccReduce.T 16
  -- `basis`, written, apart from what is read.
  bC : Apart (bP m) (16 * bN m) (clOf m) 64
  bO : Apart (bP m) (16 * bN m) (loQ m) 8
  bA : Apart (bP m) (16 * bN m) (lamP m) 16
  bH : Apart (bP m) (16 * bN m) (tbQ m) 24
  bD : Apart (bP m) (16 * bN m) (tD m) (48 * tN m)
  bL : ∀ t < tN m, Apart (bP m) (16 * bN m) (lowP m t) (8 * lowN m t)
  bG : ∀ t < tN m, Apart (bP m) (16 * bN m) (highP m t) (16 * highN m t)
  bQ : Apart (bP m) (16 * bN m) (eqP m) (16 * eqN m)
  bX : Apart (bP m) (16 * bN m) tableAddr 16
  bR : Apart (bP m) (16 * bN m) AccReduce.T 16
  -- What one walk reads together.
  oA : Apart (loQ m) 8 (lamP m) 16
  hD : Apart (tbQ m) 24 (tD m) (48 * tN m)
  hL : ∀ t < tN m, Apart (tbQ m) 24 (lowP m t) (8 * lowN m t)
  hG : ∀ t < tN m, Apart (tbQ m) 24 (highP m t) (16 * highN m t)
  dL : ∀ t < tN m, Apart (tD m) (48 * tN m) (lowP m t) (8 * lowN m t)
  dG : ∀ t < tN m, Apart (tD m) (48 * tN m) (highP m t) (16 * highN m t)
  lG : ∀ t < tN m, Apart (lowP m t) (8 * lowN m t) (highP m t) (16 * highN m t)
  xQ : Apart tableAddr 16 (eqP m) (16 * eqN m)

/-- The postcondition: each task's elements `axpy`'s value plus the reduced products; nothing written but the tasks'
chunks and the stack below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Done m m'.dmem (eOf m) 0 ∧ SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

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

/-- The frame's constants: closure word `o` at frame offset `f` (`cstSlots`), the range's end at 184. -/
structure Cst (m : MachineData) (st : MachineState) : Prop where
  cs : ∀ p ∈ cstSlots, word st.data.dmem (G m + BitVec.ofNat 64 p.1) = cw m p.2
  c184 : word st.data.dmem (G m + BitVec.ofNat 64 184) = m.regs.get64 .rdx

/-- Task `i`'s state between its steps: tasks before done, its first `j` elements done, the rest `axpy`'s values (once
`axpy` ran, `ax`), nothing written but tasks up to `i` and the stack. -/
structure Tk (m : MachineData) (i j : Nat) (ax : Bool) (st : MachineState) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  done : Done m st.data.dmem i j
  rest : ax = true → ∀ j', j ≤ j' → j' < oL m i → word128 st.data.dmem (oB m i + BitVec.ofNat 64 (16 * j')) = axV m i j'
  frame : SameOutside m.dmem st.data.dmem (Wr m (if ax then i + 1 else i))

/-- A register of four lanes, as `lanes4` evaluates. -/
def L4 (a b c d : BitVec 64) : BitVec 512 := ((d ++ c) ++ (b ++ a)).zeroExtend 512

/-- Chunk `k`'s length `min(rem, 8)`. -/
def mnK (m : MachineData) (i k : Nat) : Nat := min (oL m i - 8 * k) 8

/-- At task `i`'s head. -/
structure H30 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  rbx : st.data.regs.get64 .rbx = tbQ m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 96
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i 0 false st

/-- Back from `axpy`. -/
structure A58 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 58)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  rbx : st.data.regs.get64 .rbx = tbQ m
  r12 : st.data.regs.get64 .r12 = oB m i
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (oL m i)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 96
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i 0 true st

/-- At chunk `kk`'s head. -/
structure C61 (k : Nat) (m : MachineData) (i kk : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 61)
  lt : 8 * kk < oL m i
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 kk
  r12 : st.data.regs.get64 .r12 = oB m i + BitVec.ofNat 64 (128 * kk)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (oL m i - 8 * kk)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  rbx : st.data.regs.get64 .rbx = tbQ m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 96
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i (8 * kk) true st

/-- Chunk `kk`'s frame words. -/
structure CW (m : MachineData) (i kk : Nat) (st : MachineState) : Prop where
  w120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = BitVec.ofNat 64 kk
  w200 : word st.data.dmem (G m + BitVec.ofNat 64 200) = BitVec.ofNat 64 (mnK m i kk)
  w208 : word st.data.dmem (G m + BitVec.ofNat 64 208) = oB m i + BitVec.ofNat 64 (128 * kk)
  w216 : word st.data.dmem (G m + BitVec.ofNat 64 216) = BitVec.ofNat 64 (oL m i - 8 * kk)

/-- Back from table `t`'s product: the sum over the tables before in the spill slots, the product at 224. -/
structure R115 (k : Nat) (m : MachineData) (i kk t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 115)
  tlt : t < tN m
  lt : 8 * kk < oL m i
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (48 * tN m)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (48 * t)
  r15 : st.data.regs.get64 .r15 = tD m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * kk)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  rsp : rspOf st.data = G m + BitVec.ofNat 64 96
  cw : CW m i kk st
  spill : ∀ w < 32, word st.data.dmem (G m + BitVec.ofNat 64 (608 + 8 * w)) = accK m t i kk w
  out : ∀ w < 32, word st.data.dmem (G m + BitVec.ofNat 64 (224 + 8 * w)) =
    prodH m t i (8 * kk + eOfW w) (w / 4 % 2) (w % 2)
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i (8 * kk) true st

/-- Before `reduce`: the sums over all tables in the accumulator registers. -/
structure E144 (k : Nat) (m : MachineData) (i kk : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 144)
  lt : 8 * kk < oL m i
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  rsp : rspOf st.data = G m + BitVec.ofNat 64 96
  cw : CW m i kk st
  regs : ∀ q < 8, st.data.zmms.get512 (ymmR q) = L4 (accK m (tN m) i kk (4 * q)) (accK m (tN m) i kk (4 * q + 1))
    (accK m (tN m) i kk (4 * q + 2)) (accK m (tN m) i kk (4 * q + 3))
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i (8 * kk) true st

/-- Back from `reduce`: chunk `kk`'s reduced sums at 480. -/
structure Z167 (k : Nat) (m : MachineData) (i kk : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 167)
  lt : 8 * kk < oL m i
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i
  r12 : st.data.regs.get64 .r12 = oB m i + BitVec.ofNat 64 (128 * kk)
  rbx : st.data.regs.get64 .rbx = oB m i + BitVec.ofNat 64 (128 * kk + 16 * mnK m i kk)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (oL m i - 8 * kk - mnK m i kk)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 96
  w120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = BitVec.ofNat 64 (kk + 1)
  red : ∀ e < 8, ∀ c < 2, word st.data.dmem (G m + BitVec.ofNat 64 (480 + 16 * e + 8 * c)) =
    red64 (acc m (tN m) i (8 * kk + e) c 0) (acc m (tN m) i (8 * kk + e) c 1)
  fix : Fix m st
  cst : Cst m st
  tk : Tk m i (8 * kk) true st

/-- Past the range. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 202)
  fix : Fix m st
  done : Done m st.data.dmem (eOf m) 0
  frame : SameOutside m.dmem st.data.dmem (Wr m (eOf m))

/-! ## Geometry -/

omit [XHostV] in
theorem geo {m : MachineData} (h : 976 ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 896 ∧
      (T m).toNat = (rspOf m).toNat - 976 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem g_add {m : MachineData} (h : 976 ≤ (rspOf m).toNat) {o : Nat} (ho : o ≤ 896) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨-, hg, -⟩ := geo h
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by omega)]

omit [XHostV] in
theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem g_al {m : MachineData} (h : 976 ≤ (rspOf m).toNat) : (G m).toNat % 2 ^ 5 = 0 := by
  obtain ⟨-, hg, -⟩ := geo h
  omega

omit [XHostV] in
theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hX : ∀ p, X p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) : word d' a = word d a :=
  hf.word fun i hi h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

omit [XHostV] in
theorem frR [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S st'.data) (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hr : R[r]? = some (b, sz)) (hl : ∀ p ∈ lim, p.1 = r) :
    SameOutside d.dmem st'.data.dmem (fun q => ∃ p ∈ lim, b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ⟨p, hp, by
    simp only [Env.ofMachine_regions] at hbq
    rw [hl p hp, hr] at hbq
    cases hbq
    exact ⟨h1, h2⟩⟩

omit [XHostV] in
theorem ofN_eq {n : Nat} (hn : n < 2 ^ 64) (x : BitVec 64) : BitVec.ofNat 64 n = x ↔ n = x.toNat :=
  ⟨fun h => by rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn], fun h => by rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

omit [XHostV] in
theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The places of the frame, the saves and the stack. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat % 32 = 0 ∧ (T m).toNat < (G m).toNat ∧ (G m).toNat + 896 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T m).toNat + 976 = (rspOf m).toNat ∧ (T m).toNat + 984 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 896 ∧ NoWrap (G m) 896 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

theorem keepG {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 896)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 8 ≤ p.toNat) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hg := g_add hpre.kLo (o := o) (by omega)
  exact keepW hf (by omega) fun p hp => by rw [hg]; exact hX p hp

/-- `basis`' bytes. -/
def BA (m : MachineData) (p : BitVec 64) : Prop := (bP m).toNat ≤ p.toNat ∧ p.toNat < (bP m).toNat + 16 * bN m

theorem fix_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fix m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) ∨ BA m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have kB := hpre.kB
  unfold Apart at kB
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hX p hp with h | h <;> unfold BA at * <;> omega
  exact ⟨hrbp.trans hF.rbp, fun i hi => (hw _ (by omega)).trans (hF.sv i hi), (hw 48 (by decide)).trans hF.ret,
    hdf.trans hF.df, hF.kept.trans hk⟩

omit [XHostV] in
theorem fix_of_eq {m : MachineData} {st st' : MachineState} (hd : st'.data.dmem = st.data.dmem)
    (hb : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df) (hF : Fix m st) :
    Fix m st' :=
  ⟨hb.trans hF.rbp, fun i hi => hd ▸ hF.sv i hi, hd ▸ hF.ret, hdf.trans hF.df, hd ▸ hF.kept⟩

omit [XHostV] in
theorem cst_of_eq {m : MachineData} {st st' : MachineState} (hd : st'.data.dmem = st.data.dmem) (hC : Cst m st) :
    Cst m st' := ⟨fun p hp => hd ▸ hC.cs p hp, hd ▸ hC.c184⟩

/-- The constants avoid what a step writes: the frame below 128 or from 200, `basis`, the stack below the frame. -/
theorem cst_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hC : Cst m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + 128 ∨ ((G m).toNat + 200 ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) ∨
      BA m p) : Cst m st' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have kB := hpre.kB
  unfold Apart at kB
  have hk : ∀ o, 128 ≤ o → o + 8 ≤ 200 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1' h2' => keepG hpre hf (by omega) fun p hp => by
    rcases hX p hp with h | h | h <;> unfold BA at * <;> omega
  refine ⟨fun q hq => (hk q.1 ?_ ?_).trans (hC.cs q hq), (hk 184 (by decide) (by decide)).trans hC.c184⟩ <;>
    simp only [cstSlots, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Chunk arithmetic -/

omit [XHostV] in
/-- `SHLX`'s count from `lo`'s low byte. -/
theorem sc_merge (x b : BitVec 64) : shiftCount .W64 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 b)) =
    b.toNat % 64 := by
  simp only [shiftCount, BinOp.apply, UnOp.apply, Gf2.low8_replaceLow, shiftMask]
  have h : (low .W8 (ext .W8 (low .W8 b))).toNat = b.toNat % 256 := by
    simp [low, ext, Width.bits, BitVec.toNat_setWidth]
  rw [h, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [XHostV] in
theorem ixS_toNat (i : Nat) (n : Nat) : (BitVec.ofNat 64 i <<< n).toNat < 2 ^ 64 := (BitVec.ofNat 64 i <<< n).isLt

/-- Task `i`'s chunk inside `basis`. -/
theorem ch_le {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    Wn m * i + oL m i ≤ bN m ∧ 1 ≤ oL m i ∧ oL m i ≤ Wn m := by
  have := hpre.bB i h1 h2
  have := hpre.wPos
  unfold oL
  omega

theorem oB_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (oB m i).toNat = (bP m).toNat + 16 * (Wn m * i) := by
  have := hpre.bB i h1 h2
  have b0 := hpre.bNw
  unfold NoWrap at b0
  unfold oB
  rw [toNat_add_ofNat _ _ (by omega)]

/-- Chunks of different tasks are apart: task `i'`'s ends before task `i`'s starts. -/
theorem ch_apart {m : MachineData} (hpre : Pre m) {i i' : Nat} (h1 : sOf m ≤ i') (h2 : i' < i) (h3 : i < eOf m) :
    (oB m i').toNat + 16 * oL m i' ≤ (oB m i).toNat := by
  rw [oB_nat hpre h1 (by omega), oB_nat hpre (by omega) h3]
  have := (ch_le hpre h1 (by omega)).2.2
  have h4 : Wn m * (i' + 1) ≤ Wn m * i := Nat.mul_le_mul_left _ h2
  rw [Nat.mul_succ] at h4
  omega

omit [XHostV] in
theorem minA (x y : BitVec 64) : (if x.ult y = true then x else y) = BitVec.ofNat 64 (min x.toNat y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> rename_i h <;> rw [Nat.mod_eq_of_lt (by have := x.isLt; have := y.isLt; omega)] <;> omega

omit [XHostV] in
theorem subN {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- What tasks before `i` and the stack wrote, as intervals. -/
theorem wr_iv {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {p : BitVec 64} (h : Wr m i p) :
    ((bP m).toNat ≤ p.toNat ∧ p.toNat < (bP m).toNat + 16 * bN m) ∨
      ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 976) := by
  obtain ⟨_, _, _, _, h4, h5⟩ := gp hpre
  have b0 := hpre.bNw
  unfold NoWrap at b0
  rcases h with ⟨i', h1, h2, h3⟩ | h
  · have hc := ch_le hpre h1 (by omega)
    have ho := oB_nat hpre h1 (by omega)
    rw [inRange_iff (by rw [ho]; omega)] at h3
    left; omega
  · rw [inRange_iff (by omega)] at h
    right; omega

/-- A word apart from `basis` and the stack keeps its value while tasks run. -/
theorem keepRd {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {a : BitVec 64} {n : Nat} (hb : Apart a n (bP m) (16 * bN m))
    (hk : Apart a n (T m) 984) (ha : NoWrap a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  unfold Apart at hb hk
  unfold NoWrap at ha
  exact keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
    rw [toNat_add_ofNat _ _ (by omega)]
    rcases wr_iv hpre hi hp with h | h <;> omega

/-- Task `i`'s chunk keeps its value until task `i` writes it. -/
theorem keepCh {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {o : Nat} (ho : o + 8 ≤ 16 * oL m i) :
    word d (oB m i + BitVec.ofNat 64 o) = word m.dmem (oB m i + BitVec.ofNat 64 o) := by
  obtain ⟨_, _, _, _, h4, h5⟩ := gp hpre
  have kB := hpre.kB
  have b0 := hpre.bNw
  unfold Apart at kB
  unfold NoWrap at b0
  have hc := ch_le hpre h1 h2
  have hob := oB_nat hpre h1 h2
  exact keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
    rw [toNat_add_ofNat _ _ (by omega)]
    rcases hp with ⟨i', h1', h2', h3'⟩ | h
    · have ha := ch_apart hpre h1' h2' h2
      have hc' := ch_le hpre h1' (by omega)
      have ho' := oB_nat hpre h1' (by omega)
      rw [inRange_iff (by rw [ho']; omega)] at h3'
      omega
    · rw [inRange_iff (by omega)] at h
      omega

/-- The frame's environment and its match, RSP 96 into the frame. -/
theorem envF {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 96) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) ret) SF st.data ∧
      ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) ret) =
        word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hga, _, _, _, _, _⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  refine ⟨Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _), ?_, fun o ho => load_eq (r := 0) rfl hmG ho⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) ret) (init [896] [(.rsp, .ptr 0 96)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega)

/-- **The exit**: the saves popped, the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (stepX) (Ret m) st := by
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
  refine ⟨?_, ?_, ⟨hd ▸ hX.done, hd ▸ hX.frame, fun q hq => ?_, hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩⟩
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

omit [XHostV] in
theorem cst_le : ∀ q ∈ cstSlots, q.1 + 8 ≤ 896 ∧ q.2 + 8 ≤ 64 := by decide

/-- Before any task, nothing is done. -/
theorem done_zero {m : MachineData} {d : DataMem} {i : Nat} (h : i ≤ sOf m) : Done m d i 0 := by
  intro i' h1 h2 j' hj
  have : i' = i := by omega
  subst this
  simp at hj

/-- **The prologue**: the pushes, the aligned frame, the closure's words; the first task's head, or the exit. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H30 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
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
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only at h1 h2
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 96 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 800) = _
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
  have kC := hpre.kC
  have c0 := hpre.cNw
  unfold Apart at kC
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 64 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = cw m o :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 896), (clOf m, 64)] (fun _ => 0) 0
  have a1 : Apart (G m) 896 (clOf m) 64 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 64 → (Sym.load 1 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [896, 64] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 96).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega)
  have hrg : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      InRange (T m) 976 p := fun p hp => by
    have := hX1 p hp
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have hgT : ∀ p : BitVec 64, (G m).toNat ≤ p.toNat → p.toNat < (G m).toNat + 896 → InRange (T m) 976 p := by
    intro p h1 h2
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  -- The saves and the return address, past the frame's writes.
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) →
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
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_),
    fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inl ?_), trivial⟩
  · -- An empty range.
    ok_split wP_0 with hbp0 hsp0 h184 hww0 hrg0
    have hes := (hcond _ hc2.1).mp rfl
    have hf2 := frR hm2 hwfP hww0 (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 184, 192)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    exact ⟨hpc2, hsave st2 _ hf2 hX (hm2.regs .rbp _ hbp0) hm2.df (hm2.kept hwfP), done_zero hes,
      (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)⟩
  · -- The first task's head.
    ok_split wP_1 with hbp1' hsp1' h14 hbx h184 hcs hww1' hrg1'
    have hlt : sOf m < eOf m := by
      have := hcond _ hc2.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf2 := frR hm2 hwfP hww1' (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 128, 200)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    have hw : ∀ o, o + 8 ≤ 896 → word st2.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm2.word hwfP (r := 0) (sz := 896) (by rw [hrg1']; rfl) rfl ho
    refine ⟨hpc2, (hm2.regs .r14 _ h14).trans (hrsi1.trans (toN _)), (hm2.regs .rbx _ hbx).trans (hl1 32 (by decide)),
      (hm2.regs .rsp _ hsp1').trans (eval_ptr rfl 96),
      hsave st2 _ hf2 hX (hm2.regs .rbp _ hbp1') hm2.df (hm2.kept hwfP), ⟨fun q hq => ?_, ?_⟩,
      ⟨Nat.le_refl _, hlt, done_zero (Nat.le_refl _), fun h => absurd h (by decide), ?_⟩⟩
    · rw [hw q.1 (cst_le q hq).1, beq_iff_eq.mp (List.all_eq_true.mp hcs q hq)]
      exact hl1 q.2 (cst_le q hq).2
    · rw [hw 184 (by decide), h184]
      exact hrdx1
    · exact (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)

/-- `basis`' chunk `i` at element `j`, and `eq`'s slice. -/
theorem eB_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    (eB m i).toNat = (eqP m).toNat + 16 * ix m i := by
  have := hpre.eqB i h1 h2
  have := (ch_le hpre h1 h2).2.1
  have q0 := hpre.qNw
  unfold NoWrap at q0
  unfold eB
  rw [toNat_add_ofNat _ _ (by omega)]

omit [XHostV] in
theorem shl4 (n : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

omit [XHostV] in
theorem w128_eq {d d' : DataMem} {a : BitVec 64} (h0 : word d' a = word d a)
    (h8 : word d' (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8)) : word128 d' a = word128 d a := by
  unfold word128; rw [h0, h8]

/-- Back from `axpy`: the chunk its values, the rest as before. -/
theorem tback {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hH : H30 k m i st)
    {d1 : MachineData} (rdi1 : reg d1 .rdi = oB m i) (r121 : reg d1 .r12 = oB m i)
    (r151 : reg d1 .r15 = BitVec.ofNat 64 (oL m i)) (r141 : reg d1 .r14 = BitVec.ofNat 64 i)
    (rbx1 : reg d1 .rbx = tbQ m) (rbp1 : reg d1 .rbp = st.data.regs.get64 .rbp)
    (rcx1 : reg d1 .rcx = word m.dmem (lamP m + BitVec.ofNat 64 8)) (rdx1 : reg d1 .rdx = word m.dmem (lamP m))
    (r81 : reg d1 .r8 = eB m i) (rsp1 : rspOf d1 = G m + BitVec.ofNat 64 88) (df1 : d1.df = st.data.df)
    (hn : FieldAxpy.n d1 = oL m i) (hF : FieldAxpy.F d1 = G m + BitVec.ofNat 64 24)
    (hf1 : SameOutside st.data.dmem d1.dmem
      (fun q => ∃ p ∈ [(0, 88, 96)], (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2))
    (hk1 : Kept st.data.dmem d1.dmem) (st2 : MachineState) (hpc2 : st2.pc = Host.addrOf (k + 58))
    (hsp2 : rspOf st2.data = rspOf d1 + 8#64) (hQ : FieldAxpy.Post d1 st2.data) : A58 k m i st2 := by
  have hge := hH.tk.ge
  have hlt := hH.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m i) := by simpa using hH.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk : Kept m.dmem st.data.dmem := hH.fix.kept
  have hch := ch_le hpre hge hlt
  have b0 := hpre.bNw
  have q0 := hpre.qNw
  have x0 := hpre.xNw
  have kB := hpre.kB
  have kQ := hpre.kQ
  have kX := hpre.kX
  unfold NoWrap at b0 q0 x0
  unfold Apart at kB kQ kX
  have hob' := oB_nat hpre hge hlt
  have heb' := eB_nat hpre hge hlt
  have hg24 := g_add hpre.kLo (o := 24) (by decide)
  obtain ⟨hout, hf2, hsv⟩ := hQ
  have hg88 := g_add hpre.kLo (o := 88) (by decide)
  -- What the call and the callee wrote: the frame and the chunk.
  have hf12 := hf1.trans hf2
  have hX : ∀ p, ((∃ q ∈ [(0, 88, 96)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) ∨
      (InRange (FieldAxpy.y d1) (16 * FieldAxpy.n d1) p ∨ InRange (FieldAxpy.F d1) 64 p)) →
      ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96) ∨
        ((oB m i).toNat ≤ p.toNat ∧ p.toNat < (oB m i).toNat + 16 * oL m i) := by
    rintro p (⟨q, hq, h1, h2⟩ | h | h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      left; omega
    · have h' : InRange (oB m i) (16 * oL m i) p := by rw [← rdi1, ← hn]; exact h
      rw [inRange_iff (by rw [hob']; omega)] at h'
      right; exact h'
    · rw [hF, inRange_iff (by rw [hg24]; omega), hg24] at h
      left; omega
  have rbp2 : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp := (hsv.1 .rbp rfl).trans rbp1
  have df2 : st2.data.df = st.data.df := hsv.2.2.trans df1
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hchB : ∀ p : BitVec 64, (oB m i).toNat ≤ p.toNat → p.toNat < (oB m i).toNat + 16 * oL m i → BA m p :=
    fun p h1 h2 => by unfold BA; omega
  -- The chunk's words, the table's and `eq`'s, as before the task.
  have hd1 : ∀ a : BitVec 64, (∀ j < 8, ¬((G m).toNat + 88 ≤ (a + BitVec.ofNat 64 j).toNat ∧
      (a + BitVec.ofNat 64 j).toNat < (G m).toNat + 96)) → word d1.dmem a = word st.data.dmem a := by
    intro a ha
    exact hf1.word fun j hj ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ha j hj ⟨h1, h2⟩
  have hyw : ∀ o, o + 8 ≤ 16 * oL m i → word d1.dmem (oB m i + BitVec.ofNat 64 o) =
      word m.dmem (oB m i + BitVec.ofNat 64 o) := fun o ho =>
    (hd1 _ fun j hj h => by rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)] at h; omega).trans (keepCh hpre hge hlt hf0 ho)
  have hrd : ∀ (a : BitVec 64) (n : Nat), Apart a n (bP m) (16 * bN m) → Apart a n (T m) 984 → NoWrap a n →
      ∀ o, o + 8 ≤ n → word d1.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
    intro a n hb hkk ha o ho
    have hkk' := hkk
    have ha' := ha
    unfold Apart at hkk'
    unfold NoWrap at ha'
    exact (hd1 _ fun j hj h => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      omega).trans (keepRd hpre (by omega) hf0 hb hkk ha ho)
  have htab : word128 d1.dmem tableAddr = word128 m.dmem tableAddr := by
    have h0 := hrd tableAddr 16 hpre.bX.symm hpre.kX.symm hpre.xNw 0 (by decide)
    rw [BitVec.add_zero] at h0
    exact w128_eq h0 (hrd tableAddr 16 hpre.bX.symm hpre.kX.symm hpre.xNw 8 (by decide))
  refine ⟨hpc2, (hsv.1 .r14 rfl).trans r141,
    (hsv.1 .rbx rfl).trans rbx1, (hsv.1 .r12 rfl).trans r121,
    (hsv.1 .r15 rfl).trans r151, hsp2.trans (by rw [rsp1, BitVec.add_assoc]; rfl),
    fix_keep hpre hH.fix hf12 (fun p hp => (hX p hp).elim (fun h => .inl ⟨by omega, by omega⟩)
      fun h => .inr (hchB p h.1 h.2)) rbp2 df2 hk2,
    cst_keep hpre hH.cst hf12 (fun p hp => (hX p hp).elim (fun h => .inl (by omega))
      fun h => .inr (.inr (hchB p h.1 h.2))), ⟨hge, hlt, ?_, fun _ j' _ hj' => ?_, ?_⟩⟩
  · -- Tasks before `i` untouched.
    intro i' h1 h2 j' hj c hc
    have hi' : i' < i := by
      rcases Nat.lt_or_ge i' i with h | h
      · exact h
      · simp [show i' = i by omega] at hj
    simp only [hi', ↓reduceIte] at hj
    have ha := ch_apart hpre h1 hi' hlt
    have hc' := ch_le hpre h1 (by omega)
    have ho' := oB_nat hpre h1 (by omega)
    rw [keepW hf12 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hX p hp with h | h <;> omega]
    exact hH.tk.done i' h1 (by omega) j' (by simp only [hi', ↓reduceIte]; exact hj) c hc
  · -- The chunk: `axpy`'s values.
    have hy := hout j' (by rw [hn]; exact hj')
    have hya : FieldAxpy.yAt d1 j' = oB m i + BitVec.ofNat 64 (16 * j') := by
      unfold FieldAxpy.yAt FieldAxpy.y; rw [rdi1]
    have hxa : FieldAxpy.xAt d1 j' = eqP m + BitVec.ofNat 64 (16 * ix m i + 16 * j') := by
      unfold FieldAxpy.xAt FieldAxpy.x; rw [r81, eB, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hya] at hy
    rw [hy]
    unfold FieldAxpy.out axV
    rw [hya, hxa, htab]
    have hav : FieldAxpy.aV d1 = lamV m := by unfold FieldAxpy.aV lamV; rw [rcx1, rdx1]
    rw [hav]
    have hq0 := hpre.eqB i hge hlt
    have hA : word128 d1.dmem (oB m i + BitVec.ofNat 64 (16 * j')) = word128 m.dmem (oB m i + BitVec.ofNat 64 (16 * j')) :=
      w128_eq (hyw _ (by omega)) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hyw _ (by omega))
    have hB : word128 d1.dmem (eqP m + BitVec.ofNat 64 (16 * ix m i + 16 * j')) =
        word128 m.dmem (eB m i + BitVec.ofNat 64 (16 * j')) := by
      rw [eB, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact w128_eq (hrd _ _ hpre.bQ.symm hpre.kQ.symm hpre.qNw _ (by omega))
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hrd _ _ hpre.bQ.symm hpre.kQ.symm hpre.qNw _ (by omega))
    rw [hA, hB]
  · -- The frame.
    simp only [↓reduceIte]
    refine (hf0.trans hf12).mono fun p hp => ?_
    rcases hp with h | h
    · rcases h with ⟨i', h1, h2, h3⟩ | h
      · exact .inl ⟨i', h1, by omega, h3⟩
      · exact .inr h
    · rcases hX p h with h | h
      · right
        unfold InRange
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        omega
      · exact .inl ⟨i, hge, by omega, by rw [inRange_iff (by rw [hob']; omega)]; exact h⟩

/-- **A task's head**: `axpy` over the chunk; back from it with the chunk `axpy`'s values. -/
theorem thead {k : Nat} (hp : Placed code k) (hax : Spec (Labels.label axpyL) FieldAxpy.Pre FieldAxpy.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H30 k m i st) :
    Eventually (stepX) (A58 k m i) st := by
  have hge := hH.tk.ge
  have hlt := hH.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m i) := by simpa using hH.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hk : Kept m.dmem st.data.dmem := hH.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have kO := hpre.kO
  have kA := hpre.kA
  unfold Apart at kO kA
  have a1 : Apart (G m) 896 (loQ m) 8 := by unfold Apart; omega
  have a2 : Apart (G m) 896 (lamP m) 16 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 896), (loQ m, 8), (lamP m, 16)] (fun _ => 0) (Host.addrOf (k + 58)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hpre.aMap.of_kept hk, hpre.aNw⟩, trivial⟩
    (by simp [E, a1, a2, hpre.oA])
  have hld : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hc : ∀ q ∈ cstSlots, (Sym.load 0 q.1 8).eval E = cw m q.2 :=
    fun q hq => (hld q.1 (cst_le q hq).1).trans (hH.cst.cs q hq)
  have hm : Match E SH st.data := by
    have h0 : Match E (init [896, 8, 16] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show E.load 0 152 8 = E.base 1 + BitVec.ofInt 64 0
      rw [show E.load 0 152 8 = _ from hc (152, 24) (by decide), Env.base_eq (b := loQ m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 0 136 8 = E.base 2 + BitVec.ofInt 64 0
      rw [show E.load 0 136 8 = _ from hc (136, 0) (by decide), Env.base_eq (b := lamP m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := G m) (n := 896) rfl]; omega
  -- `lo`'s byte, and `i << lo`.
  have bO := hpre.bO
  have o0 := hpre.oNw
  unfold Apart at bO
  unfold NoWrap at o0
  have hlo : st.data.dmem.get? (loQ m) = m.dmem.get? (loQ m) := hf0 _ fun h => by
    rcases wr_iv hpre (by omega) h with h | h <;> omega
  have hbyte : (Sym.load 1 0 1).eval E = BitVec.ofNat 64 ((word m.dmem (loQ m)).toNat % 256) := by
    show BitVec.ofInt 64 (Int.ofBytes ((List.range 1).map fun j =>
      (st.data.dmem.get? (E.base 1 + BitVec.ofNat 64 (0 + j))).getD 0)) = _
    rw [Env.base_eq (b := loQ m) (n := 8) rfl]
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Nat.add_zero, BitVec.ofInt_natCast, BitVec.add_zero]
    have hb := X86.Pilot.DaDigestModel.byte_of_word (d := m.dmem) (a := loQ m) hpre.oMap rfl (i := 0) (by decide)
    rw [BitVec.add_zero] at hb
    rw [hlo, hb]
    simp
  have hr14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 i := hH.r14
  have hix : ixS.eval E = BitVec.ofNat 64 i <<< sh m := by
    show BinOp.apply .shl .W64 ((Sym.reg .r14).eval E) (BinOp.apply .merge .W8 ((Sym.load 0 152 8).eval E)
      (UnOp.apply .trunc .W8 ((Sym.load 1 0 1).eval E))) = _
    have hsc := sc_merge ((Sym.load 0 152 8).eval E) ((Sym.load 1 0 1).eval E)
    rw [hr14]
    simp only [BinOp.apply, low_W64, ext_W64] at hsc ⊢
    rw [hsc, hbyte, BitVec.toNat_ofNat]
    unfold sh
    congr 1
    omega
  have hixN : (ixS.eval E).toNat = ix m i := by rw [hix]; rfl
  have hiN : i < 2 ^ 64 := by
    have := (m.regs.get64 .rdx).isLt; simp only [Width.bits] at this; unfold eOf at hlt; omega
  have hch := ch_le hpre hge hlt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  have hqB := hpre.eqB i hge hlt
  have e160 : E.load 0 160 8 = cw m 16 := hc (160, 16) (by decide)
  have e176 : E.load 0 176 8 = cw m 48 := hc (176, 48) (by decide)
  have e168 : E.load 0 168 8 = cw m 56 := hc (168, 56) (by decide)
  have e144 : E.load 0 144 8 = cw m 40 := hc (144, 40) (by decide)
  have e128 : E.load 0 128 8 = cw m 8 := hc (128, 8) (by decide)
  have hWi : Wn m * i < 2 ^ 64 := by omega
  have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (cw m 48) = BitVec.ofNat 64 (Wn m * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiN, Nat.mul_comm]
    rfl
  have hsub : BinOp.apply .sub .W64 (cw m 56) (BitVec.ofNat 64 (Wn m * i)) = BitVec.ofNat 64 (bN m - Wn m * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show cw m 56 = BitVec.ofNat 64 (bN m) from toN _, subN (by omega) hbN]
  have hol : olS.eval E = BitVec.ofNat 64 (oL m i) := by
    simp only [olS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    rw [show E.regs .r14 = BitVec.ofNat 64 i from hH.r14, e176, e168, hmul, hsub, minA]
    unfold oL Wn
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrem : BinOp.apply .sub .W64 (cw m 16) (ixS.eval E) = BitVec.ofNat 64 (eqN m - ix m i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show cw m 16 = BitVec.ofNat 64 (eqN m) from toN _, show ixS.eval E = BitVec.ofNat 64 (ix m i) from
      hix.trans (toN _), subN (a := eqN m) (b := ix m i) (by omega) (cw m 16).isLt]
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .ult .W64 (E.load 0 160 8) (ixS.eval E) = true := hc0.1
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h
    rw [e160, hixN] at h
    unfold eqN at hqB
    omega
  · exfalso
    have h : ((SBool.cmp .ult .W64 olS (.bin .sub .W64 (.load 0 160 8) ixS)).not.and
      (SBool.cmp .eq .W64 olS (.bin .sub .W64 (.load 0 160 8) ixS)).not).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    rw [show E.load 0 160 8 = cw m 16 from e160, hol, hrem] at h
    obtain ⟨h1, h2⟩ := h
    have hq16 := (cw m 16).isLt
    unfold eqN at hqB
    simp only [BitVec.toNat_ofNat, Width.bits] at h1
    rcases Nat.lt_or_eq_of_le (show oL m i ≤ eqN m - ix m i by unfold eqN; omega) with h | h
    · exact h1 (by unfold eqN at h ⊢; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h)
    · exact h2 (by rw [h])
  · -- The call to `axpy`.
    ok_split wH_2 with hdi h12 hsi h9 h15 h8 hcx hdx hsp hbx h14 hbp hww hrg
    have hob : obS.eval E = oB m i := by
      simp only [obS, Sym.eval]
      rw [e144, e176, show E.regs .r14 = BitVec.ofNat 64 i from hH.r14, hmul, shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have heb : ebS.eval E = eB m i := by
      simp only [ebS, Sym.eval]
      rw [e128, show ixS.eval E = BitVec.ofNat 64 (ix m i) from hix.trans (toN _), shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hkA := hpre.bA.symm
    have hkA' := hpre.kA.symm
    have hlam : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (lamP m + BitVec.ofNat 64 o) := fun o ho =>
      (load_eq (r := 2) rfl (hpre.aMap.of_kept hk) ho).trans (keepRd hpre (by omega) hf0 hkA hkA' hpre.aNw ho)
    have rdi1 : reg d1 .rdi = oB m i := (hm1.regs .rdi _ hdi).trans hob
    have r121 : reg d1 .r12 = oB m i := (hm1.regs .r12 _ h12).trans hob
    have rsi1 : reg d1 .rsi = BitVec.ofNat 64 (oL m i) := (hm1.regs .rsi _ hsi).trans hol
    have r91 : reg d1 .r9 = BitVec.ofNat 64 (oL m i) := (hm1.regs .r9 _ h9).trans hol
    have r151 : reg d1 .r15 = BitVec.ofNat 64 (oL m i) := (hm1.regs .r15 _ h15).trans hol
    have r81 : reg d1 .r8 = eB m i := (hm1.regs .r8 _ h8).trans heb
    have rcx1 : reg d1 .rcx = word m.dmem (lamP m + BitVec.ofNat 64 8) := (hm1.regs .rcx _ hcx).trans (hlam 8 (by decide))
    have rdx1 : reg d1 .rdx = word m.dmem (lamP m) :=
      (hm1.regs .rdx _ hdx).trans ((hlam 0 (by decide)).trans (by rw [BitVec.add_zero]))
    have rsp1 : rspOf d1 = G m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 88)
    have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hkd : Kept m.dmem d1.dmem := hk.trans hk1
    have hn : FieldAxpy.n d1 = oL m i := by
      unfold FieldAxpy.n; rw [rsi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hF : FieldAxpy.F d1 = G m + BitVec.ofNat 64 24 := by
      unfold FieldAxpy.F
      rw [rsp1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, g_add hpre.kLo (o := 88) (by decide), g_add hpre.kLo (o := 24) (by decide),
        BitVec.toNat_ofNat]
      omega
    have b0 := hpre.bNw
    have q0 := hpre.qNw
    have x0 := hpre.xNw
    have kB := hpre.kB
    have kQ := hpre.kQ
    have kX := hpre.kX
    unfold NoWrap at b0 q0 x0
    unfold Apart at kB kQ kX
    have hob' := oB_nat hpre hge hlt
    have heb' := eB_nat hpre hge hlt
    have hg24 := g_add hpre.kLo (o := 24) (by decide)
    have hpreA : FieldAxpy.Pre d1 := by
      refine ⟨by rw [r91, rsi1], ?_, ?_, ?_, ?_, ?_, ?_, hpre.xMap.of_kept hkd, hpre.xNw, hpre.xAl, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [hn]; omega
      · show Mapped d1.dmem (reg d1 .rdi) (16 * FieldAxpy.n d1)
        rw [rdi1, hn]; exact (hpre.bMap.shift (o := 16 * (Wn m * i)) (n' := 16 * oL m i) (by omega)).of_kept hkd
      · show NoWrap (reg d1 .rdi) (16 * FieldAxpy.n d1)
        rw [rdi1, hn]; unfold NoWrap; rw [hob']; omega
      · show Mapped d1.dmem (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [r81, hn]; exact (hpre.qMap.shift (o := 16 * ix m i) (n' := 16 * oL m i) (by omega)).of_kept hkd
      · show NoWrap (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [r81, hn]; unfold NoWrap; rw [heb']; omega
      · show Apart (reg d1 .rdi) (16 * FieldAxpy.n d1) (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [rdi1, r81, hn]; have bQ := hpre.bQ; unfold Apart at bQ ⊢; rw [hob', heb']; omega
      · rw [rsp1, g_add hpre.kLo (by decide)]; omega
      · rw [hF]; exact (hmG.shift (o := 24) (n' := 72) (by decide)).of_kept hk1
      · rw [hF]; unfold NoWrap; rw [hg24]; omega
      · show Apart (reg d1 .rdi) (16 * FieldAxpy.n d1) (FieldAxpy.F d1) 72
        rw [rdi1, hn, hF]; unfold Apart; rw [hob', hg24]; omega
      · show Apart (reg d1 .r8) (16 * FieldAxpy.n d1) (FieldAxpy.F d1) 72
        rw [r81, hn, hF]; unfold Apart; rw [heb', hg24]; omega
      · rw [hF]; unfold Apart; rw [hg24]; omega
      · show Apart tableAddr 16 (reg d1 .rdi) (16 * FieldAxpy.n d1)
        rw [rdi1, hn]; have bX := hpre.bX; unfold Apart at bX ⊢; rw [hob']; omega
      · show Apart tableAddr 16 (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [r81, hn]; have xQ := hpre.xQ; unfold Apart at xQ ⊢; rw [heb']; omega
    exact call_leaf hpc1 hax hpreA fun st2 hpc2 hsp2 hQ => .done _ (tback hpre hH rdi1 r121 r151
      ((hm1.regs .r14 _ h14).trans hH.r14) ((hm1.regs .rbx _ hbx).trans hH.rbx) (hm1.regs .rbp _ hbp) rcx1 rdx1 r81
      rsp1 hm1.df hn hF hf1 hk1 st2 hpc2 hsp2 hQ)

theorem tk_of_eq {m : MachineData} {i j : Nat} {ax : Bool} {st st' : MachineState} (hd : st'.data.dmem = st.data.dmem)
    (hT : Tk m i j ax st) : Tk m i j ax st' :=
  ⟨hT.ge, hT.lt, hd ▸ hT.done, fun h => hd ▸ hT.rest h, hd ▸ hT.frame⟩

/-- **Back from `axpy`**: the first chunk's head (a task's chunk is never empty). -/
theorem a58 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A58 k m i st) : Eventually (stepX) (C61 k m i 0) st := by
  have hch := ch_le hpre hA.tk.ge hA.tk.lt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  obtain ⟨hwf, hm, hld⟩ := envF hpre hA.fix.kept hA.rsp 0
  ok_split wA_0 with h14 hsp0 hbx0 hbp0 hm0
  ok_split wA_1 with hcx1 hsp1 hk1 hm1
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval
      (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0) = b → b = false := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).regs .r15 = _ from hA.r15]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by show ¬(oL m i = 0); omega)
  refine walk_then hp wA hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exact absurd (hz _ hc.2.1) (by decide)
  · exact absurd (hz _ hc.2.1) (by decide)
  · have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    have hreg : ∀ q, wA.S1.reg q = some (.reg q) → st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q h => hm'.regs q _ h
    have hk := List.all_eq_true.mp hk1
    have kq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hreg q (beq_iff_eq.mp (hk q hq))
    refine ⟨hpc', by omega, (hm'.regs .rcx _ hcx1).trans rfl, ?_, ?_, (kq .r14 (by simp)).trans hA.r14,
      (kq .rbx (by simp)).trans hA.rbx, (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 96),
      fix_of_eq hd (kq .rbp (by simp)) hm'.df hA.fix, cst_of_eq hd hA.cst, ?_⟩
    · rw [kq .r12 (by simp), hA.r12, Nat.mul_zero, BitVec.add_zero]
    · rw [kq .r15 (by simp), hA.r15, Nat.mul_zero, Nat.sub_zero]
    · rw [Nat.mul_zero]; exact tk_of_eq hd hA.tk

end

end

end X86.Pilot.InduceBasisTask
