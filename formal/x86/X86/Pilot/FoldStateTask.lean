module

public import X86.Pilot.MulUnreduced
public import X86.Pilot.AccReduce
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.EndRun
public import X86.Code.F.New_call_f5c4ae36
public meta import X86.Code.F.New_call_f5c4ae36
public meta import X86.Sym

/-!
# Pilot: the pool task of `constraints::fold_state`, two calls per element

`fold_state` (`crates/stable_prover/lean_vm_core/src/constraints.rs`) folds the state's halves:
`parallel::chunks_mut(lows, chunk, |task, lows| for (lo, &hi) in lows.iter_mut().zip(&highs[task * chunk..]) { *lo +=
r * (*lo + hi) })`, over `F128x8` elements. The task runs tasks `s..e` (RSI, RDX) of the closure at RDI: `highs` (its
address and length at 0 and 8), `&chunk` at 16, `&r` at 24, the chunks' view (base, width, length at 32, 40, 48). Per
element it calls `F128x8::mul_unreduced` (`r` by the sum) and `Acc8::reduce`. The frame is aligned down to 32 bytes.
-/

namespace X86.Pilot.FoldStateTask

open X86.Sym X86.Code.F.New_call_f5c4ae36
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub)

@[expose] public section

def mulL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x813mul_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-- At the entry: the saves' area and the return address, 56 bytes from RSP - 48 (region 0). -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- After the prologue: the frame from 32 below RSP (region 0, 32-byte aligned), the closure (1), `chunk` (2). -/
def SP : SState := ((init [800, 56, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]).withAlias (.load 1 16 8) 2 0).withAlign 0 5
/-- A task's head, or its end: the frame. -/
def SH : SState := (init [800] [(.rsp, .ptr 0 32)]).withAlign 0 5
/-- An element's addresses: its `lo` at R13 + R15 - 96, its `hi` at R12 + R15 - 96. -/
def loA : Sym := .bin .add .W64 (.reg .r13) (.reg .r15)
def hiA : Sym := .bin .add .W64 (.reg .r12) (.reg .r15)
/-- An element's turn: the frame (0), its `lo` (1), its `hi` (2). -/
def SI : SState := ((((init [800, 128, 128] [(.rsp, .ptr 0 32), (.rdi, .ptr 0 512), (.rdx, .ptr 0 384)]).withAlias
  loA 1 96).withAlias hiA 2 96).withAlign 0 5).withAlign 1 5
/-- Between the calls. -/
def SM : SState := (init [800] [(.rsp, .ptr 0 32), (.r14, .ptr 0 512)]).withAlign 0 5
/-- After `reduce`: the frame (0), the element's `lo` (1). -/
def SB : SState := (((init [800, 128] [(.rsp, .ptr 0 32), (.r14, .ptr 0 512)]).withAlias loA 1 96).withAlign 0 5).withAlign
  1 5
/-- The exit: the saves' area, RBP 40 into it. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [46, 128] 10 SP
sym_walk wH := run code jumps [71, 115] 46 SH
sym_walk wI := run code jumps [] 71 SI
sym_walk wM := run code jumps [] 93 SM
sym_walk wB := run code jumps [71, 115] 96 SB
sym_walk wT := run code jumps [46, 128] 115 SH
sym_walk wX := run code jumps [] 128 SX

/-- RSP after the prologue, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 768)
/-- `min` as the binary writes it, two ways. -/
def mn (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b
def mn2 (a b : Sym) : Sym := .ite (.not (.cmp .ult .W64 a b)) b a
/-- The view's remainder and `highs`' remainder at task RSI. -/
def vS : Sym := .bin .sub .W64 (.load 0 56 8) (.bin .mul .W64 (.reg .rsi) (.reg .r8))
def hS : Sym := .bin .sub .W64 (.load 0 72 8) (.bin .mul .W64 (.reg .r14) (.reg .rsi))
/-- The element count, from the registers and from the frame. -/
def cntR : Sym := mn2 (mn (.reg .r8) (.reg .rbx)) (.reg .r10)
def cntF : Sym := mn2 (mn (.reg .r8) vS) hS
/-- The test `highs[task * chunk..]` panics on. -/
def hiC : SBool := .cmp .ult .W64 (.load 0 72 8) (.bin .mul .W64 (.reg .r14) (.reg .rsi))
/-- The count's zero test. -/
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 cntF cntF) (.lit 0)
/-- The inner loop's test, and the tasks'. -/
def jC : SBool := (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0)).not
def tC : SBool := (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 88 8) (.lit 1)) (.load 0 80 8)).not
/-- Frame offset of word `w` of the saved `lo`. -/
def svO (w : Nat) : Nat := 224 - 32 * (w / 4) + 8 * (w % 4)

def keptB : List Reg64 := [.rbp]

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) && wE.S0.reg .rdi == some (.reg .rdi) &&
    wE.S0.reg .rsi == some (.reg .rsi) && wE.S0.reg .rdx == some (.reg .rdx) &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wP_0 : (wP.S0.reg .rbp == some (.reg .rbp) &&
    writesWithin wP.S0 [(0, 80, 88)] && wP.S0.regions == [800, 56, 8]) = true := by decide +kernel

theorem wP_r : (wP.S1.reg .rsi == some (.reg .rsi) && wP.S1.reg .rdi == some (.ptr 0 512) && wP.S1.reg .rdx == some (.ptr 0 384) &&
    wP.S1.reg .rsp == some (.ptr 0 32) && wP.S1.reg .rbp == some (.reg .rbp) && wP.S1.reg .r8 == some (.load 1 40 8) &&
    wP.S1.reg .r10 == some (.bin .sub .W64 (.load 1 8 8) (.bin .mul .W64 (.load 2 0 8) (.reg .rsi))) &&
    wP.S1.reg .rbx == some (.bin .sub .W64 (.load 1 48 8) (.bin .mul .W64 (.load 1 40 8) (.reg .rsi))) &&
    wP.S1.reg .r11 == some (.load 1 24 8) &&
    wP.S1.reg .r12 == some (.bin .add .W64 (.lit 96) (.bin .add .W64 (.bin .shl .W64 (.bin .mul .W64 (.load 2 0 8)
      (.reg .rsi)) (.lit 7)) (.load 1 0 8))) &&
    wP.S1.reg .r13 == some (.bin .add .W64 (.lit 96) (.bin .add .W64 (.bin .shl .W64 (.bin .mul .W64 (.load 1 40 8)
      (.reg .rsi)) (.lit 7)) (.load 1 32 8))) &&
    wP.S1.reg .r14 == some (.load 2 0 8)) = true := by decide +kernel

theorem wP_m : (loadSym wP.S1.mem 0 32 8 == .bin .shl .W64 (.load 1 40 8) (.lit 7) &&
    loadSym wP.S1.mem 0 40 8 == .bin .shl .W64 (.load 2 0 8) (.lit 7) && loadSym wP.S1.mem 0 48 8 == .load 2 0 8 &&
    loadSym wP.S1.mem 0 56 8 == .load 1 48 8 && loadSym wP.S1.mem 0 64 8 == .load 1 40 8 &&
    loadSym wP.S1.mem 0 72 8 == .load 1 8 8 && loadSym wP.S1.mem 0 80 8 == .reg .rdx &&
    loadSym wP.S1.mem 0 112 8 == .load 1 24 8 &&
    writesWithin wP.S1 [(0, 32, 88), (0, 112, 120)] && wP.S1.regions == [800, 56, 8]) = true := by decide +kernel

/-- The registers a task's walks keep, and the frame. -/
def keepH (S : SState) : Bool :=
  [Reg64.rdi, .rdx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14].all (fun q => S.reg q == some (.reg q)) &&
    S.reg .rsp == some (.ptr 0 32) && S.regions == [800]

theorem wH_k1 : keepH wH.S1 = true := by decide +kernel
theorem wH_k2 : keepH wH.S2 = true := by decide +kernel
theorem wH_1 : (loadSym wH.S1.mem 0 88 8 == .reg .rsi && loadSym wH.S1.mem 0 96 8 == .reg .rbx &&
    loadSym wH.S1.mem 0 104 8 == .reg .r10 && writesWithin wH.S1 [(0, 88, 112)]) = true := by decide +kernel
theorem wH_2 : (wH.S2.reg .rbx == some cntR && wH.S2.reg .r15 == some (.lit 0) &&
    loadSym wH.S2.mem 0 88 8 == .reg .rsi && loadSym wH.S2.mem 0 96 8 == .reg .rbx &&
    loadSym wH.S2.mem 0 104 8 == .reg .r10 && loadSym wH.S2.mem 0 120 8 == .reg .r12 &&
    writesWithin wH.S2 [(0, 88, 112), (0, 120, 128)]) = true := by decide +kernel

theorem keepH_of {S : SState} (h : keepH S = true) :
    (∀ q ∈ [Reg64.rdi, .rdx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14], S.reg q = some (.reg q)) ∧
      S.reg .rsp = some (.ptr 0 32) ∧ S.regions = [800] := by
  simp only [keepH, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun q hq => beq_iff_eq.mp (List.all_eq_true.mp h.1.1 q hq), h.1.2, h.2⟩

theorem wI_ok : (wI.S0.reg .rdx == some (.ptr 0 384) &&
    wI.S0.reg .rsi == some (.reg .r11) && wI.S0.reg .rdi == some (.ptr 0 512) && wI.S0.reg .rsp == some (.ptr 0 24) &&
    wI.S0.reg .r12 == some (.ptr 0 384) && wI.S0.reg .r14 == some (.ptr 0 512) &&
    [Reg64.rbx, .rbp, .r13, .r15].all (fun q => wI.S0.reg q == some (.reg q)) &&
    (List.range 16).all (fun w => loadSym wI.S0.mem 0 (384 + 8 * w) 8 == .bin .xor .W64 (.load 1 (8 * w) 8) (.load 2 (8 * w) 8)) &&
    (List.range 16).all (fun w => loadSym wI.S0.mem 0 (svO w) 8 == .load 1 (8 * w) 8) &&
    writesWithin wI.S0 [(0, 24, 32), (0, 128, 256), (0, 384, 512)] && wI.S0.regions == [800, 128, 128]) = true := by
  decide +kernel

theorem wM_ok : (wM.S0.reg .rdi == some (.ptr 0 256) &&
    wM.S0.reg .rsi == some (.ptr 0 512) && wM.S0.reg .rsp == some (.ptr 0 24) &&
    wM.S0.reg .r14 == some (.ptr 0 512) && [Reg64.rbx, .rbp, .r12, .r13, .r15].all (fun q => wM.S0.reg q == some (.reg q)) &&
    writesWithin wM.S0 [(0, 24, 32)] && wM.S0.regions == [800]) = true := by decide +kernel

/-- Back from `reduce`: the element written, the next. -/
def backOk (S : SState) : Bool :=
  S.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && S.reg .rdx == some (.reg .r12) &&
    S.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 18446744073709551488)) && S.reg .r11 == some (.load 0 112 8) &&
    S.reg .r12 == some (.load 0 120 8) && S.reg .rdi == some (.ptr 0 512) && S.reg .rsp == some (.ptr 0 32) &&
    [Reg64.rsi, .rbp, .r8, .r10, .r13].all (fun q => S.reg q == some (.reg q)) &&
    (List.range 16).all (fun w => loadSym S.mem 1 (8 * w) 8 == .bin .xor .W64 (.load 0 (svO w) 8) (.load 0 (256 + 8 * w) 8)) &&
    writesWithin S [(1, 0, 128)] && S.regions == [800, 128]

theorem wB_ok : backOk wB.S0 = true := by decide +kernel

/-- The next task's registers. -/
def tailOk (S : SState) : Bool :=
  S.reg .rsi == some (.bin .add .W64 (.load 0 88 8) (.lit 1)) &&
    S.reg .rbx == some (.bin .sub .W64 (.load 0 96 8) (.load 0 64 8)) && S.reg .r8 == some (.load 0 64 8) &&
    S.reg .r10 == some (.bin .sub .W64 (.load 0 104 8) (.load 0 48 8)) &&
    S.reg .r12 == some (.bin .add .W64 (.load 0 40 8) (.reg .r12)) &&
    S.reg .r13 == some (.bin .add .W64 (.load 0 32 8) (.reg .r13)) && S.reg .r14 == some (.load 0 48 8) &&
    [Reg64.rdi, .rdx, .rbp, .r11].all (fun q => S.reg q == some (.reg q)) && S.reg .rsp == some (.ptr 0 32) &&
    S.mem == []

theorem wT_ok : tailOk wT.S0 = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) &&
    [0, 1, 2, 3, 4, 5].all (fun i => wX.S0.reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) ==
      some (.load 0 (8 * i) 8)) && wX.S0.mem == []) = true := by decide +kernel

/-! ## The model -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- `highs`' address and length, `&chunk`, `chunk`, `&r`, the view's base, width and length. -/
def hiP (m : MachineData) : BitVec 64 := word m.dmem (clOf m)
def Hw (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def cpOf (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 16)
def Cw (m : MachineData) : BitVec 64 := word m.dmem (cpOf m)
def rP (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 24)
def loP (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 32)
def Ww (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 40)
def Lw (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 48)
def Hn (m : MachineData) : Nat := (Hw m).toNat
def Cn (m : MachineData) : Nat := (Cw m).toNat
def Wn (m : MachineData) : Nat := (Ww m).toNat
def Ln (m : MachineData) : Nat := (Lw m).toNat

/-- Task `i`'s element count: its chunk's length, and what `highs[i * chunk..]` holds. -/
def cnt (m : MachineData) (i : Nat) : Nat := min (min (Wn m) (Ln m - Wn m * i)) (Hn m - Cn m * i)
/-- `lows[x]`, `highs[x]`, `r`: word `w` (element `w / 2`'s coefficient `w % 2`). -/
def loE (m : MachineData) (x : Nat) : BitVec 64 := loP m + BitVec.ofNat 64 (128 * x)
def hiE (m : MachineData) (x : Nat) : BitVec 64 := hiP m + BitVec.ofNat 64 (128 * x)
def loW (m : MachineData) (x w : Nat) : BitVec 64 := word m.dmem (loE m x + BitVec.ofNat 64 (8 * w))
def hiW (m : MachineData) (x w : Nat) : BitVec 64 := word m.dmem (hiE m x + BitVec.ofNat 64 (8 * w))
def rW (m : MachineData) (w : Nat) : BitVec 64 := word m.dmem (rP m + BitVec.ofNat 64 (8 * w))
/-- `lo + hi` of task `i`'s element `j`. -/
def sW (m : MachineData) (i j w : Nat) : BitVec 64 := loW m (Wn m * i + j) w ^^^ hiW m (Cn m * i + j) w
/-- `lo + r * (lo + hi)`: its word `w`. -/
def newW (m : MachineData) (i j w : Nat) : BitVec 64 :=
  loW m (Wn m * i + j) w ^^^ mulE (rW m (2 * (w / 2))) (rW m (2 * (w / 2) + 1)) (sW m i j (2 * (w / 2)))
    (sW m i j (2 * (w / 2) + 1)) (w % 2)

/-- The elements of `lows` the tasks `s..e` own: from `chunk * s` to `min (chunk * e) len`. -/
def lo0 (m : MachineData) : Nat := Wn m * sOf m
def lo1 (m : MachineData) : Nat := min (Wn m * eOf m) (Ln m)

/-- The saves' area, the frame (32 below the aligned RSP), the stack the task may use. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 800
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 880
/-- A task's element bases, as the binary keeps them (96 past the element). -/
def loB (m : MachineData) (i : Nat) : BitVec 64 := loP m + BitVec.ofNat 64 (128 * (Wn m * i) + 96)
def hiB (m : MachineData) (i : Nat) : BitVec 64 := hiP m + BitVec.ofNat 64 (128 * (Cn m * i) + 96)

/-- Elements `x` done, as `fold_state` leaves them. -/
def Prog (m : MachineData) (d : DataMem) (i j : Nat) : Prop :=
  ∀ i', sOf m ≤ i' → i' ≤ i → ∀ j', (if i' < i then j' < cnt m i' else j' < j) → ∀ w < 16,
    word d (loE m (Wn m * i' + j') + BitVec.ofNat 64 (8 * w)) = newW m i' j' w

section
variable [XHostV]

/-- The precondition: the tasks' chunks start within the view and `highs` (else the Rust panics); the stack, the
closure, `chunk`, `lows`, `highs`, `r` and `reduce`'s table data memory, apart, not wrapping; `lows` and `r` 32-byte
aligned (`VMOVAPS`, `mul_unreduced`). -/
structure Pre (m : MachineData) : Prop where
  vB : ∀ i, sOf m ≤ i → i < eOf m → Wn m * i ≤ Ln m
  hB : ∀ i, sOf m ≤ i → i < eOf m → Cn m * i ≤ Hn m
  kLo : 880 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 888
  kNw : NoWrap (T m) 888
  cMap : Mapped m.dmem (clOf m) 56
  cNw : NoWrap (clOf m) 56
  pMap : Mapped m.dmem (cpOf m) 8
  pNw : NoWrap (cpOf m) 8
  lMap : Mapped m.dmem (loP m) (128 * Ln m)
  lNw : NoWrap (loP m) (128 * Ln m)
  hMap : Mapped m.dmem (hiP m) (128 * Hn m)
  hNw : NoWrap (hiP m) (128 * Hn m)
  rMap : Mapped m.dmem (rP m) 128
  rNw : NoWrap (rP m) 128
  lAl : (loP m).toNat % 32 = 0
  rAl : (rP m).toNat % 32 = 0
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  t0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  cK : Apart (clOf m) 56 (T m) 888
  pK : Apart (cpOf m) 8 (T m) 888
  cP : Apart (clOf m) 56 (cpOf m) 8
  lK : Apart (loP m) (128 * Ln m) (T m) 888
  hK : Apart (hiP m) (128 * Hn m) (T m) 888
  rK : Apart (rP m) 128 (T m) 888
  tK : Apart AccReduce.T 16 (T m) 888
  lH : Apart (loP m) (128 * Ln m) (hiP m) (128 * Hn m)
  lR : Apart (loP m) (128 * Ln m) (rP m) 128
  lT : Apart (loP m) (128 * Ln m) AccReduce.T 16

/-- **The precondition on the tasks' own elements**: as `Pre`, but of `lows` only the elements `lo0 .. lo1` the tasks
own are data memory and apart from the stack (a worker's view maps no other range's). -/
structure PreR (m : MachineData) : Prop where
  vB : ∀ i, sOf m ≤ i → i < eOf m → Wn m * i ≤ Ln m
  hB : ∀ i, sOf m ≤ i → i < eOf m → Cn m * i ≤ Hn m
  kLo : 880 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 888
  kNw : NoWrap (T m) 888
  cMap : Mapped m.dmem (clOf m) 56
  cNw : NoWrap (clOf m) 56
  pMap : Mapped m.dmem (cpOf m) 8
  pNw : NoWrap (cpOf m) 8
  lMap : Mapped m.dmem (loE m (lo0 m)) (128 * (lo1 m - lo0 m))
  lNw : NoWrap (loP m) (128 * Ln m)
  hMap : Mapped m.dmem (hiP m) (128 * Hn m)
  hNw : NoWrap (hiP m) (128 * Hn m)
  rMap : Mapped m.dmem (rP m) 128
  rNw : NoWrap (rP m) 128
  lAl : (loP m).toNat % 32 = 0
  rAl : (rP m).toNat % 32 = 0
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  t0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  cK : Apart (clOf m) 56 (T m) 888
  pK : Apart (cpOf m) 8 (T m) 888
  cP : Apart (clOf m) 56 (cpOf m) 8
  lK : (loP m).toNat + 128 * lo1 m ≤ (T m).toNat ∨ (T m).toNat + 888 ≤ (loP m).toNat + 128 * lo0 m
  hK : Apart (hiP m) (128 * Hn m) (T m) 888
  rK : Apart (rP m) 128 (T m) 888
  tK : Apart AccReduce.T 16 (T m) 888
  lH : Apart (loP m) (128 * Ln m) (hiP m) (128 * Hn m)
  lR : Apart (loP m) (128 * Ln m) (rP m) 128
  lT : Apart (loP m) (128 * Ln m) AccReduce.T 16

/-- The postcondition on the tasks' own elements: as `Post`, nothing of `lows` written but elements
`lo0 .. lo1`. -/
def PostR (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → ∀ j < cnt m i, ∀ w < 16,
    word m'.dmem (loE m (Wn m * i + j) + BitVec.ofNat 64 (8 * w)) = newW m i j w) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (loE m (lo0 m)) (128 * (lo1 m - lo0 m)) p ∨ InRange (T m) 880 p) ∧
      Saved m m'

/-- The postcondition: each task's elements `lo + r * (lo + hi)`; nothing written but `lows` and the stack below the
return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → ∀ j < cnt m i, ∀ w < 16,
    word m'.dmem (loE m (Wn m * i + j) + BitVec.ofNat 64 (8 * w)) = newW m i j w) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (loP m) (128 * Ln m) p ∨ InRange (T m) 880 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostR m st.data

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
  c32 : word st.data.dmem (G m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (128 * Wn m)
  c40 : word st.data.dmem (G m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (128 * Cn m)
  c48 : word st.data.dmem (G m + BitVec.ofNat 64 48) = Cw m
  c56 : word st.data.dmem (G m + BitVec.ofNat 64 56) = Lw m
  c64 : word st.data.dmem (G m + BitVec.ofNat 64 64) = Ww m
  c72 : word st.data.dmem (G m + BitVec.ofNat 64 72) = Hw m
  c80 : word st.data.dmem (G m + BitVec.ofNat 64 80) = m.regs.get64 .rdx
  c112 : word st.data.dmem (G m + BitVec.ofNat 64 112) = rP m

/-- The task's words in the frame: its index, the view's and `highs`' remainders. -/
structure TF (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  w88 : word st.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 i
  w96 : word st.data.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (Ln m - Wn m * i)
  w104 : word st.data.dmem (G m + BitVec.ofNat 64 104) = BitVec.ofNat 64 (Hn m - Cn m * i)

/-- Written so far: `lows` from element `lo0` below element `x`, and the stack. -/
def Fr (m : MachineData) (x : Nat) (p : BitVec 64) : Prop :=
  ((loP m).toNat + 128 * lo0 m ≤ p.toNat ∧ p.toNat < (loP m).toNat + 128 * x) ∨
    ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 880)

/-- At task `i`'s head. -/
structure OH (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  ge : sOf m ≤ i
  lt : i < eOf m
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 512
  rdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 384
  r8 : st.data.regs.get64 .r8 = Ww m
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (Hn m - Cn m * i)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (Ln m - Wn m * i)
  r11 : st.data.regs.get64 .r11 = rP m
  r12 : st.data.regs.get64 .r12 = hiB m i
  r13 : st.data.regs.get64 .r13 = loB m i
  r14 : st.data.regs.get64 .r14 = Cw m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  cst : Cst m st
  frame : SameOutside m.dmem st.data.dmem (Fr m (Wn m * i))
  done : Prog m st.data.dmem i 0

/-- At task `i`'s element `j`. -/
structure IH (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 71)
  ge : sOf m ≤ i
  lt : i < eOf m
  jl : j < cnt m i
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 512
  rdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 384
  r11 : st.data.regs.get64 .r11 = rP m
  r12 : st.data.regs.get64 .r12 = hiB m i
  r13 : st.data.regs.get64 .r13 = loB m i
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (128 * j)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (cnt m i - j)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  cst : Cst m st
  tf : TF m i st
  w120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = hiB m i
  frame : SameOutside m.dmem st.data.dmem (Fr m (Wn m * i + j))
  done : Prog m st.data.dmem i j

/-- Back from `mul_unreduced`: the saved `lo`, the product. -/
structure AtM (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 93)
  ge : sOf m ≤ i
  lt : i < eOf m
  jl : j < cnt m i
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 384
  r13 : st.data.regs.get64 .r13 = loB m i
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 512
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (128 * j)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (cnt m i - j)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  cst : Cst m st
  tf : TF m i st
  w120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = hiB m i
  frame : SameOutside m.dmem st.data.dmem (Fr m (Wn m * i + j))
  done : Prog m st.data.dmem i j
  sv : ∀ w < 16, word st.data.dmem (G m + BitVec.ofNat 64 (svO w)) = loW m (Wn m * i + j) w
  pr : ∀ e < 8, ∀ c < 2, ∀ q < 2, word st.data.dmem (G m + BitVec.ofNat 64 (512 + X86.Pilot.EndRun.offE e c q)) =
    (MulUnreduced.kar c (rW m (2 * e)) (rW m (2 * e + 1)) (sW m i j (2 * e)) (sW m i j (2 * e + 1))).extractLsb' (64 * q) 64

/-- Back from `reduce`: the saved `lo`, the reduced product. -/
structure AtR (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 96)
  ge : sOf m ≤ i
  lt : i < eOf m
  jl : j < cnt m i
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 384
  r13 : st.data.regs.get64 .r13 = loB m i
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 512
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (128 * j)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (cnt m i - j)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  cst : Cst m st
  tf : TF m i st
  w120 : word st.data.dmem (G m + BitVec.ofNat 64 120) = hiB m i
  frame : SameOutside m.dmem st.data.dmem (Fr m (Wn m * i + j))
  done : Prog m st.data.dmem i j
  sv : ∀ w < 16, word st.data.dmem (G m + BitVec.ofNat 64 (svO w)) = loW m (Wn m * i + j) w
  rd : ∀ w < 16, word st.data.dmem (G m + BitVec.ofNat 64 (256 + 8 * w)) =
    mulE (rW m (2 * (w / 2))) (rW m (2 * (w / 2) + 1)) (sW m i j (2 * (w / 2))) (sW m i j (2 * (w / 2) + 1)) (w % 2)

/-- Past task `i`'s elements. -/
structure TE (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 115)
  ge : sOf m ≤ i
  lt : i < eOf m
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 512
  rdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 384
  r11 : st.data.regs.get64 .r11 = rP m
  r12 : st.data.regs.get64 .r12 = hiB m i
  r13 : st.data.regs.get64 .r13 = loB m i
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  fix : Fix m st
  cst : Cst m st
  tf : TF m i st
  frame : SameOutside m.dmem st.data.dmem (Fr m (Wn m * i + cnt m i))
  done : Prog m st.data.dmem i (cnt m i)

/-- Past the last task. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 128)
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem
    (fun p => InRange (loE m (lo0 m)) (128 * (lo1 m - lo0 m)) p ∨ InRange (T m) 880 p)
  done : ∀ i, sOf m ≤ i → i < eOf m → ∀ j < cnt m i, ∀ w < 16,
    word st.data.dmem (loE m (Wn m * i + j) + BitVec.ofNat 64 (8 * w)) = newW m i j w

end

/-! ## Geometry -/

theorem geo {m : MachineData} (hpre : (rspOf m).toNat ≥ 880) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 800 ∧
      (T m).toNat = (rspOf m).toNat - 880 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem g_add {m : MachineData} (h : (rspOf m).toNat ≥ 880) {o : Nat} (ho : o ≤ 800) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨hsa, hg, ht⟩ := geo h
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by omega)]

theorem shl7 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-- A word outside a frame keeps its value. -/
theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hX : ∀ p, X p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) : word d' a = word d a :=
  hf.word fun i hi h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- A walk's writes in region `r`, as intervals. -/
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

theorem fr_mono {m : MachineData} {x x' : Nat} (h : x ≤ x') {p : BitVec 64} (hp : Fr m x p) : Fr m x' p := by
  rcases hp with hp | hp
  · exact .inl ⟨hp.1, by omega⟩
  · exact .inr hp

/-- `min`, as the binary writes it. -/
theorem minA (x y : BitVec 64) : (if x.ult y = true then x else y) = BitVec.ofNat 64 (min x.toNat y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.ult, decide_eq_true_eq]
  split <;> rename_i h <;> rw [Nat.mod_eq_of_lt (by have := x.isLt; have := y.isLt; omega)] <;> omega

theorem minB (x y : BitVec 64) : (if (!x.ult y) = true then y else x) = BitVec.ofNat 64 (min x.toNat y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  split <;> rename_i h <;> rw [Nat.mod_eq_of_lt (by have := x.isLt; have := y.isLt; omega)] <;> omega

/-- `x - y` without borrow. -/
theorem subN {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section
variable [XHostV]

/-- The places of the frame, the saves and the stack. -/
theorem gp {m : MachineData} (hpre : PreR m) :
    (G m).toNat % 32 = 0 ∧ (T m).toNat ≤ (G m).toNat ∧ (G m).toNat + 800 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T m).toNat + 880 = (rspOf m).toNat ∧ (T m).toNat + 888 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem mapG {m : MachineData} (hpre : PreR m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 800 ∧ NoWrap (G m) 800 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

theorem lo_nat {m : MachineData} (hpre : PreR m) {x o : Nat} (hx : x < Ln m) (ho : o < 128) :
    (loE m x + BitVec.ofNat 64 o).toNat = (loP m).toNat + 128 * x + o := by
  have h := hpre.lNw
  unfold NoWrap at h
  unfold loE
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

theorem hi_nat {m : MachineData} (hpre : PreR m) {x o : Nat} (hx : x < Hn m) (ho : o < 128) :
    (hiE m x + BitVec.ofNat 64 o).toNat = (hiP m).toNat + 128 * x + o := by
  have h := hpre.hNw
  unfold NoWrap at h
  unfold hiE
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

/-- The owned elements' first address. -/
theorem lo0_nat {m : MachineData} (hpre : PreR m) (h : lo0 m < Ln m) :
    (loE m (lo0 m)).toNat = (loP m).toNat + 128 * lo0 m := by
  have l0 := hpre.lNw
  unfold NoWrap at l0
  unfold loE
  rw [toNat_add_ofNat _ _ (by omega)]

theorem lo_nw {m : MachineData} (hpre : PreR m) : NoWrap (loE m (lo0 m)) (128 * (lo1 m - lo0 m)) := by
  unfold NoWrap
  by_cases h : lo0 m < Ln m
  · have l0 := hpre.lNw
    unfold NoWrap at l0
    have : lo1 m ≤ Ln m := Nat.min_le_right _ _
    rw [lo0_nat hpre h]
    omega
  · have : lo1 m ≤ Ln m := Nat.min_le_right _ _
    rw [show lo1 m - lo0 m = 0 by omega]
    have := (loE m (lo0 m)).isLt
    omega

/-- A frame word keeps its value outside a write. -/
theorem keepG {m : MachineData} (hpre : PreR m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 800)
    (hX : ∀ p, X p → p.toNat < (G m).toNat + o ∨ (G m).toNat + o + 8 ≤ p.toNat) :
    word d' (G m + BitVec.ofNat 64 o) = word d (G m + BitVec.ofNat 64 o) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hg := g_add hpre.kLo (o := o) (by omega)
  exact keepW hf (by omega) fun p hp => by rw [hg]; exact hX p hp

/-- `lows`' bytes. -/
def LA (m : MachineData) (p : BitVec 64) : Prop :=
  (loP m).toNat + 128 * lo0 m ≤ p.toNat ∧ p.toNat < (loP m).toNat + 128 * lo1 m

theorem fix_keep {m : MachineData} (hpre : PreR m) {st st' : MachineState} (hF : Fix m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∨ LA m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have lK := hpre.lK
  have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]
      rcases hX p hp with h | h <;> unfold LA at * <;> omega
  exact ⟨hrbp.trans hF.rbp, fun i hi => (hw _ (by omega)).trans (hF.sv i hi), (hw 48 (by decide)).trans hF.ret,
    hdf.trans hF.df, hF.kept.trans hk⟩

/-- What the frame's constants avoid. -/
def AvC (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨ ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 112) ∨
    ((G m).toNat + 120 ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∨ LA m p ∨
    ((T m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat)

theorem cst_keep {m : MachineData} (hpre : PreR m) {st st' : MachineState} (hC : Cst m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → AvC m p) : Cst m st' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have lK := hpre.lK
  have hw : ∀ o, 32 ≤ o → o + 8 ≤ 120 → (o + 8 ≤ 88 ∨ 112 ≤ o) →
      word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1' h2' h3' => keepG hpre hf (by omega) fun p hp => by
      have := hX p hp
      unfold AvC LA at this
      omega
  exact ⟨(hw 32 (by decide) (by decide) (by decide)).trans hC.c32, (hw 40 (by decide) (by decide) (by decide)).trans hC.c40,
    (hw 48 (by decide) (by decide) (by decide)).trans hC.c48, (hw 56 (by decide) (by decide) (by decide)).trans hC.c56,
    (hw 64 (by decide) (by decide) (by decide)).trans hC.c64, (hw 72 (by decide) (by decide) (by decide)).trans hC.c72,
    (hw 80 (by decide) (by decide) (by decide)).trans hC.c80, (hw 112 (by decide) (by decide) (by decide)).trans hC.c112⟩

/-- What the task's words avoid. -/
def AvT (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨ ((G m).toNat + 128 ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∨
    LA m p ∨ ((T m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat)

theorem tf_keep {m : MachineData} (hpre : PreR m) {i : Nat} {st st' : MachineState} (hT : TF m i st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → AvT m p) : TF m i st' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have lK := hpre.lK
  have hw : ∀ o, 88 ≤ o → o + 8 ≤ 128 →
      word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1' h2' => keepG hpre hf (by omega) fun p hp => by
      have := hX p hp
      unfold AvT LA at this
      omega
  exact ⟨(hw 88 (by decide) (by decide)).trans hT.w88, (hw 96 (by decide) (by decide)).trans hT.w96,
    (hw 104 (by decide) (by decide)).trans hT.w104⟩

theorem w120_keep {m : MachineData} (hpre : PreR m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → AvT m p) : word d' (G m + BitVec.ofNat 64 120) = word d (G m + BitVec.ofNat 64 120) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have lK := hpre.lK
  exact keepG hpre hf (by decide) fun p hp => by
    have := hX p hp
    unfold AvT LA at this
    omega

omit [XHostV] in
/-- An element done before task `i`'s element `j` lies below it. -/
theorem done_lt {m : MachineData} {i j i' j' : Nat} (hi : i' ≤ i) (hj : if i' < i then j' < cnt m i' else j' < j) :
    Wn m * i' + j' < Wn m * i + j := by
  split at hj
  · have h1 := Nat.mul_le_mul_left (Wn m) (show i' + 1 ≤ i by omega)
    rw [Nat.mul_succ] at h1
    have : cnt m i' ≤ Wn m := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    omega
  · obtain rfl : i' = i := by omega
    omega

theorem cnt_le {m : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    Wn m * i + cnt m i ≤ Ln m ∧ Cn m * i + cnt m i ≤ Hn m ∧ cnt m i ≤ Wn m := by
  have := hpre.vB i h1 h2
  have := hpre.hB i h1 h2
  unfold cnt
  refine ⟨?_, ?_, Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)⟩ <;> omega

/-- Task `i`'s elements lie among the owned ones. -/
theorem cnt_range {m : MachineData} (hpre : PreR m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    lo0 m ≤ Wn m * i ∧ Wn m * i + cnt m i ≤ lo1 m := by
  have hv := hpre.vB i h1 h2
  have hc : cnt m i ≤ Wn m := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  have hc2 : cnt m i ≤ Ln m - Wn m * i := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have e1 := Nat.mul_le_mul_left (Wn m) h1
  have e2 := Nat.mul_le_mul_left (Wn m) (show i + 1 ≤ eOf m by omega)
  rw [Nat.mul_succ] at e2
  unfold lo0 lo1
  omega

/-- Done elements keep their values through a write that misses them. -/
theorem prog_keep {m : MachineData} (hpre : PreR m) {i j : Nat} (hx : Wn m * i + j ≤ Ln m)
    {d d' : DataMem} (hP : Prog m d i j) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → ¬((loP m).toNat + 128 * lo0 m ≤ p.toNat ∧ p.toNat < (loP m).toNat + 128 * (Wn m * i + j))) :
    Prog m d' i j := by
  intro i' h1 h2 j' hj w hw
  have hlt := done_lt h2 hj
  have hs0 : lo0 m ≤ Wn m * i' := Nat.mul_le_mul_left _ h1
  have e := lo_nat hpre (x := Wn m * i' + j') (o := 8 * w) (by omega) (by omega)
  have l0 := hpre.lNw
  unfold NoWrap at l0
  rw [keepW hf (by rw [e]; omega) fun p hp => by have := hX p hp; rw [e]; omega]
  exact hP i' h1 h2 j' hj w hw

omit [XHostV] in
theorem prog_next {m : MachineData} {i : Nat} {d : DataMem} (hP : Prog m d i (cnt m i)) : Prog m d (i + 1) 0 := by
  intro i' h1 h2 j' hj w hw
  split at hj
  · refine hP i' h1 (by omega) j' ?_ w hw
    split
    · exact hj
    · rename_i h h'; obtain rfl : i' = i := by omega
      exact hj
  · exact absurd hj (Nat.not_lt_zero _)

/-- **Past the last task**: the pops and the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) (st : MachineState) (hX : EX k m st) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  have hok := wX_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsp, hsv⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, ⟨fun i h1' h2' j hj w hw => hd ▸ hX.done i h1' h2' j hj w hw, hd ▸ hX.frame, fun q hq => ?_,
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

end

theorem ofN_eq {n : Nat} (hn : n < 2 ^ 64) (x : BitVec 64) : BitVec.ofNat 64 n = x ↔ n = x.toNat :=
  ⟨fun h => by rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn], fun h => by rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [XHostV]

omit [XHostV] in
theorem cst_of_eq {m : MachineData} {st st' : MachineState} (hd : st'.data.dmem = st.data.dmem) (hC : Cst m st) :
    Cst m st' := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := hC
  exact ⟨hd ▸ a, hd ▸ b, hd ▸ c, hd ▸ d, hd ▸ e, hd ▸ f, hd ▸ g, hd ▸ h⟩

omit [XHostV] in
theorem fix_of_eq {m : MachineData} {st st' : MachineState} (hd : st'.data.dmem = st.data.dmem)
    (hb : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df) (hF : Fix m st) :
    Fix m st' :=
  ⟨hb.trans hF.rbp, fun i hi => hd ▸ hF.sv i hi, hd ▸ hF.ret, hdf.trans hF.df, hd ▸ hF.kept⟩

/-- The frame's environment and its match, at a point with RSP 32 into the frame. -/
theorem envG {m : MachineData} (hpre : PreR m) {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 32) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) ret).WF ∧ Match (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) ret) SH st.data ∧
      ∀ o, o + 8 ≤ 800 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) ret) =
        word st.data.dmem (G m + BitVec.ofNat 64 o) := by
  obtain ⟨hga, _, _, _, _, _⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  refine ⟨Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _), ?_, fun o ho => load_eq (r := 0) rfl hmG ho⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) ret) (init [800] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 800) rfl]; omega)

/-- **A task's end**: the next task's head, or past the last. -/
theorem tail {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {i : Nat} (st : MachineState)
    (hT : TE k m i st) : Eventually (stepX) (fun st' => OH k m (i + 1) st' ∨ EX k m st') st := by
  obtain ⟨hga, h1, h2, h3, h4, h5⟩ := gp hpre
  have hi1 := hT.ge
  have hi2 := hT.lt
  obtain ⟨hwf, hm, hld⟩ := envG hpre hT.fix.kept hT.rsp 0
  have hok := wT_ok
  unfold tailOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsi, hbx⟩, h8⟩, h10⟩, h12⟩, h13⟩, h14⟩, hkl⟩, hsp⟩, hmem⟩ := hok
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcl := cnt_le hpre hi1 hi2
  have hcond : ∀ b : Bool, tC.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = b → (b = true ↔ i + 1 ≠ eOf m) := by
    intro b hb
    have e1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 ((Sym.load 0 88 8).eval (Env.ofMachine st.data [(G m, 800)]
        (fun _ => 0) 0)) (BitVec.ofNat 64 1)) ((Sym.load 0 80 8).eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0)))) =
        b := hb
    rw [hld 88 (by decide), hld 80 (by decide), hT.tf.w88, hT.cst.c80] at e1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add] at e1
    rw [← e1, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofN_eq (by omega)]
    rfl
  refine walk_then hp wT hwf (by walk_ret) hT.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  all_goals have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  all_goals have hk : ∀ q ∈ [Reg64.rdi, .rdx, .rbp, .r11], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkl q hq))
  all_goals have hfx := fix_of_eq hd (hk .rbp (by simp)) hm'.df hT.fix
  · have hn : i + 1 < eOf m := by have := (hcond _ hc.1).mp rfl; omega
    have hv := hpre.vB (i + 1) (by omega) hn
    have hh := hpre.hB (i + 1) (by omega) hn
    rw [Nat.mul_succ] at hv hh
    refine ⟨hpc', by omega, hn, ?_, (hk .rdi (by simp)).trans hT.rdi, (hk .rdx (by simp)).trans hT.rdx,
      (hm'.regs .r8 _ h8).trans ((hld 64 (by decide)).trans hT.cst.c64), ?_, ?_,
      (hk .r11 (by simp)).trans hT.r11, ?_, ?_, (hm'.regs .r14 _ h14).trans ((hld 48 (by decide)).trans hT.cst.c48),
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32), hfx, cst_of_eq hd hT.cst, ?_, ?_⟩
    · rw [hm'.regs .rsi _ hsi]
      show BinOp.apply .add .W64 ((Sym.load 0 88 8).eval _) (BitVec.ofNat 64 1) = _
      rw [hld 88 (by decide), hT.tf.w88]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hm'.regs .r10 _ h10]
      show BinOp.apply .sub .W64 ((Sym.load 0 104 8).eval _) ((Sym.load 0 48 8).eval _) = _
      rw [hld 104 (by decide), hld 48 (by decide), hT.tf.w104, hT.cst.c48]
      simp only [BinOp.apply, low_W64, ext_W64]
      have hH : Hn m < 2 ^ 64 := (Hw m).isLt
      rw [toN (Cw m), show (Cw m).toNat = Cn m from rfl, subN (by omega) (by omega), Nat.mul_succ]
      congr 1
      omega
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .sub .W64 ((Sym.load 0 96 8).eval _) ((Sym.load 0 64 8).eval _) = _
      rw [hld 96 (by decide), hld 64 (by decide), hT.tf.w96, hT.cst.c64]
      simp only [BinOp.apply, low_W64, ext_W64]
      have hL : Ln m < 2 ^ 64 := (Lw m).isLt
      rw [toN (Ww m), show (Ww m).toNat = Wn m from rfl, subN (by omega) (by omega), Nat.mul_succ]
      congr 1
      omega
    · rw [hm'.regs .r12 _ h12]
      show BinOp.apply .add .W64 ((Sym.load 0 40 8).eval _) (st.data.regs.get64 .r12) = _
      rw [hld 40 (by decide), hT.cst.c40, hT.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold hiB
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 128 * (Cn m * i) + 96 + 128 * Cn m = 128 * (Cn m * (i + 1)) + 96 by rw [Nat.mul_succ]; omega]
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 ((Sym.load 0 32 8).eval _) (st.data.regs.get64 .r13) = _
      rw [hld 32 (by decide), hT.cst.c32, hT.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold loB
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 128 * (Wn m * i) + 96 + 128 * Wn m = 128 * (Wn m * (i + 1)) + 96 by rw [Nat.mul_succ]; omega]
    · rw [hd]
      exact hT.frame.mono fun p hp => fr_mono (by rw [Nat.mul_succ]; omega) hp
    · rw [hd]
      exact prog_next hT.done
  · have hn : i + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have l0 := hpre.lNw
    unfold NoWrap at l0
    refine ⟨hpc', hfx, ?_, fun i' g1 g2 j' hj w hw => ?_⟩
    · rw [hd]
      refine hT.frame.mono fun p hp => ?_
      rcases hp with h | h
      · obtain ⟨c0, c1⟩ := cnt_range hpre hT.ge hT.lt
        have hL : lo1 m ≤ Ln m := Nat.min_le_right _ _
        exact .inl ((inRange_iff (lo_nw hpre)).mpr (by rw [lo0_nat hpre (by omega)]; omega))
      · exact .inr ((inRange_iff (show NoWrap (T m) 880 by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)
    · rw [hd]
      refine hT.done i' g1 (by omega) j' ?_ w hw
      split
      · exact hj
      · rename_i h; obtain rfl : i' = i := by omega
        exact hj

end

/-- `x - b` without borrow, as the binary computes it. -/
theorem subW (x : BitVec 64) {b : Nat} (hb : b ≤ x.toNat) :
    BinOp.apply .sub .W64 x (BitVec.ofNat 64 b) = BitVec.ofNat 64 (x.toNat - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] at this ⊢
  omega

theorem lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section
variable [XHostV]

/-- A task's count and its tests, from the registers and the frame at its head. -/
theorem head_vals {k : Nat} {m : MachineData} (hpre : PreR m) {i : Nat} {st : MachineState} (hH : OH k m i st) :
    cntF.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = BitVec.ofNat 64 (cnt m i) ∧
      cntR.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = BitVec.ofNat 64 (cnt m i) ∧
      hiC.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = false := by
  have hi1 := hH.ge
  have hi2 := hH.lt
  obtain ⟨_, _, hld⟩ := envG hpre hH.fix.kept hH.rsp 0
  have hv := hpre.vB i hi1 hi2
  have hh := hpre.hB i hi1 hi2
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hL : Ln m < 2 ^ 64 := (Lw m).isLt
  have hHn : Hn m < 2 ^ 64 := (Hw m).isLt
  have hWn : Wn m < 2 ^ 64 := (Ww m).isLt
  have mC : BinOp.apply .mul .W64 (Cw m) (BitVec.ofNat 64 i) = BitVec.ofNat 64 (Cn m * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    rfl
  have mW : BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (Ww m) = BitVec.ofNat 64 (Wn m * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mul_comm]
    rfl
  have e56 := (hld 56 (by decide)).trans hH.cst.c56
  have e72 := (hld 72 (by decide)).trans hH.cst.c72
  have hcl := cnt_le hpre hi1 hi2
  have hc : cnt m i < 2 ^ 64 := by omega
  have key : ∀ a b c : BitVec 64, a = Ww m → b = BitVec.ofNat 64 (Ln m - Wn m * i) → c = BitVec.ofNat 64 (Hn m - Cn m * i) →
      (if (!((if a.ult b = true then a else b).ult c)) = true then c else (if a.ult b = true then a else b)) =
        BitVec.ofNat 64 (cnt m i) := by
    rintro a b c rfl rfl rfl
    rw [minA, minB, lt64 (by omega), lt64 (by omega), lt64 (by omega)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [cntF, mn, mn2, vS, hS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    exact key _ _ _ hH.r8 (by rw [show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).load 0 56 8 = _ from e56,
      show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).regs .rsi = _ from hH.rsi,
      show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).regs .r8 = _ from hH.r8, mW, subW _ hv]; rfl)
      (by rw [show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).load 0 72 8 = _ from e72,
      show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).regs .rsi = _ from hH.rsi,
      show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).regs .r14 = _ from hH.r14, mC, subW _ hh]; rfl)
  · simp only [cntR, mn, mn2, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    exact key _ _ _ hH.r8 hH.rbx hH.r10
  · simp only [hiC, Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
    rw [show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).load 0 72 8 = _ from e72,
      show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).regs .rsi = _ from hH.rsi,
      show (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0).regs .r14 = _ from hH.r14, mC, lt64 (by omega)]
    simp only [decide_eq_false_iff_not, Nat.not_lt]
    exact hh

omit [XHostV] in
/-- Frame writes between `lo` and `hi`. -/
theorem inLim {m : MachineData} {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun q => decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)) = true) {p : BitVec 64}
    (h : ∃ q ∈ lim, (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) :
    (G m).toNat + lo ≤ p.toNat ∧ p.toNat < (G m).toNat + hi := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- What frame writes keep: the saves, the constants (outside `lo..hi`), `lows`, the task's done elements. -/
theorem frG {m : MachineData} (hpre : PreR m) {lo hi : Nat} (hlh : hi ≤ 800) {p : BitVec 64}
    (h : (G m).toNat + lo ≤ p.toNat ∧ p.toNat < (G m).toNat + hi) :
    ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∧ ¬LA m p ∧
      ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 880) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have lK := hpre.lK
  unfold LA
  omega

/-- **A task's head**: its first element, or its end when it has none. -/
theorem ohead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {i : Nat} (st : MachineState)
    (hH : OH k m i st) : Eventually (stepX) (fun st' => IH k m i 0 st' ∨ TE k m i st') st := by
  obtain ⟨hga, h1, h2, h3, h4, h5⟩ := gp hpre
  have hi1 := hH.ge
  have hi2 := hH.lt
  obtain ⟨cr0, cr1⟩ := cnt_range hpre hi1 hi2
  obtain ⟨hwf, hm, hld⟩ := envG hpre hH.fix.kept hH.rsp 0
  obtain ⟨hF, hR, hhc⟩ := head_vals hpre hH
  have hcl := cnt_le hpre hi1 hi2
  have hc : cnt m i < 2 ^ 64 := by have : Ln m < 2 ^ 64 := (Lw m).isLt; omega
  have hz : ∀ b : Bool, zC.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = b → (b = true ↔ cnt m i = 0) := by
    intro b hb
    have e1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (cntF.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0))
      (cntF.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0))) (BitVec.ofNat 64 0) = b := hb
    rw [hF] at e1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at e1
    rw [← e1, beq_iff_eq, ofN_eq hc]
    rfl
  obtain ⟨hk1, hs1, hr1⟩ := keepH_of wH_k1
  obtain ⟨hk2, hs2, hr2⟩ := keepH_of wH_k2
  have hok1 := wH_1
  simp only [Bool.and_eq_true, beq_iff_eq] at hok1
  obtain ⟨⟨⟨a88, a96⟩, a104⟩, ww1⟩ := hok1
  have hok2 := wH_2
  simp only [Bool.and_eq_true, beq_iff_eq] at hok2
  obtain ⟨⟨⟨⟨⟨⟨bbx, b15⟩, b88⟩, b96⟩, b104⟩, b120⟩, ww2⟩ := hok2
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · exfalso
    have h : hiC.eval (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) = true := hc0.1
    rw [hhc] at h
    exact Bool.false_ne_true h
  · -- No elements.
    have h0 := (hz _ hc.1).mp rfl
    have hf := frR hm' hwf ww1 (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 88, 112)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 112 := fun p hp => inLim (by decide) hp
    have hk : ∀ q ∈ [Reg64.rdi, .rdx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (hk1 q hq)
    have hw : ∀ o, o + 8 ≤ 800 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wH.S1.mem 0 o 8).eval
        (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) := fun o ho => hm'.word hwf (r := 0) (sz := 800) (by rw [hr1]; rfl) rfl ho
    refine ⟨hpc', hi1, hi2, (hk .rdi (by simp)).trans hH.rdi, (hk .rdx (by simp)).trans hH.rdx,
      (hk .r11 (by simp)).trans hH.r11, (hk .r12 (by simp)).trans hH.r12, (hk .r13 (by simp)).trans hH.r13,
      (hm'.regs .rsp _ hs1).trans (eval_ptr rfl 32),
      fix_keep hpre hH.fix hf (fun p hp => .inl (frG hpre (by decide) (hX p hp)).1) (hk .rbp (by simp)) hm'.df (hm'.kept hwf),
      cst_keep hpre hH.cst hf (fun p hp => .inr (.inl (hX p hp))), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hw 88 (by decide), a88]; exact hH.rsi
    · rw [hw 96 (by decide), a96]; exact hH.rbx
    · rw [hw 104 (by decide), a104]; exact hH.r10
    · rw [h0, Nat.add_zero]
      exact (hH.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (frG hpre (by decide) (hX p h)).2.2
    · rw [h0]
      exact prog_keep hpre (by omega) hH.done hf fun p hp h => (frG hpre (by decide) (hX p hp)).2.1 ⟨h.1, by omega⟩
  · -- The first element.
    have h0 : cnt m i ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have hf := frR hm' hwf ww2 (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 88, 112), (0, 120, 128)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 112) ∨
          ((G m).toNat + 120 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128) := by
      rintro p ⟨q, hq, hq1, hq2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨hq1, hq2⟩
      · exact .inr ⟨hq1, hq2⟩
    have hX' : ∀ p : BitVec 64, (∃ q ∈ [(0, 88, 112), (0, 120, 128)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128 := fun p hp => inLim (by decide) hp
    have hk : ∀ q ∈ [Reg64.rdi, .rdx, .rbp, .r8, .r10, .r11, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (hk2 q hq)
    have hw : ∀ o, o + 8 ≤ 800 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wH.S2.mem 0 o 8).eval
        (Env.ofMachine st.data [(G m, 800)] (fun _ => 0) 0) := fun o ho => hm'.word hwf (r := 0) (sz := 800) (by rw [hr2]; rfl) rfl ho
    refine ⟨hpc', hi1, hi2, by omega, (hk .rdi (by simp)).trans hH.rdi, (hk .rdx (by simp)).trans hH.rdx,
      (hk .r11 (by simp)).trans hH.r11, (hk .r12 (by simp)).trans hH.r12, (hk .r13 (by simp)).trans hH.r13,
      (hm'.regs .r15 _ b15).trans rfl, (hm'.regs .rbx _ bbx).trans hR, (hm'.regs .rsp _ hs2).trans (eval_ptr rfl 32),
      fix_keep hpre hH.fix hf (fun p hp => .inl (frG hpre (by decide) (hX' p hp)).1) (hk .rbp (by simp)) hm'.df (hm'.kept hwf),
      cst_keep hpre hH.cst hf (fun p hp => (hX p hp).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl ⟨h.1, by omega⟩))),
      ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hw 88 (by decide), b88]; exact hH.rsi
    · rw [hw 96 (by decide), b96]; exact hH.rbx
    · rw [hw 104 (by decide), b104]; exact hH.r10
    · rw [hw 120 (by decide), b120]; exact hH.r12
    · rw [Nat.add_zero]
      exact (hH.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (frG hpre (by decide) (hX' p h)).2.2
    · exact prog_keep hpre (by omega) hH.done hf fun p hp h => (frG hpre (by decide) (hX' p hp)).2.1 ⟨h.1, by omega⟩

end

section
variable [XHostV]

theorem loE_nat {m : MachineData} (hpre : PreR m) {x : Nat} (hx : x < Ln m) :
    (loE m x).toNat = (loP m).toNat + 128 * x := by
  have h := hpre.lNw
  unfold NoWrap at h
  unfold loE
  rw [toNat_add_ofNat _ _ (by omega)]

theorem hiE_nat {m : MachineData} (hpre : PreR m) {x : Nat} (hx : x < Hn m) :
    (hiE m x).toNat = (hiP m).toNat + 128 * x := by
  have h := hpre.hNw
  unfold NoWrap at h
  unfold hiE
  rw [toNat_add_ofNat _ _ (by omega)]

omit [XHostV] in
/-- The element's address as the binary keeps it: R13 + R15 = its base + 96. -/
theorem loA_eq {m : MachineData} (i j : Nat) :
    BinOp.apply .add .W64 (loB m i) (BitVec.ofNat 64 (128 * j)) = loE m (Wn m * i + j) + BitVec.ofInt 64 96 := by
  rw [show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold loB loE
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show 128 * (Wn m * i) + 96 + 128 * j = 128 * (Wn m * i + j) + 96 by rw [Nat.mul_add]; omega]

omit [XHostV] in
theorem hiA_eq {m : MachineData} (i j : Nat) :
    BinOp.apply .add .W64 (hiB m i) (BitVec.ofNat 64 (128 * j)) = hiE m (Cn m * i + j) + BitVec.ofInt 64 96 := by
  rw [show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold hiB hiE
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show 128 * (Cn m * i) + 96 + 128 * j = 128 * (Cn m * i + j) + 96 by rw [Nat.mul_add]; omega]

/-- Task `i`'s element `j` lies among the owned ones. -/
theorem el_range {m : MachineData} (hpre : PreR m) {i j : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) (hj : j < cnt m i) :
    lo0 m ≤ Wn m * i + j ∧ Wn m * i + j < lo1 m := by
  have := cnt_range hpre h1 h2
  omega

/-- An owned element, mapped. -/
theorem lo_map {m : MachineData} (hpre : PreR m) {x : Nat} (h0 : lo0 m ≤ x) (h1 : x < lo1 m) {d : DataMem}
    (hk : Kept m.dmem d) : Mapped d (loE m x) 128 := by
  have l0 := hpre.lNw
  unfold NoWrap at l0
  have hL : lo1 m ≤ Ln m := Nat.min_le_right _ _
  have e0 := lo0_nat hpre (by omega)
  have ex := loE_nat hpre (x := x) (by omega)
  exact (mapped_sub hpre.lMap (lo_nw hpre) (b := loE m x) (n' := 128) (by rw [e0, ex]; omega)
    (by rw [e0, ex]; omega)).of_kept hk

/-- An element's environment: the frame, its `lo`, its `hi`. -/
abbrev EI (m d : MachineData) (i j : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(G m, 800), (loE m (Wn m * i + j), 128), (hiE m (Cn m * i + j), 128)] (fun _ => 0) ret

theorem el_bounds {m : MachineData} (hpre : PreR m) {i j : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) (hj : j < cnt m i) :
    Wn m * i + j < Ln m ∧ Cn m * i + j < Hn m := by
  have := cnt_le hpre h1 h2
  omega

theorem wf_EI {m : MachineData} (hpre : PreR m) {i j : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) (hj : j < cnt m i)
    {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EI m d i j ret).WF := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hx, hy⟩ := el_bounds hpre h1 h2 hj
  obtain ⟨b0, b1⟩ := el_range hpre h1 h2 hj
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have lK := hpre.lK
  have hK := hpre.hK
  have lH := hpre.lH
  have l0 := hpre.lNw
  have h0 := hpre.hNw
  unfold Apart at hK lH
  unfold NoWrap at l0 h0
  have el := loE_nat hpre (x := Wn m * i + j) (by omega)
  have eh := hiE_nat hpre (x := Cn m * i + j) (by omega)
  have a1 : Apart (G m) 800 (loE m (Wn m * i + j)) 128 := by unfold Apart; omega
  have a2 : Apart (G m) 800 (hiE m (Cn m * i + j)) 128 := by unfold Apart; omega
  have a3 : Apart (loE m (Wn m * i + j)) 128 (hiE m (Cn m * i + j)) 128 := by unfold Apart; omega
  have n1 : NoWrap (loE m (Wn m * i + j)) 128 := by unfold NoWrap; rw [el]; omega
  have n2 : NoWrap (hiE m (Cn m * i + j)) 128 := by unfold NoWrap; rw [eh]; omega
  have m1 : Mapped d.dmem (loE m (Wn m * i + j)) 128 := lo_map hpre b0 b1 hk
  have m2 : Mapped d.dmem (hiE m (Cn m * i + j)) 128 :=
    (mapped_sub hpre.hMap hpre.hNw (b := hiE m (Cn m * i + j)) (n' := 128) (by rw [eh]; omega) (by rw [eh]; omega)).of_kept hk
  exact Env.wf_of ⟨⟨hmG, hnG⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (by simp [a1, a2, a3])

theorem match_EI {m : MachineData} (hpre : PreR m) {i j : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) (hj : j < cnt m i)
    {d : MachineData} (ret : BitVec 64) (hsp : rspOf d = G m + BitVec.ofNat 64 32)
    (hdi : d.regs.get64 .rdi = G m + BitVec.ofNat 64 512) (hdx : d.regs.get64 .rdx = G m + BitVec.ofNat 64 384)
    (h12 : d.regs.get64 .r12 = hiB m i) (h13 : d.regs.get64 .r13 = loB m i)
    (h15 : d.regs.get64 .r15 = BitVec.ofNat 64 (128 * j)) : Match (EI m d i j ret) SI d := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hx, hy⟩ := el_bounds hpre h1 h2 hj
  have la := hpre.lAl
  have el := loE_nat hpre (x := Wn m * i + j) (by omega)
  have h0 : Match (EI m d i j ret) (init [800, 128, 128] [(.rsp, .ptr 0 32), (.rdi, .ptr 0 512), (.rdx, .ptr 0 384)]) d :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, hdi.trans (eval_ptr rfl 512).symm,
      hdx.trans (eval_ptr rfl 384).symm, trivial⟩ trivial trivial trivial
  refine (((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_).withAlign (r := 1) (k := 5) ?_
  · show BinOp.apply .add .W64 (d.regs.get64 .r13) (d.regs.get64 .r15) = _
    rw [h13, h15, loA_eq, Env.base_eq (b := loE m (Wn m * i + j)) (n := 128) rfl]
  · show BinOp.apply .add .W64 (d.regs.get64 .r12) (d.regs.get64 .r15) = _
    rw [h12, h15, hiA_eq, Env.base_eq (b := hiE m (Cn m * i + j)) (n := 128) rfl]
  · rw [Env.base_eq (b := G m) (n := 800) rfl]; omega
  · rw [Env.base_eq (b := loE m (Wn m * i + j)) (n := 128) rfl, el]; omega

/-- The element's words are as at the start: past what is written. -/
theorem el_keep {m : MachineData} (hpre : PreR m) {i j : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) (hj : j < cnt m i)
    {d : DataMem} (hf : SameOutside m.dmem d (Fr m (Wn m * i + j))) {w : Nat} (hw : w < 16) :
    word d (loE m (Wn m * i + j) + BitVec.ofNat 64 (8 * w)) = loW m (Wn m * i + j) w ∧
      word d (hiE m (Cn m * i + j) + BitVec.ofNat 64 (8 * w)) = hiW m (Cn m * i + j) w ∧
      word d (rP m + BitVec.ofNat 64 (8 * w)) = rW m w := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hx, hy⟩ := el_bounds hpre h1 h2 hj
  obtain ⟨b0, b1⟩ := el_range hpre h1 h2 hj
  have lK := hpre.lK
  have hK := hpre.hK
  have lH := hpre.lH
  have rK := hpre.rK
  have lR := hpre.lR
  have l0 := hpre.lNw
  have h0 := hpre.hNw
  have r0 := hpre.rNw
  unfold Apart at hK lH rK lR
  unfold NoWrap at l0 h0 r0
  have e1 := lo_nat hpre (x := Wn m * i + j) (o := 8 * w) hx (by omega)
  have e2 := hi_nat hpre (x := Cn m * i + j) (o := 8 * w) hy (by omega)
  have e3 : (rP m + BitVec.ofNat 64 (8 * w)).toNat = (rP m).toNat + 8 * w := toNat_add_ofNat _ _ (by omega)
  refine ⟨keepW hf (by omega) fun p hp => ?_, keepW hf (by omega) fun p hp => ?_, keepW hf (by omega) fun p hp => ?_⟩ <;>
    rcases hp with hp | hp <;> omega

end

section
variable [XHostV]

theorem mapEI {m : MachineData} (hpre : PreR m) {i j : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) (hj : j < cnt m i)
    {d : MachineData} (hk : Kept m.dmem d.dmem) :
    Mapped d.dmem (loE m (Wn m * i + j)) 128 ∧ Mapped d.dmem (hiE m (Cn m * i + j)) 128 := by
  obtain ⟨hx, hy⟩ := el_bounds hpre h1 h2 hj
  have l0 := hpre.lNw
  have h0 := hpre.hNw
  unfold NoWrap at l0 h0
  have el := loE_nat hpre (x := Wn m * i + j) (by omega)
  have eh := hiE_nat hpre (x := Cn m * i + j) (by omega)
  obtain ⟨b0, b1⟩ := el_range hpre h1 h2 hj
  exact ⟨lo_map hpre b0 b1 hk,
    (mapped_sub hpre.hMap hpre.hNw (b := hiE m (Cn m * i + j)) (n' := 128) (by rw [eh]; omega) (by rw [eh]; omega)).of_kept hk⟩

/-- A part of the frame, mapped. -/
theorem mapT {m : MachineData} (hpre : PreR m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 800) :
    Mapped d (G m + BitVec.ofNat 64 o) n ∧ NoWrap (G m + BitVec.ofNat 64 o) n := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have e := g_add hpre.kLo (o := o) (by omega)
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (b := G m + BitVec.ofNat 64 o) (n' := n) (by rw [e]; omega)
    (by rw [e]; omega)).of_kept hk, by unfold NoWrap; rw [e]; omega⟩

/-- **An element's first call**: `lo` saved, `lo + hi` stored, `mul_unreduced` of `r` and it. -/
theorem icall {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : PreR m) {i j : Nat} (st : MachineState) (hH : IH k m i j st) :
    Eventually (stepX) (AtM k m i j) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨cr0, cr1⟩ := cnt_range hpre hH.ge hH.lt
  have hi1 := hH.ge
  have hi2 := hH.lt
  have hj := hH.jl
  obtain ⟨hx, hy⟩ := el_bounds hpre hi1 hi2 hj
  have hcl := cnt_le hpre hi1 hi2
  have hwf := wf_EI hpre hi1 hi2 hj hH.fix.kept (Host.addrOf (k + 93)).toBitVec
  have hm := match_EI hpre hi1 hi2 hj (Host.addrOf (k + 93)).toBitVec hH.rsp hH.rdi hH.rdx hH.r12 hH.r13 hH.r15
  obtain ⟨mlo, mhi⟩ := mapEI hpre hi1 hi2 hj hH.fix.kept
  have rK := hpre.rK
  unfold Apart at rK
  have hok := wI_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdx, hsi⟩, hdi⟩, hsp⟩, h12⟩, h14⟩, hk4⟩, hsum⟩, hsvl⟩, hww⟩, hrg⟩ := hok
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 800) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hH.fix.kept.trans (hm1.kept hwf)
  have hw1 : ∀ o, o + 8 ≤ 800 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym wI.S0.mem 0 o 8).eval (EI m st.data i j (Host.addrOf (k + 93)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 800) (by rw [hrg]; rfl) rfl ho
  have hl1 : ∀ w < 16, (Sym.load 1 (8 * w) 8).eval (EI m st.data i j (Host.addrOf (k + 93)).toBitVec) =
      loW m (Wn m * i + j) w := fun w hw => (load_eq (r := 1) rfl mlo (by omega)).trans (el_keep hpre hi1 hi2 hj hH.frame hw).1
  have hl2 : ∀ w < 16, (Sym.load 2 (8 * w) 8).eval (EI m st.data i j (Host.addrOf (k + 93)).toBitVec) =
      hiW m (Cn m * i + j) w := fun w hw => (load_eq (r := 2) rfl mhi (by omega)).trans (el_keep hpre hi1 hi2 hj hH.frame hw).2.1
  have hsum1 : ∀ w < 16, word st1.data.dmem (G m + BitVec.ofNat 64 (384 + 8 * w)) = sW m i j w := fun w hw => by
    rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hsum w (List.mem_range.mpr hw))]
    show BinOp.apply .xor .W64 _ _ = _
    rw [hl1 w hw, hl2 w hw]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hsv1 : ∀ w < 16, word st1.data.dmem (G m + BitVec.ofNat 64 (svO w)) = loW m (Wn m * i + j) w := fun w hw => by
    rw [hw1 _ (by unfold svO; omega), beq_iff_eq.mp (List.all_eq_true.mp hsvl w (List.mem_range.mpr hw))]
    exact hl1 w hw
  have hs1 : MulUnreduced.selfOf st1.data = rP m := (hm1.regs .rsi _ hsi).trans hH.r11
  have hr1 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 384 := (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 384)
  have ho1 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 512 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 512)
  have hk1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have e384 := g_add hpre.kLo (o := 384) (by decide)
  have e512 := g_add hpre.kLo (o := 512) (by decide)
  have e24 := g_add hpre.kLo (o := 24) (by decide)
  have hpreM : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs1]; exact hpre.rMap.of_kept hk1m
    · rw [hs1]; exact hpre.rNw
    · rw [hr1]; exact (mapT hpre hk1m (by decide)).1
    · rw [hr1]; exact (mapT hpre hk1m (by decide)).2
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).1
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).2
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).1
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).2
    · rw [hs1]; exact hpre.rAl
    · rw [hr1, e384]; omega
    · rw [ho1, e512]; omega
    · rw [hs1, hr1]; unfold Apart; rw [e384]; omega
    · rw [hs1, ho1]; unfold Apart; rw [e512]; omega
    · rw [hs1, hk1]; unfold Apart; rw [e24]; omega
    · rw [hr1, ho1]; unfold Apart; rw [e384, e512]; omega
    · rw [hr1, hk1]; unfold Apart; rw [e384, e24]; omega
    · rw [ho1, hk1]; unfold Apart; rw [e512, e24]; omega
  refine call_leaf hpc1 hmul hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  rw [ho1] at hfQ
  have hfQ' : SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + 512 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768) :=
    hfQ.mono fun p h => by
      rw [inRange_iff (mapT hpre hk1m (o := 512) (n := 256) (by decide)).2, e512] at h
      exact ⟨h.1, by omega⟩
  have hf := hf1.trans hfQ'
  have hX : ∀ p : BitVec 64, ((∃ q ∈ [(0, 24, 32), (0, 128, 256), (0, 384, 512)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) ∨ ((G m).toNat + 512 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768)) →
      ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨ ((G m).toNat + 128 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768) := by
    rintro p (⟨q, hq, hq1, hq2⟩ | h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl ⟨hq1, hq2⟩
      · exact .inr ⟨hq1, by simp only at hq2; omega⟩
      · exact .inr ⟨by simp only at hq1; omega, by simp only at hq2; omega⟩
    · exact .inr ⟨by omega, h.2⟩
  have hXG : ∀ p : BitVec 64, (((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
      ((G m).toNat + 128 ≤ p.toNat ∧ p.toNat < (G m).toNat + 768)) →
      ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∧ ¬LA m p ∧
        ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 880) :=
    fun p hp => frG hpre (lo := 24) (hi := 768) (by decide) (by omega)
  have hk : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk4 q hq))
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
  refine ⟨hpc2, hi1, hi2, hj, (hcs .r12 rfl).trans ((hm1.regs .r12 _ h12).trans (eval_ptr rfl 384)),
    (hcs .r13 rfl).trans ((hk .r13 (by simp)).trans hH.r13),
    (hcs .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 512)),
    (hcs .r15 rfl).trans ((hk .r15 (by simp)).trans hH.r15), (hcs .rbx rfl).trans ((hk .rbx (by simp)).trans hH.rbx),
    hsp2.trans (by rw [hk1, BitVec.add_assoc]; rfl),
    fix_keep hpre hH.fix hf (fun p hp => .inl (hXG p (hX p hp)).1) ((hcs .rbp rfl).trans (hk .rbp (by simp)))
      (hsvQ.2.2.trans hm1.df) ((hm1.kept hwf).trans hsvQ.2.1),
    cst_keep hpre hH.cst hf (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inr (.inl ⟨by omega, by omega⟩))),
    tf_keep hpre hH.tf hf (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨h.1, by omega⟩)),
    (w120_keep hpre hf fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨h.1, by omega⟩)).trans hH.w120,
    (hH.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (hXG p (hX p h)).2.2,
    prog_keep hpre (by omega) hH.done hf fun p hp h => (hXG p (hX p hp)).2.1 ⟨h.1, by omega⟩, fun w hw => ?_,
    fun e he c hc q hq => ?_⟩
  · rw [keepG hpre hfQ' (o := svO w) (by unfold svO; omega) fun p hp => by unfold svO; omega]
    exact hsv1 w hw
  · have h0 := hout e he c hc q hq
    rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
    rw [show 512 + X86.Pilot.EndRun.offE e c q = 512 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) from rfl, h0]
    have hA : ∀ h < 2, MulUnreduced.aW st1.data e h = rW m (2 * e + h) := fun h hh => by
      unfold MulUnreduced.aW
      rw [hs1, show 16 * e + 8 * h = 8 * (2 * e + h) by omega]
      have hr0 := hpre.rNw
      unfold NoWrap at hr0
      have ea : (rP m + BitVec.ofNat 64 (8 * (2 * e + h))).toNat = (rP m).toNat + 8 * (2 * e + h) :=
        toNat_add_ofNat _ _ (by omega)
      rw [keepW hf1 (by rw [ea]; omega) fun p hp => by have := hX p (.inl hp); rw [ea]; omega]
      exact (el_keep hpre hi1 hi2 hj hH.frame (w := 2 * e + h) (by omega)).2.2
    have hB : ∀ h < 2, MulUnreduced.bW st1.data e h = sW m i j (2 * e + h) := fun h hh => by
      unfold MulUnreduced.bW
      rw [hr1, BitVec.add_assoc, ← BitVec.ofNat_add, show 384 + (16 * e + 8 * h) = 384 + 8 * (2 * e + h) by omega]
      exact hsum1 _ (by omega)
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide), Nat.add_zero]

end

section
variable [XHostV]

/-- **An element's second call**: `reduce` of the product. -/
theorem mcall {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : PreR m) {i j : Nat} (st : MachineState) (hA : AtM k m i j st) :
    Eventually (stepX) (AtR k m i j) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨cr0, cr1⟩ := cnt_range hpre hA.ge hA.lt
  have hi1 := hA.ge
  have hi2 := hA.lt
  have hj := hA.jl
  obtain ⟨hx, hy⟩ := el_bounds hpre hi1 hi2 hj
  obtain ⟨hmG, hnG⟩ := mapG hpre hA.fix.kept
  let E := Env.ofMachine st.data [(G m, 800)] (fun _ => 0) (Host.addrOf (k + 96)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have h0 : Match E (init [800] [(.rsp, .ptr 0 32), (.r14, .ptr 0 512)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, hA.r14.trans (eval_ptr rfl 512).symm, trivial⟩
      trivial trivial trivial
  have hm : Match E SM st.data := h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 800) rfl]; omega)
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hsp⟩, h14⟩, hk5⟩, hww⟩, hrg⟩ := hok
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 800) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 24, 32)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
      (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 := fun p hp => inLim (by decide) hp
  have hk1m : Kept m.dmem st1.data.dmem := hA.fix.kept.trans (hm1.kept hwf)
  have ha1 : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 512 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 512)
  have ho1 : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 256 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 256)
  have hk1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have e256 := g_add hpre.kLo (o := 256) (by decide)
  have e512 := g_add hpre.kLo (o := 512) (by decide)
  have e24 := g_add hpre.kLo (o := 24) (by decide)
  have tK := hpre.tK
  have lT := hpre.lT
  have t0' := hpre.tNw
  unfold Apart at tK lT
  unfold NoWrap at t0'
  have htab : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho => by
    have ea : (AccReduce.T + BitVec.ofNat 64 o).toNat = AccReduce.T.toNat + o := toNat_add_ofNat _ _ (by omega)
    rw [keepW hf1 (by rw [ea]; omega) fun p hp => by have := hX1 p hp; rw [ea]; omega,
      keepW hA.frame (by rw [ea]; omega) fun p hp => by
        rw [ea]; rcases hp with h | h
        · have : Wn m * i + j ≤ Ln m := by omega
          omega
        · omega]
  have hpreR : AccReduce.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.tMap.of_kept hk1m, hpre.tNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha1]; exact (mapT hpre hk1m (by decide)).1
    · rw [ha1]; exact (mapT hpre hk1m (by decide)).2
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).1
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).2
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).1
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).2
    · have := htab 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]; exact hpre.t0
    · rw [htab 8 (by decide)]; exact hpre.t1
    · rw [ha1, e512]; omega
    · rw [ho1, e256]; omega
    · rw [ha1, ho1]; unfold Apart; rw [e512, e256]; omega
    · rw [ha1, hk1]; unfold Apart; rw [e512, e24]; omega
    · rw [ha1]; unfold Apart; rw [e512]; omega
    · rw [ho1, hk1]; unfold Apart; rw [e256, e24]; omega
    · rw [ho1]; unfold Apart; rw [e256]; omega
    · rw [hk1]; unfold Apart; rw [e24]; omega
  refine call_leaf hpc1 hred hpreR fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  rw [ho1] at hfQ
  have hfQ' : SameOutside st1.data.dmem st2.data.dmem (fun p => (G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384) :=
    hfQ.mono fun p h => by
      rw [inRange_iff (mapT hpre hk1m (o := 256) (n := 128) (by decide)).2, e256] at h
      exact ⟨h.1, by omega⟩
  have hf := hf1.trans hfQ'
  have hX : ∀ p : BitVec 64, ((∃ q ∈ [(0, 24, 32)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) ∨
      ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384)) →
      ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨ ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384) :=
    fun p hp => hp.elim (fun h => .inl (hX1 p h)) .inr
  have hXG : ∀ p : BitVec 64, (((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
      ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384)) →
      ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∧ ¬LA m p ∧
        ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 880) :=
    fun p hp => frG hpre (lo := 24) (hi := 384) (by decide) (by omega)
  have hk : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
  refine ⟨hpc2, hi1, hi2, hj, (hcs .r12 rfl).trans ((hk .r12 (by simp)).trans hA.r12),
    (hcs .r13 rfl).trans ((hk .r13 (by simp)).trans hA.r13),
    (hcs .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 512)),
    (hcs .r15 rfl).trans ((hk .r15 (by simp)).trans hA.r15), (hcs .rbx rfl).trans ((hk .rbx (by simp)).trans hA.rbx),
    hsp2.trans (by rw [hk1, BitVec.add_assoc]; rfl),
    fix_keep hpre hA.fix hf (fun p hp => .inl (hXG p (hX p hp)).1) ((hcs .rbp rfl).trans (hk .rbp (by simp)))
      (hsvQ.2.2.trans hm1.df) ((hm1.kept hwf).trans hsvQ.2.1),
    cst_keep hpre hA.cst hf (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inr (.inl ⟨by omega, by omega⟩))),
    tf_keep hpre hA.tf hf (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨by omega, by omega⟩)),
    (w120_keep hpre hf fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨by omega, by omega⟩)).trans hA.w120,
    (hA.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (hXG p (hX p h)).2.2,
    prog_keep hpre (by omega) hA.done hf fun p hp h => (hXG p (hX p hp)).2.1 ⟨h.1, by omega⟩, fun w hw => ?_,
    fun w hw => ?_⟩
  · rw [keepG hpre hf (o := svO w) (by unfold svO; omega) fun p hp => by have := hX p hp; unfold svO; omega]
    exact hA.sv w hw
  · have h0 := hout (w / 2) (by omega) (w % 2) (Nat.mod_lt _ (by decide))
    rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add, show 256 + (16 * (w / 2) + 8 * (w % 2)) = 256 + 8 * w by omega] at h0
    rw [h0]
    have hacc : ∀ h < 2, AccReduce.accW st1.data (w / 2) (w % 2) h =
        (MulUnreduced.kar (w % 2) (rW m (2 * (w / 2))) (rW m (2 * (w / 2) + 1)) (sW m i j (2 * (w / 2)))
          (sW m i j (2 * (w / 2) + 1))).extractLsb' (64 * h) 64 := fun h hh => by
      unfold AccReduce.accW
      rw [ha1, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [keepG hpre hf1 (o := 512 + (64 * (w / 2 / 2) + 32 * (w % 2) + 16 * (w / 2 % 2) + 8 * h)) (by omega)
        fun p hp => by have := hX1 p hp; omega]
      exact hA.pr (w / 2) (by omega) (w % 2) (Nat.mod_lt _ (by decide)) h hh
    rw [hacc 0 (by decide), hacc 1 (by decide), Nat.mul_zero, Nat.mul_one]
    rfl

/-- Elements done through task `i`'s element `j`, after it is written. -/
theorem prog_step {m : MachineData} (hpre : PreR m) {i j : Nat} (hx : Wn m * i + j < Ln m) {d d' : DataMem}
    (hP : Prog m d i j) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → (loP m).toNat + 128 * (Wn m * i + j) ≤ p.toNat)
    (hnew : ∀ w < 16, word d' (loE m (Wn m * i + j) + BitVec.ofNat 64 (8 * w)) = newW m i j w) : Prog m d' i (j + 1) := by
  intro i' h1 h2 j' hj w hw
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc
    exact hnew w hw
  · have hj' : if i' < i then j' < cnt m i' else j' < j := by
      split at hj
      · rename_i h; simp only [h, ↓reduceIte]; exact hj
      · rename_i h
        simp only [h, ↓reduceIte]
        have : i' = i := by omega
        exact Nat.lt_of_le_of_ne (by omega) fun e => hc ⟨this, e⟩
    have hlt := done_lt h2 hj'
    have e := lo_nat hpre (x := Wn m * i' + j') (o := 8 * w) (by omega) (by omega)
    have l0 := hpre.lNw
    unfold NoWrap at l0
    rw [keepW hf (by rw [e]; omega) fun p hp => by have := hX p hp; rw [e]; omega]
    exact hP i' h1 h2 j' hj' w hw

end

section
variable [XHostV]

/-- **An element's end**: `lo + reduce(...)` stored; the next element, or the task's end. -/
theorem iback {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {i j : Nat} (st : MachineState)
    (hR : AtR k m i j st) : Eventually (stepX) (fun st' => IH k m i (j + 1) st' ∨ TE k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hi1 := hR.ge
  have hi2 := hR.lt
  have hj := hR.jl
  obtain ⟨hx, hy⟩ := el_bounds hpre hi1 hi2 hj
  have hcl := cnt_le hpre hi1 hi2
  obtain ⟨hmG, hnG⟩ := mapG hpre hR.fix.kept
  obtain ⟨mlo, _⟩ := mapEI hpre hi1 hi2 hj hR.fix.kept
  have lK := hpre.lK
  have l0 := hpre.lNw
  have la := hpre.lAl
  unfold NoWrap at l0
  obtain ⟨b0, b1⟩ := el_range hpre hi1 hi2 hj
  have el := loE_nat hpre (x := Wn m * i + j) hx
  let E := Env.ofMachine st.data [(G m, 800), (loE m (Wn m * i + j), 128)] (fun _ => 0) 0
  have hn1 : NoWrap (loE m (Wn m * i + j)) 128 := by unfold NoWrap; rw [el]; omega
  have a1 : Apart (G m) 800 (loE m (Wn m * i + j)) 128 := by unfold Apart; rw [el]; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨mlo, hn1⟩, trivial⟩ (by simp [E, a1])
  have h0 : Match E (init [800, 128] [(.rsp, .ptr 0 32), (.r14, .ptr 0 512)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hR.rsp.trans (eval_ptr rfl 32).symm, hR.r14.trans (eval_ptr rfl 512).symm, trivial⟩
      trivial trivial trivial
  have hm : Match E SB st.data := by
    refine ((h0.withAlias ?_).withAlign (r := 0) (k := 5) ?_).withAlign (r := 1) (k := 5) ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r15) = _
      rw [hR.r13, hR.r15, loA_eq, Env.base_eq (b := loE m (Wn m * i + j)) (n := 128) rfl]
    · rw [Env.base_eq (b := G m) (n := 800) rfl]; omega
    · rw [Env.base_eq (b := loE m (Wn m * i + j)) (n := 128) rfl, el]; omega
  have hld : ∀ o, o + 8 ≤ 800 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hok := wB_ok
  unfold backOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbx, hdx⟩, h15⟩, h11⟩, h12⟩, hdi⟩, hsp⟩, hk5⟩, hmem⟩, hww⟩, hrg⟩ := hok
  have hc1 : 1 ≤ cnt m i - j := by omega
  have hcn : cnt m i < 2 ^ 64 := by have : Ln m < 2 ^ 64 := (Lw m).isLt; omega
  have hcond : ∀ b : Bool, jC.eval E = b → (b = true ↔ j + 1 < cnt m i) := by
    intro b hb
    have e1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = b := hb
    rw [hR.rbx, subW _ (by rw [lt64 (by omega)]; omega), lt64 (by omega)] at e1
    simp only [CmpOp.apply, low_W64] at e1
    rw [← e1, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofN_eq (by omega), BitVec.toNat_ofNat]
    omega
  have common : ∀ st' : MachineState, Match E wB.S0 st'.data →
      (∀ w < 16, word st'.data.dmem (loE m (Wn m * i + j) + BitVec.ofNat 64 (8 * w)) = newW m i j w) ∧
      SameOutside st.data.dmem st'.data.dmem (fun q => ∃ p ∈ [(1, 0, 128)],
        (loE m (Wn m * i + j)).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (loE m (Wn m * i + j)).toNat + p.2.2) := by
    intro st' hm'
    refine ⟨fun w hw => ?_, frR hm' hwf hww (r := 1) rfl (by decide)⟩
    rw [hm'.word hwf (r := 1) (o := 8 * w) (sz := 128) (by rw [hrg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hmem w (List.mem_range.mpr hw))]
    show BinOp.apply .xor .W64 _ _ = _
    rw [hld _ (by unfold svO; omega), hld _ (by omega), hR.sv w hw, hR.rd w hw]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hXl : ∀ q : BitVec 64, (∃ p ∈ [(1, 0, 128)], (loE m (Wn m * i + j)).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (loE m (Wn m * i + j)).toNat + p.2.2) →
      (loP m).toNat + 128 * (Wn m * i + j) ≤ q.toNat ∧ q.toNat < (loP m).toNat + 128 * (Wn m * i + j) + 128 := by
    rintro q ⟨p, hp, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rw [el] at h1 h2
    simp only at h1 h2
    omega
  have hLA : ∀ q : BitVec 64, ((loP m).toNat + 128 * (Wn m * i + j) ≤ q.toNat ∧
      q.toNat < (loP m).toNat + 128 * (Wn m * i + j) + 128) → LA m q := fun q h => ⟨by omega, by omega⟩
  have nextI : ∀ st' : MachineState, Match E wB.S0 st'.data → st'.pc = Host.addrOf (k + 71) → j + 1 < cnt m i →
      IH k m i (j + 1) st' := by
    intro st' hm' hpc' hn
    obtain ⟨hnew, hf⟩ := common st' hm'
    have hk : ∀ q ∈ [Reg64.rsi, .rbp, .r8, .r10, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
    refine ⟨hpc', hi1, hi2, hn, (hm'.regs .rdi _ hdi).trans (eval_ptr rfl 512), (hm'.regs .rdx _ hdx).trans hR.r12,
      (hm'.regs .r11 _ h11).trans ((hld 112 (by decide)).trans hR.cst.c112),
      (hm'.regs .r12 _ h12).trans ((hld 120 (by decide)).trans hR.w120), (hk .r13 (by simp)).trans hR.r13, ?_, ?_,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hR.fix hf (fun q hq => .inr (hLA q (hXl q hq))) (hk .rbp (by simp)) hm'.df (hm'.kept hwf),
      cst_keep hpre hR.cst hf (fun q hq => .inr (.inr (.inr (.inl (hLA q (hXl q hq)))))),
      tf_keep hpre hR.tf hf (fun q hq => .inr (.inr (.inl (hLA q (hXl q hq))))),
      (w120_keep hpre hf fun q hq => .inr (.inr (.inl (hLA q (hXl q hq))))).trans hR.w120,
      (hR.frame.trans hf).mono fun q hq => ?_, prog_step hpre hx hR.done hf (fun q hq => (hXl q hq).1) hnew⟩
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 18446744073709551488) = _
      rw [hR.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hR.rbx, subW _ (by rw [lt64 (by omega)]; omega), lt64 (by omega), Nat.sub_sub]
    · rcases hq with hq | hq
      · exact fr_mono (by omega) hq
      · have := hXl q hq
        exact .inl ⟨by omega, by omega⟩
  refine walk_then hp wB hwf (by walk_ret) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · exact nextI st' hm' hpc' ((hcond _ hc.1).mp rfl)
  · have hn : ¬j + 1 < cnt m i := fun h => absurd ((hcond _ hc.1).mpr h) (by decide)
    have hcj : cnt m i = j + 1 := by omega
    obtain ⟨hnew, hf⟩ := common st' hm'
    have hk : ∀ q ∈ [Reg64.rsi, .rbp, .r8, .r10, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
    refine ⟨hpc', hi1, hi2, (hm'.regs .rdi _ hdi).trans (eval_ptr rfl 512), (hm'.regs .rdx _ hdx).trans hR.r12,
      (hm'.regs .r11 _ h11).trans ((hld 112 (by decide)).trans hR.cst.c112),
      (hm'.regs .r12 _ h12).trans ((hld 120 (by decide)).trans hR.w120), (hk .r13 (by simp)).trans hR.r13,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hR.fix hf (fun q hq => .inr (hLA q (hXl q hq))) (hk .rbp (by simp)) hm'.df (hm'.kept hwf),
      cst_keep hpre hR.cst hf (fun q hq => .inr (.inr (.inr (.inl (hLA q (hXl q hq)))))),
      tf_keep hpre hR.tf hf (fun q hq => .inr (.inr (.inl (hLA q (hXl q hq))))), ?_, ?_⟩
    · rw [hcj]
      refine (hR.frame.trans hf).mono fun q hq => ?_
      rcases hq with hq | hq
      · exact fr_mono (by omega) hq
      · have := hXl q hq
        exact .inl ⟨by omega, by omega⟩
    · rw [hcj]
      exact prog_step hpre hx hR.done hf (fun q hq => (hXl q hq).1) hnew

end

def Mo (m : MachineData) (i : Nat) : Nat := (eOf m - i) * (Wn m + 3)

theorem mo_succ {m : MachineData} {i : Nat} (hi : i < eOf m) : Mo m i = Mo m (i + 1) + (Wn m + 3) := by
  unfold Mo
  rw [show eOf m - i = (eOf m - (i + 1)) + 1 by omega, Nat.succ_mul]

section
variable [XHostV]

/-- **The entry**: the prologue; no tasks and the exit, or the first task's head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) :
    Eventually (stepX) (fun st => OH k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hsp1, hbp1⟩, hdi1⟩, hsi1⟩, hdx1⟩, hsv1⟩, hww1⟩, hrg1⟩ := hok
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
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 768) = _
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
  -- What stays as at the entry: the closure, `chunk`.
  have cK := hpre.cK
  have pK := hpre.pK
  have cP := hpre.cP
  have c0 := hpre.cNw
  have p0 := hpre.pNw
  unfold Apart at cK pK cP
  unfold NoWrap at c0 p0
  have hcl1 : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hcp1 : word st1.data.dmem (cpOf m) = word m.dmem (cpOf m) :=
    keepW hf1 (by omega) fun p hp => by have := hX1 p hp; omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 800), (clOf m, 56), (cpOf m, 8)] (fun _ => 0) 0
  have a1 : Apart (G m) 800 (clOf m) 56 := by unfold Apart; omega
  have a2 : Apart (G m) 800 (cpOf m) 8 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, ⟨hpre.pMap.of_kept hk1, hpre.pNw⟩, trivial⟩
    (by simp [EP, a1, a2, hpre.cP])
  have hl1 : ∀ o, o + 8 ≤ 56 → (Sym.load 1 o 8).eval EP = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hl2 : (Sym.load 2 0 8).eval EP = Cw m := by
    show EP.load 2 0 8 = _
    rw [load_eq (r := 2) rfl (hpre.pMap.of_kept hk1) (by decide), BitVec.add_zero, hcp1]
    rfl
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [800, 56, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show EP.load 1 16 8 = EP.base 2 + BitVec.ofInt 64 0
      rw [show EP.load 1 16 8 = _ from hl1 16 (by decide), Env.base_eq (b := cpOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := G m) (n := 800) rfl]; omega
  have hld : ∀ o, o + 8 ≤ 800 → (Sym.load 0 o 8).eval EP = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hok0 := wP_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hok0
  obtain ⟨⟨hbp0, hww0⟩, hrg0⟩ := hok0
  have hokr := wP_r
  simp only [Bool.and_eq_true, beq_iff_eq] at hokr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rsi', rdi'⟩, rdx'⟩, rsp'⟩, rbp'⟩, r8'⟩, r10'⟩, rbx'⟩, r11'⟩, r12'⟩, r13'⟩, r14'⟩ := hokr
  have hokm := wP_m
  simp only [Bool.and_eq_true, beq_iff_eq] at hokm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨m32, m40⟩, m48⟩, m56⟩, m64⟩, m72⟩, m80⟩, m112⟩, wwm⟩, rgm⟩ := hokm
  have hs : sOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b → (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  -- The saves and the return address, past the frame's writes.
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) →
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
  · -- No tasks.
    have hes := (hcond _ hc.1).mp rfl
    have hf := frR hm' hwfP hww0 (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 80, 88)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 88 := fun p hp => inLim (by decide) hp
    refine ⟨hpc', hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ hbp0) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun p hp => .inr ?_, fun i h1 h2 => absurd h2 (by omega)⟩
    rw [inRange_iff (show NoWrap (T m) 880 by unfold NoWrap; omega)]
    rcases hp with hp | hp
    · have := hX1 p hp; omega
    · have := hX p hp; omega
  · -- The first task's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hv := hpre.vB (sOf m) (Nat.le_refl _) hlt
    have hh := hpre.hB (sOf m) (Nat.le_refl _) hlt
    have hL : Ln m < 2 ^ 64 := (Lw m).isLt
    have hHn : Hn m < 2 ^ 64 := (Hw m).isLt
    have hf := frR hm' hwfP wwm (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 32, 88), (0, 112, 120)], (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) → (G m).toNat + 32 ≤ p.toNat ∧ p.toNat < (G m).toNat + 120 :=
      fun p hp => inLim (by decide) hp
    have hsi : m.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) := toN _
    have hw : ∀ o, o + 8 ≤ 800 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 800) (by rw [rgm]; rfl) rfl ho
    have mC : BinOp.apply .mul .W64 (Cw m) (BitVec.ofNat 64 (sOf m)) = BitVec.ofNat 64 (Cn m * sOf m) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
      rfl
    have mW : BinOp.apply .mul .W64 (Ww m) (BitVec.ofNat 64 (sOf m)) = BitVec.ofNat 64 (Wn m * sOf m) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
      rfl
    have e40 : (Sym.load 1 40 8).eval EP = Ww m := hl1 40 (by decide)
    have e8 : (Sym.load 1 8 8).eval EP = Hw m := hl1 8 (by decide)
    have e48 : (Sym.load 1 48 8).eval EP = Lw m := hl1 48 (by decide)
    have e24 : (Sym.load 1 24 8).eval EP = rP m := hl1 24 (by decide)
    have e32 : (Sym.load 1 32 8).eval EP = loP m := hl1 32 (by decide)
    have e0 : (Sym.load 1 0 8).eval EP = hiP m := (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    have esi : (Sym.reg .rsi).eval EP = BitVec.ofNat 64 (sOf m) := hrsi1.trans hsi
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsi _ rsi').trans esi, (hm'.regs .rdi _ rdi').trans (eval_ptr rfl 512),
      (hm'.regs .rdx _ rdx').trans (eval_ptr rfl 384), (hm'.regs .r8 _ r8').trans e40, ?_, ?_,
      (hm'.regs .r11 _ r11').trans e24, ?_, ?_, (hm'.regs .r14 _ r14').trans hl2,
      (hm'.regs .rsp _ rsp').trans (eval_ptr rfl 32),
      hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ rbp') hm'.df (hm'.kept hwfP),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (hf1.trans hf).mono fun p hp => .inr ?_, ?_⟩
    · rw [hm'.regs .r10 _ r10']
      show BinOp.apply .sub .W64 ((Sym.load 1 8 8).eval EP) (BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval EP)
        ((Sym.reg .rsi).eval EP)) = _
      rw [e8, hl2, esi, mC, subW _ hh]
      rfl
    · rw [hm'.regs .rbx _ rbx']
      show BinOp.apply .sub .W64 ((Sym.load 1 48 8).eval EP) (BinOp.apply .mul .W64 ((Sym.load 1 40 8).eval EP)
        ((Sym.reg .rsi).eval EP)) = _
      rw [e48, e40, esi, mW, subW _ hv]
      rfl
    · rw [hm'.regs .r12 _ r12']
      show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval EP) ((Sym.reg .rsi).eval EP)) (BitVec.ofNat 64 7))
        ((Sym.load 1 0 8).eval EP)) = _
      rw [hl2, esi, mC, shl7, e0, lt64 (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold hiB
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .r13 _ r13']
      show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (BinOp.apply .mul .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .rsi).eval EP)) (BitVec.ofNat 64 7))
        ((Sym.load 1 32 8).eval EP)) = _
      rw [e40, esi, mW, shl7, e32, lt64 (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold loB
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hw 32 (by decide), m32]
      show BinOp.apply .shl .W64 ((Sym.load 1 40 8).eval EP) (BitVec.ofNat 64 7) = _
      rw [e40, shl7]
      rfl
    · rw [hw 40 (by decide), m40]
      show BinOp.apply .shl .W64 ((Sym.load 2 0 8).eval EP) (BitVec.ofNat 64 7) = _
      rw [hl2, shl7]
      rfl
    · rw [hw 48 (by decide), m48]; exact hl2
    · rw [hw 56 (by decide), m56]; exact e48
    · rw [hw 64 (by decide), m64]; exact e40
    · rw [hw 72 (by decide), m72]; exact e8
    · rw [hw 80 (by decide), m80]; exact hrdx1
    · rw [hw 112 (by decide), m112]; exact e24
    · rcases hp with hp | hp
      · have := hX1 p hp; omega
      · have := hX p hp; omega
    · intro i' h1 h2 j' hj
      obtain rfl : i' = sOf m := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.not_lt_zero] at hj

/-- **The contract on the tasks' own elements**: placed anywhere, the task folds its chunks' elements,
`lo + r * (lo + hi)`, reading and writing of `lows` only those. -/
theorem specR {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf k) PreR PostR := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun hO => ?_) fun hX => exit hp hpre st hX
  refine Sym.loop (Q := Ret m) (fun n st => (∃ i, OH k m i st ∧ n = Mo m i) ∨
      (∃ i j, IH k m i j st ∧ n = Mo m i - 1 - j) ∨ (∃ i, TE k m i st ∧ n = Mo m i - (Wn m + 2)))
    (fun n st hI => ?_) (.inl ⟨_, hO, rfl⟩)
  rcases hI with ⟨i, hO, rfl⟩ | ⟨i, j, hI, rfl⟩ | ⟨i, hT, rfl⟩
  · have hm := mo_succ hO.lt
    exact Eventually.mono (ohead hp hpre st hO) fun st' h => .inr (h.elim
      (fun hI => ⟨_, by omega, .inr (.inl ⟨i, 0, hI, rfl⟩)⟩) fun hT => ⟨_, by omega, .inr (.inr ⟨i, hT, rfl⟩)⟩)
  · have hm := mo_succ hI.lt
    have hcl := cnt_le hpre hI.ge hI.lt
    have hj := hI.jl
    exact Eventually.bind (icall hp hmul hpre st hI) fun st1 h1 => Eventually.bind (mcall hp hred hpre st1 h1)
      fun st2 h2 => Eventually.mono (iback hp hpre st2 h2) fun st3 h3 => .inr (h3.elim
        (fun hI' => ⟨_, by omega, .inr (.inl ⟨i, j + 1, hI', rfl⟩)⟩) fun hT => ⟨_, by omega, .inr (.inr ⟨i, hT, rfl⟩)⟩)
  · have hm := mo_succ hT.lt
    exact Eventually.bind (tail hp hpre st hT) fun st' h => h.elim
      (fun hO' => .done _ (.inr ⟨_, by omega, .inl ⟨i + 1, hO', rfl⟩⟩)) fun hX => Eventually.mono (exit hp hpre st' hX)
        fun _ h => .inl h

/-- The whole of `lows` gives its owned elements. -/
theorem Pre.toR {m : MachineData} (h : Pre m) : PreR m := by
  have l0 := h.lNw
  unfold NoWrap at l0
  have hL : lo1 m ≤ Ln m := Nat.min_le_right _ _
  have lK := h.lK
  unfold Apart at lK
  refine ⟨h.vB, h.hB, h.kLo, h.kMap, h.kNw, h.cMap, h.cNw, h.pMap, h.pNw, ?_, h.lNw, h.hMap, h.hNw, h.rMap, h.rNw,
    h.lAl, h.rAl, h.tMap, h.tNw, h.t0, h.t1, h.cK, h.pK, h.cP, by omega, h.hK, h.rK, h.tK, h.lH, h.lR, h.lT⟩
  by_cases h0 : lo0 m < Ln m
  · have e : (loE m (lo0 m)).toNat = (loP m).toNat + 128 * lo0 m := by
      unfold loE; rw [toNat_add_ofNat _ _ (by omega)]
    exact mapped_sub h.lMap h.lNw (by rw [e]; omega) (by rw [e]; omega)
  · intro i hi
    omega

/-- The owned elements' postcondition gives the whole's. -/
theorem PostR.toPost {m m' : MachineData} (h : Pre m) (hq : PostR m m') : Post m m' := by
  refine ⟨hq.1, hq.2.1.mono fun p hp => ?_, hq.2.2⟩
  rcases hp with hp | hp
  · refine .inl ?_
    have l0 := h.lNw
    unfold NoWrap at l0
    have hL : lo1 m ≤ Ln m := Nat.min_le_right _ _
    by_cases h0 : lo0 m < Ln m
    · have e : (loE m (lo0 m)).toNat = (loP m).toNat + 128 * lo0 m := by
        unfold loE; rw [toNat_add_ofNat _ _ (by omega)]
      have hn := lo_nw h.toR
      unfold NoWrap at hn
      rw [inRange_iff hn, e] at hp
      rw [inRange_iff l0]
      omega
    · unfold InRange at hp
      omega
  · exact .inr hp

/-- **The contract**: placed anywhere, the task folds its chunks' elements, `lo + r * (lo + hi)`. -/
theorem spec {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf k) Pre Post :=
  fun m hpre => Eventually.mono (specR hp hmul hred m hpre.toR) fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.toPost hpre⟩

end

end

end X86.Pilot.FoldStateTask
