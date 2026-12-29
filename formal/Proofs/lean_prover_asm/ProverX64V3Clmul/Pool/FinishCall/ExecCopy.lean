module

public import ProverX64V3Clmul.Pool.FinishCall.ExecScan
public meta import ProverX64V3Clmul.Pool.FinishCall.ExecScan
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# The count pass's head in `segments::run`, run by the symbolic executor (x86-64)

After the fixups' dispatch (`L608`, directive `3849`), `run` clears `IN_TASK` and copies the
segments' count arrays' addresses into a new buffer (the `Vec` the count pass's closure holds):

- `kH` (`3849`): `IN_TASK` cleared; no segment, to `L636` (`3927`) with the dangling pointer `8`;
  else `__rust_alloc(8 L, 8)`, returning to `3860`;
- `kA` (`3860`): a null block, to `L815` (`4967`, `handle_alloc_error`); else the copy: fewer than
  four segments or the block overlapping the outputs, the scalar copy (`L629`, `3879`); else the
  vector copy, sixteen at a time (`L623`, `4265`) or four (`L627`, `4316`);
- `kR` (`L629`), `kR1` (`L631`, `3892`): the remainder, one at a time; `kR4` (`L634`, `3907`): four at
  a time; `kV16` (`L623`), `kV4` (`L627`): the vector loops; each to `L636` (`3927`) when done.
- `kE` (`L815`): `handle_alloc_error`.

The copy's walks run with region 0 `run`'s frame (read-only), region 1 the `IN_TASK` byte
(read-only), region 2 the outputs' words a step reads (read-only), region 3 the buffer's words it
writes.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (keepsAll)
open ProverX64V3Clmul.Pool.FinishCall.Fix (topoL)

@[expose] public section

/-- The copy's cuts. -/
def copyCuts : List Nat := [3860, 3879, 3892, 3907, 3927, 4265, 4316, 4967]

/-- `x + y * s`. -/
def addMul (x y : Reg64) (s : Nat) : Sym := .bin .add .W64 (.reg x) (.bin .mul .W64 (.reg y) (.lit s))

/-- The chain's cuts: `POOL`'s test (`3965`), the inline scan (`L662`, `4070`), `IN_TASK` set
(`L843`, `5191`), `TOPOLOGY` not initialized (`L713`, `4452`). -/
def chainCuts : List Nat := [3965, 4070, 5191, 4452]

/-- At `L636`: region 0 the frame, region 1 `IN_TASK` (the frame's word at `64`), region 2
`TOPOLOGY` (read-only), region 3 the run's state's words `32` and `40` (the frame's word at `120`
plus `32`): the counts' address and their count. -/
def chainS : SState := initRo [2, 3] [2456, 1, 20, 16] [(.rsp, .ptr 0 8)] [(topoL, 2)] []
  [(.load 0 72 8, 1, 0), (.load 0 128 8, 3, -32)]

/-- At `L608`: the frame, `IN_TASK` (RAX). -/
def copyH : SState := initRo [] [2456, 1] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]

/-- After `__rust_alloc`: the frame. -/
def copyA : SState := initRo [0] [2456] [(.rsp, .ptr 0 8)]

/-- At `L629`: the frame, `IN_TASK` (the frame's word at `64`). -/
def copyR : SState := initRo [0, 1] [2456, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 72 8, 1, 0)]

/-- At `L631`: an output's word at `RSI + 8 R8`, the buffer's word at `RAX + 8 RDX`. -/
def copyR1 : SState := initRo [0, 1, 2] [2456, 1, 8, 8] [(.rsp, .ptr 0 8)] [] []
  [(.load 0 72 8, 1, 0), (addMul .rsi .r8 8, 2, 0), (addMul .rax .rdx 8, 3, 0)]

/-- At `L634`: four outputs' words from `RCX - 1752`, four buffer words at `RAX + 8 RDX`. -/
def copyR4 : SState := initRo [0, 1, 2] [2456, 1, 1760, 32] [(.rsp, .ptr 0 8), (.rcx, .ptr 2 1752)] [] []
  [(.load 0 72 8, 1, 0), (addMul .rax .rdx 8, 3, 0)]

/-- At `L623`: sixteen outputs' words from the outputs' base plus `32 + 8 RDI`, sixteen buffer words
from `RSI - 96`. -/
def copyV16 : SState := initRo [0, 1, 2] [2456, 1, 8768, 128] [(.rsp, .ptr 0 8), (.rsi, .ptr 3 96)] [] []
  [(.load 0 72 8, 1, 0), (.bin .add .W64 (.load 0 32 8) (.bin .mul .W64 (.reg .rdi) (.lit 8)), 2, -32)]

/-- At `L627`: four outputs' words from `RSI - 1752`, four buffer words at `RAX + 8 RDX`. -/
def copyV4 : SState := initRo [0, 1, 2] [2456, 1, 1760, 32] [(.rsp, .ptr 0 8), (.rsi, .ptr 2 1752)] [] []
  [(.load 0 72 8, 1, 0), (addMul .rax .rdx 8, 3, 0)]

end

set_option Elab.async false

sym_walk kH := run code cjt copyCuts 3849 copyH
sym_walk kA := run code cjt copyCuts 3860 copyA
sym_walk kR := run code cjt copyCuts 3879 copyR
sym_walk kR1 := run code cjt copyCuts 3892 copyR1
sym_walk kR4 := run code cjt copyCuts 3907 copyR4
sym_walk kV16 := run code cjt copyCuts 4265 copyV16
sym_walk kV4 := run code cjt copyCuts 4316 copyV4
sym_walk kE := run code cjt copyCuts 4967 scanFr
sym_walk kC := run code cjt chainCuts 3927 chainS

@[expose] public section

open ProverX64V3Clmul.Runtime (wroteAt)

/-- The outputs' count `L` (the frame's word at `16`), their base (at `24`). -/
def LS' : Sym := .load 0 24 8
def baseS : Sym := .load 0 32 8

/-- No output (the outputs' end, at `104`, their base). -/
def cNone : SBool := .cmp .eq .W64 (.load 0 32 8) (.load 0 112 8)

theorem kH_eq : run code cjt copyCuts 3849 copyH = some
    [⟨[(cNone, true)], kH.S0, .at 3927⟩,
     ⟨[(cNone, false)], kH.S1, .call ProverAsm.Runtime.rustAllocLabel 3860⟩] := by
  rw [kH]; rfl

/-- The registers the copy's head keeps. -/
def copyKeep : List Reg64 := [.rbx, .rbp, .r12, .r13, .r15]

/-- `IN_TASK` cleared; no output: RAX the dangling pointer `8`, RCX `0`; else `__rust_alloc(8 L, 8)`,
`8 L` in the frame at `312`, R14 `8`. -/
theorem kH_S : kH.S0.reg .rsp = some (.ptr 0 8) ∧ kH.S0.reg .rax = some (.lit 8) ∧
    kH.S0.reg .rcx = some (.lit 0) ∧ kH.S0.mem = [⟨1, 0, 1, .lit 0⟩] ∧ keepsAll kH.S0 copyKeep = true ∧
    kH.S1.reg .rsp = some (.ptr 0 0) ∧ kH.S1.reg .rdi = some (.bin .mul .W64 LS' (.lit 8)) ∧
    kH.S1.reg .rsi = some (.lit 8) ∧ kH.S1.reg .r14 = some (.lit 8) ∧
    kH.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 320, 8, .bin .mul .W64 LS' (.lit 8)⟩, ⟨1, 0, 1, .lit 0⟩] ∧
    keepsAll kH.S1 copyKeep = true := by
  decide +kernel

/-- A null block. -/
def cNull : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- Fewer than four outputs; at least sixteen. -/
def cLt4' : SBool := .cmp .ult .W64 LS' (.lit 4)
def cGe16 : SBool := .not (.cmp .ult .W64 LS' (.lit 16))

/-- The block may overlap the outputs' count words (as `run` tests it). -/
def ovl1 : Sym := .bin .add .W64 (.lit 18446744073709551072) (.bin .add .W64 baseS (.bin .mul .W64 LS' (.lit 584)))
def ovl2 : Sym := .bin .add .W64 baseS (.lit 32)
def cOvl : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 ovl1 (.ite (.cmp .ult .W64 (.reg .rax) ovl1) (.lit 1) (.lit 0)))
    (.bin .merge .W8 ovl2 (.ite (.cmp .ult .W64 ovl2 (.bin .add .W64 (.reg .rax) (.load 0 320 8))) (.lit 1)
      (.lit 0)))) (.lit 0)

theorem kA_eq : run code cjt copyCuts 3860 copyA = some
    [⟨[(cNull, true)], kA.S0, .at 4967⟩, ⟨[(cLt4', true), (cNull, false)], kA.S1, .at 3879⟩,
     ⟨[(cGe16, true), (cOvl, true), (cLt4', false), (cNull, false)], kA.S2, .at 4265⟩,
     ⟨[(cGe16, false), (cOvl, true), (cLt4', false), (cNull, false)], kA.S3, .at 4316⟩,
     ⟨[(cOvl, false), (cLt4', false), (cNull, false)], kA.S4, .at 3879⟩] := by
  rw [kA]; rfl

/-- `L` with its low four, and its low two, bits clear. -/
def mask16 : Sym := .bin .and .W64 LS' (.lit 36028797018963952)
def mask4 : Sym := .bin .and .W64 (.lit 36028797018963964) LS'

/-- At the copy's loops' heads. -/
theorem kA_S : kA.S0.reg .rsp = some (.ptr 0 8) ∧ kA.S0.mem = [] ∧
    kA.S1.reg .rsp = some (.ptr 0 8) ∧ kA.S1.reg .rcx = some (.lit 0) ∧ kA.S1.mem = [] ∧
      keepsAll kA.S1 (.rax :: copyKeep) = true ∧
    kA.S2.reg .rsp = some (.ptr 0 8) ∧ kA.S2.reg .rcx = some mask16 ∧
      kA.S2.reg .rdx = some (.bin .mul .W64 (.bin .shr .W64 LS' (.lit 4)) (.lit 1168)) ∧
      kA.S2.reg .rsi = some (.bin .add .W64 (.lit 96) (.reg .rax)) ∧ kA.S2.reg .rdi = some (.lit 0) ∧
      kA.S2.mem = [] ∧ keepsAll kA.S2 (.rax :: copyKeep) = true ∧
    kA.S3.reg .rsp = some (.ptr 0 8) ∧ kA.S3.reg .rcx = some mask4 ∧ kA.S3.reg .rdx = some (.lit 0) ∧
      kA.S3.reg .rsi = some (.bin .add .W64 (.lit 1784) baseS) ∧ kA.S3.mem = [] ∧
      keepsAll kA.S3 (.rax :: copyKeep) = true ∧
    kA.S4.reg .rsp = some (.ptr 0 8) ∧ kA.S4.reg .rcx = some (.lit 0) ∧ kA.S4.mem = [] ∧
      keepsAll kA.S4 (.rax :: copyKeep) = true := by
  decide +kernel

theorem kE_eq : run code cjt copyCuts 4967 scanFr = some
    [⟨[], kE.S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 4971⟩] := by
  rw [kE]

/-! ## The scalar copy -/

/-- Past the remainder, from `L629`'s start index RCX: fewer than four outputs left. -/
def cRest : SBool :=
  .and (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .rcx) LS') (.lit 18446744073709551612)))
    (.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) LS') (.lit 18446744073709551612)))

/-- No remainder. -/
def cRem0' : SBool := .cmp .eq .W64 (.bin .and .W64 LS' (.lit 3)) (.lit 0)

/-- `IN_TASK`'s byte. -/
def itByte : Sym := .un (.zext .W8) .W32 (.load 1 0 1)

/-- `base + 1784 + 584 x`, the four-at-a-time loop's RCX at output `x`. -/
def r4S (x : Sym) : Sym :=
  .bin .add .W64 (.lit 1784) (.bin .add .W64 baseS (.bin .mul .W64 x (.lit 584)))

theorem kR_eq : run code cjt copyCuts 3879 copyR = some
    [⟨[(cRest, true), (cRem0', true)], kR.S0, .at 3927⟩, ⟨[(cRest, false), (cRem0', true)], kR.S1, .at 3907⟩,
     ⟨[(cRem0', false)], kR.S2, .at 3892⟩] := by
  rw [kR]; rfl

theorem kR_S : kR.S1.reg .rsp = some (.ptr 0 8) ∧ kR.S1.reg .rcx = some (r4S (.reg .rcx)) ∧
      kR.S1.reg .rdx = some (.reg .rcx) ∧ kR.S1.mem = [] ∧ keepsAll kR.S1 (.rax :: copyKeep) = true ∧
    kR.S2.reg .rsp = some (.ptr 0 8) ∧ kR.S2.reg .rdx = some (.reg .rcx) ∧
      kR.S2.reg .rsi = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.bin .mul .W64 (.reg .rcx) (.lit 584)) baseS)) ∧
      kR.S2.reg .rdi = some (.bin .add .W64 (.bin .and .W64 LS' (.lit 3)) (.bin .mul .W64
        (.bin .add .W64 (.bin .and .W64 LS' (.lit 3)) (.bin .mul .W64 (.bin .and .W64 LS' (.lit 3)) (.lit 8)))
        (.lit 8))) ∧
      kR.S2.reg .r8 = some (.lit 0) ∧ kR.S2.mem = [] ∧ keepsAll kR.S2 (.rax :: .rcx :: copyKeep) = true := by
  decide +kernel

/-- `n` outputs' words copied: the writes in region 3, its word `i` output `i`'s word (`584 i` into
region 2). -/
def copyOk (n : Nat) (S : SState) : Bool :=
  ProverX64V3Clmul.Trace.writesIn [3] S &&
    (List.range n).all fun i ↦ wroteAt 3 (8 * i) 8 (.load 2 (584 * i) 8) S.mem

/-- The remainder loop's end. -/
def cR1End : SBool := .not (.cmp .eq .W64 (.reg .rdi) (.bin .add .W64 (.lit 73) (.reg .r8)))

theorem kR1_eq : run code cjt copyCuts 3892 copyR1 = some
    [⟨[(cR1End, true)], kR1.S0, .at 3892⟩, ⟨[(cRest, true), (cR1End, false)], kR1.S1, .at 3927⟩,
     ⟨[(cRest, false), (cR1End, false)], kR1.S2, .at 3907⟩] := by
  rw [kR1]; rfl

theorem kR1_S : kR1.S0.reg .rsp = some (.ptr 0 8) ∧
      kR1.S0.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧
      kR1.S0.reg .r8 = some (.bin .add .W64 (.lit 73) (.reg .r8)) ∧ copyOk 1 kR1.S0 = true ∧
      keepsAll kR1.S0 (.rax :: .rcx :: .rsi :: .rdi :: copyKeep) = true ∧
    kR1.S1.reg .rsp = some (.ptr 0 8) ∧ kR1.S1.reg .rcx = some itByte ∧ copyOk 1 kR1.S1 = true ∧
      keepsAll kR1.S1 (.rax :: copyKeep) = true ∧
    kR1.S2.reg .rsp = some (.ptr 0 8) ∧
      kR1.S2.reg .rcx = some (r4S (.bin .add .W64 (.reg .rdx) (.lit 1))) ∧
      kR1.S2.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧ copyOk 1 kR1.S2 = true ∧
      keepsAll kR1.S2 (.rax :: copyKeep) = true := by
  decide +kernel

/-- The four-at-a-time loop's end. -/
def cR4End : SBool := .not (.cmp .eq .W64 LS' (.bin .add .W64 (.lit 4) (.reg .rdx)))

theorem kR4_eq : run code cjt copyCuts 3907 copyR4 = some
    [⟨[(cR4End, true)], kR4.S0, .at 3907⟩, ⟨[(cR4End, false)], kR4.S1, .at 3927⟩] := by
  rw [kR4]; rfl

theorem kR4_S : kR4.S0.reg .rsp = some (.ptr 0 8) ∧ kR4.S0.reg .rcx = some (.ptr 2 4088) ∧
      kR4.S0.reg .rdx = some (.bin .add .W64 (.lit 4) (.reg .rdx)) ∧ copyOk 4 kR4.S0 = true ∧
      keepsAll kR4.S0 (.rax :: copyKeep) = true ∧
    kR4.S1.reg .rsp = some (.ptr 0 8) ∧ kR4.S1.reg .rcx = some itByte ∧ copyOk 4 kR4.S1 = true ∧
      keepsAll kR4.S1 (.rax :: copyKeep) = true := by
  decide +kernel

/-! ## The vector copy -/

/-- The sixteen-at-a-time loop's end. -/
def cV16End : SBool := .not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 1168) (.reg .rdi)))

/-- All copied (RCX the outputs copied). -/
def cAll : SBool := .cmp .eq .W64 LS' (.reg .rcx)

/-- Fewer than four left. -/
def cLow4 : SBool := .cmp .eq .W8 (.bin .and .W8 (.load 0 24 1) (.lit 12)) (.lit 0)

theorem kV16_eq : run code cjt copyCuts 4265 copyV16 = some
    [⟨[(cV16End, true)], kV16.S0, .at 4265⟩, ⟨[(cAll, true), (cV16End, false)], kV16.S1, .at 3927⟩,
     ⟨[(cLow4, true), (cAll, false), (cV16End, false)], kV16.S2, .at 3879⟩,
     ⟨[(cLow4, false), (cAll, false), (cV16End, false)], kV16.S3, .at 4316⟩] := by
  rw [kV16]; rfl

theorem kV16_S : kV16.S0.reg .rsp = some (.ptr 0 8) ∧ kV16.S0.reg .rsi = some (.ptr 3 224) ∧
      kV16.S0.reg .rdi = some (.bin .add .W64 (.lit 1168) (.reg .rdi)) ∧ copyOk 16 kV16.S0 = true ∧
      keepsAll kV16.S0 (.rax :: .rcx :: .rdx :: copyKeep) = true ∧
    kV16.S1.reg .rsp = some (.ptr 0 8) ∧ kV16.S1.reg .rcx = some itByte ∧ copyOk 16 kV16.S1 = true ∧
      keepsAll kV16.S1 (.rax :: copyKeep) = true ∧
    kV16.S2.reg .rsp = some (.ptr 0 8) ∧ copyOk 16 kV16.S2 = true ∧
      keepsAll kV16.S2 (.rax :: .rcx :: copyKeep) = true ∧
    kV16.S3.reg .rsp = some (.ptr 0 8) ∧ kV16.S3.reg .rcx = some mask4 ∧
      kV16.S3.reg .rdx = some (.reg .rcx) ∧ kV16.S3.reg .rsi = some (r4S (.reg .rcx)) ∧
      copyOk 16 kV16.S3 = true ∧ keepsAll kV16.S3 (.rax :: copyKeep) = true := by
  decide +kernel

/-- The four-at-a-time vector loop's end. -/
def cV4End : SBool := .not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 4) (.reg .rdx)))

theorem kV4_eq : run code cjt copyCuts 4316 copyV4 = some
    [⟨[(cV4End, true)], kV4.S0, .at 4316⟩, ⟨[(cAll, true), (cV4End, false)], kV4.S1, .at 3927⟩,
     ⟨[(cAll, false), (cV4End, false)], kV4.S2, .at 3879⟩] := by
  rw [kV4]; rfl

theorem kV4_S : kV4.S0.reg .rsp = some (.ptr 0 8) ∧ kV4.S0.reg .rsi = some (.ptr 2 4088) ∧
      kV4.S0.reg .rdx = some (.bin .add .W64 (.lit 4) (.reg .rdx)) ∧ copyOk 4 kV4.S0 = true ∧
      keepsAll kV4.S0 (.rax :: .rcx :: copyKeep) = true ∧
    kV4.S1.reg .rsp = some (.ptr 0 8) ∧ kV4.S1.reg .rcx = some itByte ∧ copyOk 4 kV4.S1 = true ∧
      keepsAll kV4.S1 (.rax :: copyKeep) = true ∧
    kV4.S2.reg .rsp = some (.ptr 0 8) ∧ copyOk 4 kV4.S2 = true ∧
      keepsAll kV4.S2 (.rax :: .rcx :: copyKeep) = true := by
  decide +kernel

end

@[expose] public section

/-! ## The environment's chain -/

/-- `IN_TASK` set (RCX its byte). -/
def cItSet : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.reg .rcx)) (.lit 0)).not

/-- `TOPOLOGY` not initialized (region 2). -/
def cTopoC : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not

/-- Fewer than `4097` pcs. -/
def cSmallP : SBool := .cmp .ult .W64 (.load 3 8 8) (.lit 4097)

/-- One thread or none (region 2). -/
def cT1C : SBool :=
  .or (.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))

/-- The task count `⌈P / 4096⌉`. -/
def nTC : Sym := .bin .shr .W64 (.bin .add .W64 (.load 3 8 8) (.lit 4095)) (.lit 12)

/-- What `L636` writes: the task count at `80`, `IN_TASK` set, the chain (`cntLayout`): the `Vec`
at `528` (`L`, the buffer RAX, `L`), the references at `664` and `672`, the closure at `448`, the view
at `1024` (the counts' address, `4096`, `P`), the environment's word at `704`. -/
def chainMem : List Write :=
  [⟨0, 88, 8, nTC⟩, ⟨1, 0, 1, .lit 1⟩, ⟨0, 712, 8, .ptr 0 456⟩, ⟨0, 464, 8, .ptr 0 1032⟩,
    ⟨0, 456, 8, .ptr 0 680⟩, ⟨0, 1048, 8, .load 3 8 8⟩, ⟨0, 1040, 8, .lit 4096⟩, ⟨0, 1032, 8, .load 3 0 8⟩,
    ⟨0, 680, 8, .ptr 0 672⟩, ⟨0, 672, 8, .ptr 0 536⟩, ⟨0, 552, 8, .load 0 24 8⟩, ⟨0, 544, 8, .reg .rax⟩,
    ⟨0, 536, 8, .load 0 24 8⟩]

theorem kC_eq : run code cjt chainCuts 3927 chainS = some
    [⟨[(cItSet, true)], kC.S0, .at 5191⟩, ⟨[(cTopoC, true), (cItSet, false)], kC.S1, .at 4452⟩,
     ⟨[(cSmallP, true), (cTopoC, false), (cItSet, false)], kC.S2, .at 4070⟩,
     ⟨[(cT1C, true), (cSmallP, false), (cTopoC, false), (cItSet, false)], kC.S3, .at 4070⟩,
     ⟨[(cT1C, false), (cSmallP, false), (cTopoC, false), (cItSet, false)], kC.S3, .at 3965⟩] := by
  rw [kC]; rfl

/-- The chain written, R14 `P`, RSP the frame. -/
theorem kC_S : kC.S2.reg .rsp = some (.ptr 0 8) ∧ kC.S2.reg .r14 = some (.load 3 8 8) ∧
    kC.S2.mem = chainMem ∧ ProverX64V3Clmul.Trace.writesIn [0, 1] kC.S2 = true ∧
    kC.S3.reg .rsp = some (.ptr 0 8) ∧ kC.S3.reg .r14 = some (.load 3 8 8) ∧
    kC.S3.mem = chainMem ∧ ProverX64V3Clmul.Trace.writesIn [0, 1] kC.S3 = true := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
