module

public import ProverAsm.Layout.FillJob.Jump.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Jump.Cuts
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Layout.FillJob.Block.Mul
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public meta import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Layout.FillJob.Block.Buf
public meta import ProverAsm.Layout.FillJob.Block.Mul
public meta import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `JUMP`'s block closure: the walks between its cuts (`Layout.FillJob.Jump.Cuts`)

One walk from each cut. Each ends at cuts, at the calls of `clmul`, `OnceLock::initialize` and `F64::inv`, or at
the calls of `panic_bounds_check` and `panic_fmt` (an index out of bounds, an `Op` that is no `JUMP`).

Then each edge between cuts, a walk's leaf at a cut (`edgeOk2`) or a call's return to one (`callOk2`: `clmul`'s
product in RAX and RDX, `F64::inv`'s inverse in RAX, `OnceLock::initialize` writing `TABLES`' 56 bytes), checked
here with the walks' states (`edge_A_B_j`, `j` the leaf's state), under the ghosts `mkσ` gives.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Layout.FillJobJump (code bufOff frameSize)
open ProverAsm.Layout.FillJob.Block (slotOk mulR mkσ ren alNew svIs svKeep)
open ProverAsm.Bus.X64.LayoutTables (untouched)

set_option Elab.async false

@[expose] public section

sym_walk wG0 := run code jt cuts cG0.i cG0.S
sym_walk wZ0 := run code jt cuts cZ0.i cZ0.S
sym_walk wT0 := run code jt cuts cT0.i cT0.S
sym_walk wM0 := run code jt cuts cM0.i cM0.S
sym_walk wI0 := run code jt cuts cI0.i cI0.S
sym_walk wG1 := run code jt cuts cG1.i cG1.S
sym_walk wZ1 := run code jt cuts cZ1.i cZ1.S
sym_walk wT1 := run code jt cuts cT1.i cT1.S
sym_walk wM1 := run code jt cuts cM1.i cM1.S
sym_walk wI1 := run code jt cuts cI1.i cI1.S
sym_walk wG2 := run code jt cuts cG2.i cG2.S
sym_walk wZ2 := run code jt cuts cZ2.i cZ2.S
sym_walk wT2 := run code jt cuts cT2.i cT2.S
sym_walk wM2 := run code jt cuts cM2.i cM2.S
sym_walk wI2 := run code jt cuts cI2.i cI2.S
sym_walk wG3 := run code jt cuts cG3.i cG3.S
sym_walk wZ3 := run code jt cuts cZ3.i cZ3.S
sym_walk wT3 := run code jt cuts cT3.i cT3.S
sym_walk wM3 := run code jt cuts cM3.i cM3.S
sym_walk wI3 := run code jt cuts cI3.i cI3.S
sym_walk wG4 := run code jt cuts cG4.i cG4.S
sym_walk wZ4 := run code jt cuts cZ4.i cZ4.S
sym_walk wT4 := run code jt cuts cT4.i cT4.S
sym_walk wM4 := run code jt cuts cM4.i cM4.S
sym_walk wI4 := run code jt cuts cI4.i cI4.S
sym_walk wG5 := run code jt cuts cG5.i cG5.S
sym_walk wZ5 := run code jt cuts cZ5.i cZ5.S
sym_walk wT5 := run code jt cuts cT5.i cT5.S
sym_walk wM5 := run code jt cuts cM5.i cM5.S
sym_walk wI5 := run code jt cuts cI5.i cI5.S
sym_walk wG6 := run code jt cuts cG6.i cG6.S
sym_walk wZ6 := run code jt cuts cZ6.i cZ6.S
sym_walk wT6 := run code jt cuts cT6.i cT6.S
sym_walk wM6 := run code jt cuts cM6.i cM6.S
sym_walk wI6 := run code jt cuts cI6.i cI6.S
sym_walk wG7 := run code jt cuts cG7.i cG7.S
sym_walk wZ7 := run code jt cuts cZ7.i cZ7.S
sym_walk wT7 := run code jt cuts cT7.i cT7.S
sym_walk wM7 := run code jt cuts cM7.i cM7.S
sym_walk wI7 := run code jt cuts cI7.i cI7.S
sym_walk wZ8 := run code jt cuts cZ8.i cZ8.S
sym_walk wG8 := run code jt cuts cG8.i cG8.S
sym_walk wT8 := run code jt cuts cT8.i cT8.S
sym_walk wM8 := run code jt cuts cM8.i cM8.S
sym_walk wI8 := run code jt cuts cI8.i cI8.S
sym_walk wC0 := run code jt cuts cC0.i cC0.S
sym_walk wC1 := run code jt cuts cC1.i cC1.S
sym_walk wC2 := run code jt cuts cC2.i cC2.S
sym_walk wC3 := run code jt cuts cC3.i cC3.S
sym_walk wC4 := run code jt cuts cC4.i cC4.S
sym_walk wC5 := run code jt cuts cC5.i cC5.S
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wO := run code jt cuts cO.i cO.S
sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wV := run code jt cuts cV.i cV.S
sym_walk wB := run code jt cuts cB.i cB.S
sym_walk wW := run code jt cuts cW.i cW.S

/-! ## The edges -/

theorem edge_cG0_cI1_0 :
    callOk2 (mkσ edgeCap [] cG0 cI1 wG0.S0) [] [] cG0 cI1 13 wG0.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cG0_cZ1_2 : edgeOk2 (mkσ edgeCap [] cG0 cZ1 wG0.S2) cG0 cZ1 13 wG0.S2 dirtyAll = true := by decide +kernel
theorem edge_cG0_cT1_5 : edgeOk2 (mkσ edgeCap [] cG0 cT1 wG0.S5) cG0 cT1 13 wG0.S5 dirtyAll = true := by decide +kernel
theorem edge_cG0_cG1_6 : edgeOk2 (mkσ edgeCap [] cG0 cG1 wG0.S6) cG0 cG1 13 wG0.S6 dirtyAll = true := by decide +kernel
theorem edge_cZ0_cG1_0 : edgeOk2 (mkσ edgeCap [] cZ0 cG1 wZ0.S0) cZ0 cG1 13 wZ0.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ0_cI1_1 :
    callOk2 (mkσ edgeCap [] cZ0 cI1 wZ0.S1) [] [] cZ0 cI1 13 wZ0.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cZ0_cZ1_3 : edgeOk2 (mkσ edgeCap [] cZ0 cZ1 wZ0.S3) cZ0 cZ1 13 wZ0.S3 dirtyAll = true := by decide +kernel
theorem edge_cZ0_cT1_6 : edgeOk2 (mkσ edgeCap [] cZ0 cT1 wZ0.S6) cZ0 cT1 13 wZ0.S6 dirtyAll = true := by decide +kernel
theorem edge_cT0_cM0_0 :
    callOk2 (mkσ edgeCap [100, 102] cT0 cM0 wT0.S0) [(.rax, 100), (.rdx, 102)] [] cT0 cM0 13 wT0.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM0_cG1_0 : edgeOk2 (mkσ edgeCap [] cM0 cG1 wM0.S0) cM0 cG1 13 wM0.S0 dirtyAll = true := by decide +kernel
theorem edge_cM0_cI1_1 :
    callOk2 (mkσ edgeCap [] cM0 cI1 wM0.S1) [] [] cM0 cI1 13 wM0.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cM0_cZ1_3 : edgeOk2 (mkσ edgeCap [] cM0 cZ1 wM0.S3) cM0 cZ1 13 wM0.S3 dirtyAll = true := by decide +kernel
theorem edge_cM0_cT1_6 : edgeOk2 (mkσ edgeCap [] cM0 cT1 wM0.S6) cM0 cT1 13 wM0.S6 dirtyAll = true := by decide +kernel
theorem edge_cI0_cZ0_1 : edgeOk2 (mkσ edgeCap [] cI0 cZ0 wI0.S1) cI0 cZ0 13 wI0.S1 dirtyAll = true := by decide +kernel
theorem edge_cI0_cT0_4 : edgeOk2 (mkσ edgeCap [] cI0 cT0 wI0.S4) cI0 cT0 13 wI0.S4 dirtyAll = true := by decide +kernel
theorem edge_cG1_cI2_0 :
    callOk2 (mkσ edgeCap [] cG1 cI2 wG1.S0) [] [] cG1 cI2 13 wG1.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cG1_cZ2_2 : edgeOk2 (mkσ edgeCap [] cG1 cZ2 wG1.S2) cG1 cZ2 13 wG1.S2 dirtyAll = true := by decide +kernel
theorem edge_cG1_cT2_5 : edgeOk2 (mkσ edgeCap [] cG1 cT2 wG1.S5) cG1 cT2 13 wG1.S5 dirtyAll = true := by decide +kernel
theorem edge_cG1_cG2_6 : edgeOk2 (mkσ edgeCap [] cG1 cG2 wG1.S6) cG1 cG2 13 wG1.S6 dirtyAll = true := by decide +kernel
theorem edge_cZ1_cG2_0 : edgeOk2 (mkσ edgeCap [] cZ1 cG2 wZ1.S0) cZ1 cG2 13 wZ1.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ1_cI2_1 :
    callOk2 (mkσ edgeCap [] cZ1 cI2 wZ1.S1) [] [] cZ1 cI2 13 wZ1.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cZ1_cZ2_3 : edgeOk2 (mkσ edgeCap [] cZ1 cZ2 wZ1.S3) cZ1 cZ2 13 wZ1.S3 dirtyAll = true := by decide +kernel
theorem edge_cZ1_cT2_6 : edgeOk2 (mkσ edgeCap [] cZ1 cT2 wZ1.S6) cZ1 cT2 13 wZ1.S6 dirtyAll = true := by decide +kernel
theorem edge_cT1_cM1_0 :
    callOk2 (mkσ edgeCap [100, 102] cT1 cM1 wT1.S0) [(.rax, 100), (.rdx, 102)] [] cT1 cM1 13 wT1.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM1_cG2_0 : edgeOk2 (mkσ edgeCap [] cM1 cG2 wM1.S0) cM1 cG2 13 wM1.S0 dirtyAll = true := by decide +kernel
theorem edge_cM1_cI2_1 :
    callOk2 (mkσ edgeCap [] cM1 cI2 wM1.S1) [] [] cM1 cI2 13 wM1.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cM1_cZ2_3 : edgeOk2 (mkσ edgeCap [] cM1 cZ2 wM1.S3) cM1 cZ2 13 wM1.S3 dirtyAll = true := by decide +kernel
theorem edge_cM1_cT2_6 : edgeOk2 (mkσ edgeCap [] cM1 cT2 wM1.S6) cM1 cT2 13 wM1.S6 dirtyAll = true := by decide +kernel
theorem edge_cI1_cZ1_1 : edgeOk2 (mkσ edgeCap [] cI1 cZ1 wI1.S1) cI1 cZ1 13 wI1.S1 dirtyAll = true := by decide +kernel
theorem edge_cI1_cT1_4 : edgeOk2 (mkσ edgeCap [] cI1 cT1 wI1.S4) cI1 cT1 13 wI1.S4 dirtyAll = true := by decide +kernel
theorem edge_cG2_cI3_0 :
    callOk2 (mkσ edgeCap [] cG2 cI3 wG2.S0) [] [] cG2 cI3 13 wG2.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cG2_cZ3_2 : edgeOk2 (mkσ edgeCap [] cG2 cZ3 wG2.S2) cG2 cZ3 13 wG2.S2 dirtyAll = true := by decide +kernel
theorem edge_cG2_cT3_5 : edgeOk2 (mkσ edgeCap [] cG2 cT3 wG2.S5) cG2 cT3 13 wG2.S5 dirtyAll = true := by decide +kernel
theorem edge_cG2_cG3_6 : edgeOk2 (mkσ edgeCap [] cG2 cG3 wG2.S6) cG2 cG3 13 wG2.S6 dirtyAll = true := by decide +kernel
theorem edge_cZ2_cG3_0 : edgeOk2 (mkσ edgeCap [] cZ2 cG3 wZ2.S0) cZ2 cG3 13 wZ2.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ2_cI3_1 :
    callOk2 (mkσ edgeCap [] cZ2 cI3 wZ2.S1) [] [] cZ2 cI3 13 wZ2.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cZ2_cZ3_3 : edgeOk2 (mkσ edgeCap [] cZ2 cZ3 wZ2.S3) cZ2 cZ3 13 wZ2.S3 dirtyAll = true := by decide +kernel
theorem edge_cZ2_cT3_6 : edgeOk2 (mkσ edgeCap [] cZ2 cT3 wZ2.S6) cZ2 cT3 13 wZ2.S6 dirtyAll = true := by decide +kernel
theorem edge_cT2_cM2_0 :
    callOk2 (mkσ edgeCap [100, 102] cT2 cM2 wT2.S0) [(.rax, 100), (.rdx, 102)] [] cT2 cM2 13 wT2.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM2_cG3_0 : edgeOk2 (mkσ edgeCap [] cM2 cG3 wM2.S0) cM2 cG3 13 wM2.S0 dirtyAll = true := by decide +kernel
theorem edge_cM2_cI3_1 :
    callOk2 (mkσ edgeCap [] cM2 cI3 wM2.S1) [] [] cM2 cI3 13 wM2.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cM2_cZ3_3 : edgeOk2 (mkσ edgeCap [] cM2 cZ3 wM2.S3) cM2 cZ3 13 wM2.S3 dirtyAll = true := by decide +kernel
theorem edge_cM2_cT3_6 : edgeOk2 (mkσ edgeCap [] cM2 cT3 wM2.S6) cM2 cT3 13 wM2.S6 dirtyAll = true := by decide +kernel
theorem edge_cI2_cZ2_1 : edgeOk2 (mkσ edgeCap [] cI2 cZ2 wI2.S1) cI2 cZ2 13 wI2.S1 dirtyAll = true := by decide +kernel
theorem edge_cI2_cT2_4 : edgeOk2 (mkσ edgeCap [] cI2 cT2 wI2.S4) cI2 cT2 13 wI2.S4 dirtyAll = true := by decide +kernel
theorem edge_cG3_cI4_0 :
    callOk2 (mkσ edgeCap [] cG3 cI4 wG3.S0) [] [] cG3 cI4 13 wG3.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cG3_cZ4_2 : edgeOk2 (mkσ edgeCap [] cG3 cZ4 wG3.S2) cG3 cZ4 13 wG3.S2 dirtyAll = true := by decide +kernel
theorem edge_cG3_cT4_5 : edgeOk2 (mkσ edgeCap [] cG3 cT4 wG3.S5) cG3 cT4 13 wG3.S5 dirtyAll = true := by decide +kernel
theorem edge_cG3_cG4_6 : edgeOk2 (mkσ edgeCap [] cG3 cG4 wG3.S6) cG3 cG4 13 wG3.S6 dirtyAll = true := by decide +kernel
theorem edge_cZ3_cG4_0 : edgeOk2 (mkσ edgeCap [] cZ3 cG4 wZ3.S0) cZ3 cG4 13 wZ3.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ3_cI4_1 :
    callOk2 (mkσ edgeCap [] cZ3 cI4 wZ3.S1) [] [] cZ3 cI4 13 wZ3.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cZ3_cZ4_3 : edgeOk2 (mkσ edgeCap [] cZ3 cZ4 wZ3.S3) cZ3 cZ4 13 wZ3.S3 dirtyAll = true := by decide +kernel
theorem edge_cZ3_cT4_6 : edgeOk2 (mkσ edgeCap [] cZ3 cT4 wZ3.S6) cZ3 cT4 13 wZ3.S6 dirtyAll = true := by decide +kernel
theorem edge_cT3_cM3_0 :
    callOk2 (mkσ edgeCap [100, 102] cT3 cM3 wT3.S0) [(.rax, 100), (.rdx, 102)] [] cT3 cM3 13 wT3.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM3_cG4_0 : edgeOk2 (mkσ edgeCap [] cM3 cG4 wM3.S0) cM3 cG4 13 wM3.S0 dirtyAll = true := by decide +kernel
theorem edge_cM3_cI4_1 :
    callOk2 (mkσ edgeCap [] cM3 cI4 wM3.S1) [] [] cM3 cI4 13 wM3.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cM3_cZ4_3 : edgeOk2 (mkσ edgeCap [] cM3 cZ4 wM3.S3) cM3 cZ4 13 wM3.S3 dirtyAll = true := by decide +kernel
theorem edge_cM3_cT4_6 : edgeOk2 (mkσ edgeCap [] cM3 cT4 wM3.S6) cM3 cT4 13 wM3.S6 dirtyAll = true := by decide +kernel
theorem edge_cI3_cZ3_1 : edgeOk2 (mkσ edgeCap [] cI3 cZ3 wI3.S1) cI3 cZ3 13 wI3.S1 dirtyAll = true := by decide +kernel
theorem edge_cI3_cT3_4 : edgeOk2 (mkσ edgeCap [] cI3 cT3 wI3.S4) cI3 cT3 13 wI3.S4 dirtyAll = true := by decide +kernel
theorem edge_cG4_cC3_0 : edgeOk2 (mkσ edgeCap [] cG4 cC3 wG4.S0) cG4 cC3 13 wG4.S0 dirtyAll = true := by decide +kernel
theorem edge_cG4_cC2_1 : edgeOk2 (mkσ edgeCap [] cG4 cC2 wG4.S1) cG4 cC2 13 wG4.S1 dirtyAll = true := by decide +kernel
theorem edge_cZ4_cC3_0 : edgeOk2 (mkσ edgeCap [] cZ4 cC3 wZ4.S0) cZ4 cC3 13 wZ4.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ4_cC2_1 : edgeOk2 (mkσ edgeCap [] cZ4 cC2 wZ4.S1) cZ4 cC2 13 wZ4.S1 dirtyAll = true := by decide +kernel
theorem edge_cT4_cM4_0 :
    callOk2 (mkσ edgeCap [100, 102] cT4 cM4 wT4.S0) [(.rax, 100), (.rdx, 102)] [] cT4 cM4 13 wT4.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM4_cC3_0 : edgeOk2 (mkσ edgeCap [] cM4 cC3 wM4.S0) cM4 cC3 13 wM4.S0 dirtyAll = true := by decide +kernel
theorem edge_cM4_cC2_1 : edgeOk2 (mkσ edgeCap [] cM4 cC2 wM4.S1) cM4 cC2 13 wM4.S1 dirtyAll = true := by decide +kernel
theorem edge_cI4_cZ4_1 : edgeOk2 (mkσ edgeCap [] cI4 cZ4 wI4.S1) cI4 cZ4 13 wI4.S1 dirtyAll = true := by decide +kernel
theorem edge_cI4_cT4_4 : edgeOk2 (mkσ edgeCap [] cI4 cT4 wI4.S4) cI4 cT4 13 wI4.S4 dirtyAll = true := by decide +kernel
theorem edge_cG5_cI6_0 :
    callOk2 (mkσ edgeCap [] cG5 cI6 wG5.S0) [] [] cG5 cI6 13 wG5.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cG5_cZ6_2 : edgeOk2 (mkσ edgeCap [] cG5 cZ6 wG5.S2) cG5 cZ6 13 wG5.S2 dirtyAll = true := by decide +kernel
theorem edge_cG5_cT6_5 : edgeOk2 (mkσ edgeCap [] cG5 cT6 wG5.S5) cG5 cT6 13 wG5.S5 dirtyAll = true := by decide +kernel
theorem edge_cG5_cG6_6 : edgeOk2 (mkσ edgeCap [] cG5 cG6 wG5.S6) cG5 cG6 13 wG5.S6 dirtyAll = true := by decide +kernel
theorem edge_cZ5_cG6_0 : edgeOk2 (mkσ edgeCap [] cZ5 cG6 wZ5.S0) cZ5 cG6 13 wZ5.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ5_cI6_1 :
    callOk2 (mkσ edgeCap [] cZ5 cI6 wZ5.S1) [] [] cZ5 cI6 13 wZ5.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cZ5_cZ6_3 : edgeOk2 (mkσ edgeCap [] cZ5 cZ6 wZ5.S3) cZ5 cZ6 13 wZ5.S3 dirtyAll = true := by decide +kernel
theorem edge_cZ5_cT6_6 : edgeOk2 (mkσ edgeCap [] cZ5 cT6 wZ5.S6) cZ5 cT6 13 wZ5.S6 dirtyAll = true := by decide +kernel
theorem edge_cT5_cM5_0 :
    callOk2 (mkσ edgeCap [100, 102] cT5 cM5 wT5.S0) [(.rax, 100), (.rdx, 102)] [] cT5 cM5 13 wT5.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM5_cG6_0 : edgeOk2 (mkσ edgeCap [] cM5 cG6 wM5.S0) cM5 cG6 13 wM5.S0 dirtyAll = true := by decide +kernel
theorem edge_cM5_cI6_1 :
    callOk2 (mkσ edgeCap [] cM5 cI6 wM5.S1) [] [] cM5 cI6 13 wM5.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cM5_cZ6_3 : edgeOk2 (mkσ edgeCap [] cM5 cZ6 wM5.S3) cM5 cZ6 13 wM5.S3 dirtyAll = true := by decide +kernel
theorem edge_cM5_cT6_6 : edgeOk2 (mkσ edgeCap [] cM5 cT6 wM5.S6) cM5 cT6 13 wM5.S6 dirtyAll = true := by decide +kernel
theorem edge_cI5_cZ5_1 : edgeOk2 (mkσ edgeCap [] cI5 cZ5 wI5.S1) cI5 cZ5 13 wI5.S1 dirtyAll = true := by decide +kernel
theorem edge_cI5_cT5_4 : edgeOk2 (mkσ edgeCap [] cI5 cT5 wI5.S4) cI5 cT5 13 wI5.S4 dirtyAll = true := by decide +kernel
theorem edge_cG6_cI7_0 :
    callOk2 (mkσ edgeCap [] cG6 cI7 wG6.S0) [] [] cG6 cI7 13 wG6.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cG6_cZ7_2 : edgeOk2 (mkσ edgeCap [] cG6 cZ7 wG6.S2) cG6 cZ7 13 wG6.S2 dirtyAll = true := by decide +kernel
theorem edge_cG6_cT7_5 : edgeOk2 (mkσ edgeCap [] cG6 cT7 wG6.S5) cG6 cT7 13 wG6.S5 dirtyAll = true := by decide +kernel
theorem edge_cG6_cG7_6 : edgeOk2 (mkσ edgeCap [] cG6 cG7 wG6.S6) cG6 cG7 13 wG6.S6 dirtyAll = true := by decide +kernel
theorem edge_cZ6_cG7_0 : edgeOk2 (mkσ edgeCap [] cZ6 cG7 wZ6.S0) cZ6 cG7 13 wZ6.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ6_cI7_1 :
    callOk2 (mkσ edgeCap [] cZ6 cI7 wZ6.S1) [] [] cZ6 cI7 13 wZ6.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cZ6_cZ7_3 : edgeOk2 (mkσ edgeCap [] cZ6 cZ7 wZ6.S3) cZ6 cZ7 13 wZ6.S3 dirtyAll = true := by decide +kernel
theorem edge_cZ6_cT7_6 : edgeOk2 (mkσ edgeCap [] cZ6 cT7 wZ6.S6) cZ6 cT7 13 wZ6.S6 dirtyAll = true := by decide +kernel
theorem edge_cT6_cM6_0 :
    callOk2 (mkσ edgeCap [100, 102] cT6 cM6 wT6.S0) [(.rax, 100), (.rdx, 102)] [] cT6 cM6 13 wT6.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM6_cG7_0 : edgeOk2 (mkσ edgeCap [] cM6 cG7 wM6.S0) cM6 cG7 13 wM6.S0 dirtyAll = true := by decide +kernel
theorem edge_cM6_cI7_1 :
    callOk2 (mkσ edgeCap [] cM6 cI7 wM6.S1) [] [] cM6 cI7 13 wM6.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cM6_cZ7_3 : edgeOk2 (mkσ edgeCap [] cM6 cZ7 wM6.S3) cM6 cZ7 13 wM6.S3 dirtyAll = true := by decide +kernel
theorem edge_cM6_cT7_6 : edgeOk2 (mkσ edgeCap [] cM6 cT7 wM6.S6) cM6 cT7 13 wM6.S6 dirtyAll = true := by decide +kernel
theorem edge_cI6_cZ6_1 : edgeOk2 (mkσ edgeCap [] cI6 cZ6 wI6.S1) cI6 cZ6 13 wI6.S1 dirtyAll = true := by decide +kernel
theorem edge_cI6_cT6_4 : edgeOk2 (mkσ edgeCap [] cI6 cT6 wI6.S4) cI6 cT6 13 wI6.S4 dirtyAll = true := by decide +kernel
theorem edge_cG7_cI8_0 :
    callOk2 (mkσ edgeCap [] cG7 cI8 wG7.S0) [] [] cG7 cI8 13 wG7.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cG7_cZ8_2 : edgeOk2 (mkσ edgeCap [] cG7 cZ8 wG7.S2) cG7 cZ8 13 wG7.S2 dirtyAll = true := by decide +kernel
theorem edge_cG7_cT8_5 : edgeOk2 (mkσ edgeCap [] cG7 cT8 wG7.S5) cG7 cT8 13 wG7.S5 dirtyAll = true := by decide +kernel
theorem edge_cG7_cG8_6 : edgeOk2 (mkσ edgeCap [] cG7 cG8 wG7.S6) cG7 cG8 13 wG7.S6 dirtyAll = true := by decide +kernel
theorem edge_cZ7_cG8_0 : edgeOk2 (mkσ edgeCap [] cZ7 cG8 wZ7.S0) cZ7 cG8 13 wZ7.S0 dirtyAll = true := by decide +kernel
theorem edge_cZ7_cI8_1 :
    callOk2 (mkσ edgeCap [] cZ7 cI8 wZ7.S1) [] [] cZ7 cI8 13 wZ7.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cZ7_cZ8_3 : edgeOk2 (mkσ edgeCap [] cZ7 cZ8 wZ7.S3) cZ7 cZ8 13 wZ7.S3 dirtyAll = true := by decide +kernel
theorem edge_cZ7_cT8_6 : edgeOk2 (mkσ edgeCap [] cZ7 cT8 wZ7.S6) cZ7 cT8 13 wZ7.S6 dirtyAll = true := by decide +kernel
theorem edge_cT7_cM7_0 :
    callOk2 (mkσ edgeCap [100, 102] cT7 cM7 wT7.S0) [(.rax, 100), (.rdx, 102)] [] cT7 cM7 13 wT7.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM7_cG8_0 : edgeOk2 (mkσ edgeCap [] cM7 cG8 wM7.S0) cM7 cG8 13 wM7.S0 dirtyAll = true := by decide +kernel
theorem edge_cM7_cI8_1 :
    callOk2 (mkσ edgeCap [] cM7 cI8 wM7.S1) [] [] cM7 cI8 13 wM7.S1 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cM7_cZ8_3 : edgeOk2 (mkσ edgeCap [] cM7 cZ8 wM7.S3) cM7 cZ8 13 wM7.S3 dirtyAll = true := by decide +kernel
theorem edge_cM7_cT8_6 : edgeOk2 (mkσ edgeCap [] cM7 cT8 wM7.S6) cM7 cT8 13 wM7.S6 dirtyAll = true := by decide +kernel
theorem edge_cI7_cZ7_1 : edgeOk2 (mkσ edgeCap [] cI7 cZ7 wI7.S1) cI7 cZ7 13 wI7.S1 dirtyAll = true := by decide +kernel
theorem edge_cI7_cT7_4 : edgeOk2 (mkσ edgeCap [] cI7 cT7 wI7.S4) cI7 cT7 13 wI7.S4 dirtyAll = true := by decide +kernel
theorem edge_cZ8_cV_0 :
    callOk2 (mkσ edgeCap [100] cZ8 cV wZ8.S0) [(.rax, 100)] [] cZ8 cV 10 wZ8.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cZ8_cR_1 : edgeOk2 (mkσ edgeCap [] cZ8 cR wZ8.S1) cZ8 cR 10 wZ8.S1 dirtyAll = true := by
  decide +kernel
theorem key_cZ8_cR_1 : keysOk (mkσ edgeCap [] cZ8 cR wZ8.S1) = true := by decide +kernel
theorem edge_cZ8_cV_2 :
    callOk2 (mkσ edgeCap [100] cZ8 cV wZ8.S2) [(.rax, 100)] [] cZ8 cV 10 wZ8.S2 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cZ8_cR_3 : edgeOk2 (mkσ edgeCap [] cZ8 cR wZ8.S3) cZ8 cR 10 wZ8.S3 dirtyAll = true := by
  decide +kernel
theorem key_cZ8_cR_3 : keysOk (mkσ edgeCap [] cZ8 cR wZ8.S3) = true := by decide +kernel
theorem edge_cG8_cV_0 :
    callOk2 (mkσ edgeCap [100] cG8 cV wG8.S0) [(.rax, 100)] [] cG8 cV 10 wG8.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cG8_cR_1 : edgeOk2 (mkσ edgeCap [] cG8 cR wG8.S1) cG8 cR 10 wG8.S1 dirtyAll = true := by
  decide +kernel
theorem key_cG8_cR_1 : keysOk (mkσ edgeCap [] cG8 cR wG8.S1) = true := by decide +kernel
theorem edge_cG8_cV_2 :
    callOk2 (mkσ edgeCap [100] cG8 cV wG8.S2) [(.rax, 100)] [] cG8 cV 10 wG8.S2 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cG8_cR_3 : edgeOk2 (mkσ edgeCap [] cG8 cR wG8.S3) cG8 cR 10 wG8.S3 dirtyAll = true := by
  decide +kernel
theorem key_cG8_cR_3 : keysOk (mkσ edgeCap [] cG8 cR wG8.S3) = true := by decide +kernel
theorem edge_cT8_cM8_0 :
    callOk2 (mkσ edgeCap [100, 102] cT8 cM8 wT8.S0) [(.rax, 100), (.rdx, 102)] [] cT8 cM8 13 wT8.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM8_cV_0 :
    callOk2 (mkσ edgeCap [100] cM8 cV wM8.S0) [(.rax, 100)] [] cM8 cV 10 wM8.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM8_cR_1 : edgeOk2 (mkσ edgeCap [] cM8 cR wM8.S1) cM8 cR 10 wM8.S1 dirtyAll = true := by
  decide +kernel
theorem key_cM8_cR_1 : keysOk (mkσ edgeCap [] cM8 cR wM8.S1) = true := by decide +kernel
theorem edge_cM8_cV_2 :
    callOk2 (mkσ edgeCap [100] cM8 cV wM8.S2) [(.rax, 100)] [] cM8 cV 10 wM8.S2 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM8_cR_3 : edgeOk2 (mkσ edgeCap [] cM8 cR wM8.S3) cM8 cR 10 wM8.S3 dirtyAll = true := by
  decide +kernel
theorem key_cM8_cR_3 : keysOk (mkσ edgeCap [] cM8 cR wM8.S3) = true := by decide +kernel
theorem edge_cI8_cZ8_1 : edgeOk2 (mkσ edgeCap [] cI8 cZ8 wI8.S1) cI8 cZ8 13 wI8.S1 dirtyAll = true := by decide +kernel
theorem edge_cI8_cT8_4 : edgeOk2 (mkσ edgeCap [] cI8 cT8 wI8.S4) cI8 cT8 13 wI8.S4 dirtyAll = true := by decide +kernel
theorem edge_cC0_cC1_0 : edgeOk2 (mkσ edgeCap [] cC0 cC1 wC0.S0) cC0 cC1 13 wC0.S0 dirtyAll = true := by decide +kernel
theorem edge_cC1_cI0_0 :
    callOk2 (mkσ edgeCap [] cC1 cI0 wC1.S0) [] [] cC1 cI0 13 wC1.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cC1_cZ0_2 : edgeOk2 (mkσ edgeCap [] cC1 cZ0 wC1.S2) cC1 cZ0 13 wC1.S2 dirtyAll = true := by decide +kernel
theorem edge_cC1_cT0_5 : edgeOk2 (mkσ edgeCap [] cC1 cT0 wC1.S5) cC1 cT0 13 wC1.S5 dirtyAll = true := by decide +kernel
theorem edge_cC1_cG0_6 : edgeOk2 (mkσ edgeCap [] cC1 cG0 wC1.S6) cC1 cG0 13 wC1.S6 dirtyAll = true := by decide +kernel
theorem edge_cC2_cC3_0 : edgeOk2 (mkσ edgeCap [] cC2 cC3 wC2.S0) cC2 cC3 13 wC2.S0 dirtyAll = true := by decide +kernel
theorem edge_cC3_cC5_0 : edgeOk2 (mkσ edgeCap [] cC3 cC5 wC3.S0) cC3 cC5 13 wC3.S0 dirtyAll = true := by decide +kernel
theorem edge_cC3_cC4_1 : edgeOk2 (mkσ edgeCap [] cC3 cC4 wC3.S1) cC3 cC4 13 wC3.S1 dirtyAll = true := by decide +kernel
theorem edge_cC4_cC5_0 : edgeOk2 (mkσ edgeCap [] cC4 cC5 wC4.S0) cC4 cC5 13 wC4.S0 dirtyAll = true := by decide +kernel
theorem edge_cC5_cI5_0 :
    callOk2 (mkσ edgeCap [] cC5 cI5 wC5.S0) [] [] cC5 cI5 13 wC5.S0 dirtyAll [(5, 0, 56)] [] = true := by
  decide +kernel
theorem edge_cC5_cZ5_2 : edgeOk2 (mkσ edgeCap [] cC5 cZ5 wC5.S2) cC5 cZ5 13 wC5.S2 dirtyAll = true := by decide +kernel
theorem edge_cC5_cT5_5 : edgeOk2 (mkσ edgeCap [] cC5 cT5 wC5.S5) cC5 cT5 13 wC5.S5 dirtyAll = true := by decide +kernel
theorem edge_cC5_cG5_6 : edgeOk2 (mkσ edgeCap [] cC5 cG5 wC5.S6) cC5 cG5 13 wC5.S6 dirtyAll = true := by decide +kernel
theorem edge_cR_cO_3 : edgeOk2 (mkσ edgeCap [] cR cO wR.S3) cR cO 12 wR.S3 dirtyAll = true := by decide +kernel
theorem edge_cO_cC1_1 : edgeOk2 (mkσ edgeCap [] cO cC1 wO.S1) cO cC1 13 wO.S1 dirtyAll = true := by decide +kernel
theorem edge_cO_cC0_2 : edgeOk2 (mkσ edgeCap [] cO cC0 wO.S2) cO cC0 13 wO.S2 dirtyAll = true := by decide +kernel
theorem edge_c0_cE_0 : edgeOk2 (mkσ edgeCap [] c0 cE w0.S0) c0 cE 10 w0.S0 dirtyAll = true := by decide +kernel
theorem edge_c0_cW_1 :
    callOk2 (mkσ edgeCap [] c0 cW w0.S1) [] [] c0 cW 10 w0.S1 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_c0_cR_2 : edgeOk2 (mkσ edgeCap [] c0 cR w0.S2) c0 cR 10 w0.S2 dirtyAll = true := by
  decide +kernel
theorem key_c0_cR_2 : keysOk (mkσ edgeCap [] c0 cR w0.S2) = true := by decide +kernel
theorem edge_cV_cB_0 : edgeOk2 (mkσ edgeCap [] cV cB wV.S0) cV cB 10 wV.S0 dirtyAll = true := by decide +kernel
theorem edge_cB_cE_0 : edgeOk2 (mkσ edgeCap [] cB cE wB.S0) cB cE 10 wB.S0 dirtyAll = true := by decide +kernel
theorem edge_cB_cB_0 : edgeOk2 (mkσ edgeCap [] cB cB wB.S0) cB cB 10 wB.S0 dirtyAll = true := by decide +kernel
theorem edge_cB_cB_1 : edgeOk2 (mkσ edgeCap [] cB cB wB.S1) cB cB 10 wB.S1 dirtyAll = true := by decide +kernel
theorem edge_cB_cE_1 : edgeOk2 (mkσ edgeCap [] cB cE wB.S1) cB cE 10 wB.S1 dirtyAll = true := by decide +kernel
theorem edge_cW_cE_0 : edgeOk2 (mkσ edgeCap [] cW cE wW.S0) cW cE 10 wW.S0 dirtyAll = true := by decide +kernel

/-! ## The row loop's leaves: their ghosts and writes (`Jump.RowStepsC`) -/

theorem sv_cC0 : svIs (mkσ edgeCap [] cC0 cC1 wC0.S0) [(112, .load 12 8 4), (201, .load 12 12 4),
    (101, cellS (.var 101)), (35, cellS (.var 101))] = true := by decide +kernel
theorem kp_cC0 : svKeep (mkσ edgeCap [] cC0 cC1 wC0.S0) (rowG ++ [200, 113, 114, 115] ++ 17 :: keepG) = true := by
  decide +kernel
theorem wb_cC0 : writesWithin wC0.S0 [(0, 8, bufOff + 8)] = true := by decide +kernel

theorem sv_cC2 : svIs (mkσ edgeCap [] cC2 cC3 wC2.S0) [(106, cellS (.var 112)), (35, cellS (.var 112))] = true := by
  decide +kernel
theorem kp_cC2 : svKeep (mkσ edgeCap [] cC2 cC3 wC2.S0)
    (rowG ++ [200, 101, 112, 113, 114, 115, 201, 205, 206, 207, 208, 209, 228] ++ 17 :: keepG) = true := by
  decide +kernel
theorem wb_cC2 : writesWithin wC2.S0 [(0, 8, bufOff + 8)] = true := by decide +kernel

theorem sv_cC4 : svIs (mkσ edgeCap [] cC4 cC5 wC4.S0) [(101, cellS (.var 115)), (35, cellS (.var 115))] = true := by
  decide +kernel
theorem kp_cC4 : svKeep (mkσ edgeCap [] cC4 cC5 wC4.S0)
    (rowG ++ [200, 112, 113, 114, 115, 201, 205, 206, 207, 208, 209, 227, 228] ++ 17 :: keepG) = true := by
  decide +kernel
theorem wb_cC4 : writesWithin wC4.S0 [(0, 8, bufOff + 8)] = true := by decide +kernel


/-! ## The panic blocks (`Jump.StepKit`) -/

sym_walk wS931 := run code jt [] 931 stopS
sym_walk wS943 := run code jt [] 943 stopS
sym_walk wP897 := run code jt cuts 897 wO.S0

/-- The `Op`'s load's leaf at `panic_fmt`'s block does not read the return address. -/
theorem wO0_free : stFree none wO.S0 = true := by decide +kernel

/-! ## The backward pass's leaves: their ghosts and writes (`Jump.BackSteps`) -/

/-- Row `RSI - 1`'s word in column `W`, and its condition (column `5`). -/
abbrev xW : Sym := .loadx 0 3416 (.bin .mul .W64 (.var 106) (.lit 8)) 8
abbrev xC : Sym := .loadx 0 1624 (.bin .mul .W64 (.var 106) (.lit 8)) 8

/-- RSI less one. -/
abbrev rsiS : Sym := .bin .sub .W64 (.var 106) (.lit 1)

theorem wB_writes : (writesWithin wB.S0 [(0, 0, frameSize + 8)] && writesWithin wB.S1 [(0, 0, frameSize + 8)] &&
    writesWithin wV.S0 [(0, 0, frameSize + 8)]) = true := by decide +kernel

theorem wB_slots : ((List.range 33).all (slotOk wB.S0.mem 0 3416 (.var 106) (.lit 0)) &&
    (List.range 33).all (slotOk wB.S1.mem 0 3416 (.var 106) (mulR 9 xW (.var 100)))) = true := by decide +kernel

theorem wB_untouched : (untouched wB.S0 0 352 3064 && untouched wB.S0 0 3680 256 && untouched wB.S1 0 352 3064 &&
    untouched wB.S1 0 3680 256 && untouched wV.S0 0 352 3584) = true := by decide +kernel

theorem σB0 : (svKeep (mkσ edgeCap [] cB cB wB.S0) (17 :: keepG) && svKeep (mkσ edgeCap [] cB cE wB.S0) (17 :: keepG) &&
    svIs (mkσ edgeCap [] cB cB wB.S0) [(106, rsiS), (100, .var 100)]) = true := by decide +kernel

theorem σB1 : (svKeep (mkσ edgeCap [] cB cB wB.S1) (17 :: keepG) && svKeep (mkσ edgeCap [] cB cE wB.S1) (17 :: keepG) &&
    svIs (mkσ edgeCap [] cB cB wB.S1) [(106, rsiS), (100, mulR 9 (.var 100) xC)]) = true := by decide +kernel

theorem σV : svIs (mkσ edgeCap [] cV cB wV.S0)
    (((17 :: keepG).erase 103).map (fun x => (x, .var x)) ++ [(103, .var 217), (106, .var 220), (100, .var 100)]) =
      true := by decide +kernel

/-! ## The head's leaf at the `Op`'s load (`Jump.RowStepsR`) -/

/-- RAX and RCX plus RDX the `Op`'s address, RSI the row's, RCX the program's buffer, RDX `48 pc`, R13 the `pc`. -/
theorem sv_cR_cO : svIs (mkσ edgeCap [] cR cO wR.S3) [(34, keyOp), (100, keyOp), (106, keyRow), (101, .load 3 0 8),
    (102, mkBin .shl .W64 (triS (.load 11 0 4)) (.lit 4)), (113, .load 11 0 4)] = true := by decide +kernel
theorem kp_cR_cO : svKeep (mkσ edgeCap [] cR cO wR.S3) ([27, 28, 32, 33, 220, 225] ++ 17 :: keepG) = true := by
  decide +kernel
theorem wb_cR_cO : writesWithin wR.S3 [(0, 8, bufOff + 8)] = true := by decide +kernel
/-- The head's leaves at `panic_bounds_check`'s block: RSP the frame's. -/
theorem rsp_wR : (wR.S0.reg .rsp == some (.ptr 0 8) && wR.S1.reg .rsp == some (.ptr 0 8) &&
    wR.S2.reg .rsp == some (.ptr 0 8)) = true := by decide +kernel

/-! ## The start's leaves (`Jump.StartSteps`) -/

theorem c0_E : (writesWithin w0.S0 [(0, 0, frameSize + 8)] && untouched w0.S0 0 352 3584 &&
    svKeep (mkσ edgeCap [] c0 cE w0.S0) (17 :: keepG)) = true := by decide +kernel

/-- RCX less R14: the trace's rows from `32 t`. -/
abbrev nS : Sym := .bin .sub .W64 (.var 101) (.var 114)

/-- The block's row count at `c0`'s guard, `min (nRows - 32 t) (32(%rsp))`. -/
abbrev lenS : Sym := .ite (.not (.cmp .ult .W64 nS (.var 204))) (.var 204) nS

/-- The block's row count the head keeps (225): `min 32 (min (height - 32 t) (nRows - 32 t))`. -/
abbrev lenS' : Sym :=
  .ite (.not (.cmp .ult .W64 (.ite (.cmp .ult .W64 (.bin .add .W64 (.var 203) (.var 202))
      (.bin .add .W64 (.var 203) (.var 101))) (.bin .add .W64 (.var 203) (.var 202))
      (.bin .add .W64 (.var 203) (.var 101))) (.lit 32))) (.lit 32)
    (.ite (.cmp .ult .W64 (.bin .add .W64 (.var 203) (.var 202)) (.bin .add .W64 (.var 203) (.var 101)))
      (.bin .add .W64 (.var 203) (.var 202)) (.bin .add .W64 (.var 203) (.var 101)))

theorem c0_R : (writesWithin w0.S2 [(0, 0, frameSize + 8)] && untouched w0.S2 0 352 3584 &&
    svKeep (mkσ edgeCap [] c0 cR w0.S2) (17 :: keepG) &&
    svIs (mkσ edgeCap [] c0 cR w0.S2) [(27, .lit 0), (28, .lit 1), (220, lenS), (225, lenS')]) = true := by decide +kernel

/-! ## The lookups' leaves: their ghosts and writes (`Jump.RowStepsL`)

`lk_cX_n`: the leaf `n` of `cX`'s walk at a lookup's cut keeps the ghosts `ren R` and gives the ghosts `X`, its new
regions' keys the edge's (`alNew`), its writes below the buffer; at a call, RSP the frame's base. `st_cX`: the
leaves at a panic block, RSP the frame's. -/

theorem lk_cG0_0 : svIs (mkσ edgeCap [] cG0 cI1 wG0.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG0 cI1 wG0.S0) [(209, (.load 13 0 8))] = true ∧ wG0.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG0.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG0_2 : svIs (mkσ edgeCap [] cG0 cZ1 wG0.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG0 cZ1 wG0.S2) [(35, (zKey (.var 115))), (209, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG0 cZ1 wG0.S2) cZ1 = true ∧
    writesWithin wG0.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG0_5 : svIs (mkσ edgeCap [] cG0 cT1 wG0.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG0 cT1 wG0.S5) [(35, (zKey (lo16 (.var 115)))), (36, (tKey (hi16 (.var 115)))), (209, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG0 cT1 wG0.S5) cT1 = true ∧
    writesWithin wG0.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG0_6 : svIs (mkσ edgeCap [] cG0 cG1 wG0.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG0 cG1 wG0.S6) [(35, (gKey (.var 115))), (209, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG0 cG1 wG0.S6) cG1 = true ∧
    writesWithin wG0.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cG0 : wG0.S1.reg .rsp = some (.ptr 0 8) ∧ wG0.S3.reg .rsp = some (.ptr 0 8) ∧ wG0.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cZ0_0 : svIs (mkσ edgeCap [] cZ0 cG1 wZ0.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ0 cG1 wZ0.S0) [(35, (gKey (.var 115))), (209, (.load 13 0 8)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cZ0 cG1 wZ0.S0) cG1 = true ∧
    writesWithin wZ0.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ0_1 : svIs (mkσ edgeCap [] cZ0 cI1 wZ0.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ0 cI1 wZ0.S1) [(209, (.load 13 0 8))] = true ∧ wZ0.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ0.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ0_3 : svIs (mkσ edgeCap [] cZ0 cZ1 wZ0.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ0 cZ1 wZ0.S3) [(35, (zKey (.var 115))), (209, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ0 cZ1 wZ0.S3) cZ1 = true ∧
    writesWithin wZ0.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ0_6 : svIs (mkσ edgeCap [] cZ0 cT1 wZ0.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ0 cT1 wZ0.S6) [(35, (zKey (lo16 (.var 115)))), (36, (tKey (hi16 (.var 115)))), (209, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ0 cT1 wZ0.S6) cT1 = true ∧
    writesWithin wZ0.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cZ0 : wZ0.S2.reg .rsp = some (.ptr 0 8) ∧ wZ0.S4.reg .rsp = some (.ptr 0 8) ∧ wZ0.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cM0_0 : svIs (mkσ edgeCap [] cM0 cG1 wM0.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM0 cG1 wM0.S0) [(35, (gKey (.var 115))), (209, (redS (.var 100) (.var 102))), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cM0 cG1 wM0.S0) cG1 = true ∧
    writesWithin wM0.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM0_1 : svIs (mkσ edgeCap [] cM0 cI1 wM0.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM0 cI1 wM0.S1) [(209, (redS (.var 100) (.var 102)))] = true ∧ wM0.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM0.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM0_3 : svIs (mkσ edgeCap [] cM0 cZ1 wM0.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM0 cZ1 wM0.S3) [(35, (zKey (.var 115))), (209, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM0 cZ1 wM0.S3) cZ1 = true ∧
    writesWithin wM0.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM0_6 : svIs (mkσ edgeCap [] cM0 cT1 wM0.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM0 cT1 wM0.S6) [(35, (zKey (lo16 (.var 115)))), (36, (tKey (hi16 (.var 115)))), (209, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM0 cT1 wM0.S6) cT1 = true ∧
    writesWithin wM0.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cM0 : wM0.S2.reg .rsp = some (.ptr 0 8) ∧ wM0.S4.reg .rsp = some (.ptr 0 8) ∧ wM0.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI0_1 : svIs (mkσ edgeCap [] cI0 cZ0 wI0.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI0 cZ0 wI0.S1) [(35, (zKey (.var 113)))] = true ∧ alNew (mkσ edgeCap [] cI0 cZ0 wI0.S1) cZ0 = true ∧
    writesWithin wI0.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI0_4 : svIs (mkσ edgeCap [] cI0 cT0 wI0.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI0 cT0 wI0.S4) [(35, (zKey (lo16 (.var 113)))), (36, (tKey (hi16 (.var 113))))] = true ∧ alNew (mkσ edgeCap [] cI0 cT0 wI0.S4) cT0 = true ∧
    writesWithin wI0.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI0 : wI0.S0.reg .rsp = some (.ptr 0 8) ∧ wI0.S2.reg .rsp = some (.ptr 0 8) ∧ wI0.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cG1_0 : svIs (mkσ edgeCap [] cG1 cI2 wG1.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG1 cI2 wG1.S0) [(208, (.load 13 0 8))] = true ∧ wG1.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG1.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG1_2 : svIs (mkσ edgeCap [] cG1 cZ2 wG1.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG1 cZ2 wG1.S2) [(35, (zKey (.var 114))), (208, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG1 cZ2 wG1.S2) cZ2 = true ∧
    writesWithin wG1.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG1_5 : svIs (mkσ edgeCap [] cG1 cT2 wG1.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG1 cT2 wG1.S5) [(35, (zKey (lo16 (.var 114)))), (36, (tKey (hi16 (.var 114)))), (208, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG1 cT2 wG1.S5) cT2 = true ∧
    writesWithin wG1.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG1_6 : svIs (mkσ edgeCap [] cG1 cG2 wG1.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG1 cG2 wG1.S6) [(35, (gKey (.var 114))), (208, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG1 cG2 wG1.S6) cG2 = true ∧
    writesWithin wG1.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cG1 : wG1.S1.reg .rsp = some (.ptr 0 8) ∧ wG1.S3.reg .rsp = some (.ptr 0 8) ∧ wG1.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cZ1_0 : svIs (mkσ edgeCap [] cZ1 cG2 wZ1.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ1 cG2 wZ1.S0) [(35, (gKey (.var 114))), (208, (.load 13 0 8)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cZ1 cG2 wZ1.S0) cG2 = true ∧
    writesWithin wZ1.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ1_1 : svIs (mkσ edgeCap [] cZ1 cI2 wZ1.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ1 cI2 wZ1.S1) [(208, (.load 13 0 8))] = true ∧ wZ1.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ1.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ1_3 : svIs (mkσ edgeCap [] cZ1 cZ2 wZ1.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ1 cZ2 wZ1.S3) [(35, (zKey (.var 114))), (208, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ1 cZ2 wZ1.S3) cZ2 = true ∧
    writesWithin wZ1.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ1_6 : svIs (mkσ edgeCap [] cZ1 cT2 wZ1.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ1 cT2 wZ1.S6) [(35, (zKey (lo16 (.var 114)))), (36, (tKey (hi16 (.var 114)))), (208, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ1 cT2 wZ1.S6) cT2 = true ∧
    writesWithin wZ1.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cZ1 : wZ1.S2.reg .rsp = some (.ptr 0 8) ∧ wZ1.S4.reg .rsp = some (.ptr 0 8) ∧ wZ1.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cM1_0 : svIs (mkσ edgeCap [] cM1 cG2 wM1.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM1 cG2 wM1.S0) [(35, (gKey (.var 114))), (208, (redS (.var 100) (.var 102))), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cM1 cG2 wM1.S0) cG2 = true ∧
    writesWithin wM1.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM1_1 : svIs (mkσ edgeCap [] cM1 cI2 wM1.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM1 cI2 wM1.S1) [(208, (redS (.var 100) (.var 102)))] = true ∧ wM1.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM1.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM1_3 : svIs (mkσ edgeCap [] cM1 cZ2 wM1.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM1 cZ2 wM1.S3) [(35, (zKey (.var 114))), (208, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM1 cZ2 wM1.S3) cZ2 = true ∧
    writesWithin wM1.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM1_6 : svIs (mkσ edgeCap [] cM1 cT2 wM1.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM1 cT2 wM1.S6) [(35, (zKey (lo16 (.var 114)))), (36, (tKey (hi16 (.var 114)))), (208, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM1 cT2 wM1.S6) cT2 = true ∧
    writesWithin wM1.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cM1 : wM1.S2.reg .rsp = some (.ptr 0 8) ∧ wM1.S4.reg .rsp = some (.ptr 0 8) ∧ wM1.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI1_1 : svIs (mkσ edgeCap [] cI1 cZ1 wI1.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI1 cZ1 wI1.S1) [(35, (zKey (.var 115)))] = true ∧ alNew (mkσ edgeCap [] cI1 cZ1 wI1.S1) cZ1 = true ∧
    writesWithin wI1.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI1_4 : svIs (mkσ edgeCap [] cI1 cT1 wI1.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI1 cT1 wI1.S4) [(35, (zKey (lo16 (.var 115)))), (36, (tKey (hi16 (.var 115))))] = true ∧ alNew (mkσ edgeCap [] cI1 cT1 wI1.S4) cT1 = true ∧
    writesWithin wI1.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI1 : wI1.S0.reg .rsp = some (.ptr 0 8) ∧ wI1.S2.reg .rsp = some (.ptr 0 8) ∧ wI1.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cG2_0 : svIs (mkσ edgeCap [] cG2 cI3 wG2.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG2 cI3 wG2.S0) [(207, (.load 13 0 8))] = true ∧ wG2.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG2.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG2_2 : svIs (mkσ edgeCap [] cG2 cZ3 wG2.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG2 cZ3 wG2.S2) [(35, (zKey (.var 112))), (207, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG2 cZ3 wG2.S2) cZ3 = true ∧
    writesWithin wG2.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG2_5 : svIs (mkσ edgeCap [] cG2 cT3 wG2.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG2 cT3 wG2.S5) [(35, (zKey (lo16 (.var 112)))), (36, (tKey (hi16 (.var 112)))), (207, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG2 cT3 wG2.S5) cT3 = true ∧
    writesWithin wG2.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG2_6 : svIs (mkσ edgeCap [] cG2 cG3 wG2.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG2 cG3 wG2.S6) [(35, (gKey (.var 112))), (207, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG2 cG3 wG2.S6) cG3 = true ∧
    writesWithin wG2.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cG2 : wG2.S1.reg .rsp = some (.ptr 0 8) ∧ wG2.S3.reg .rsp = some (.ptr 0 8) ∧ wG2.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cZ2_0 : svIs (mkσ edgeCap [] cZ2 cG3 wZ2.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ2 cG3 wZ2.S0) [(35, (gKey (.var 112))), (207, (.load 13 0 8)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cZ2 cG3 wZ2.S0) cG3 = true ∧
    writesWithin wZ2.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ2_1 : svIs (mkσ edgeCap [] cZ2 cI3 wZ2.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ2 cI3 wZ2.S1) [(207, (.load 13 0 8))] = true ∧ wZ2.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ2.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ2_3 : svIs (mkσ edgeCap [] cZ2 cZ3 wZ2.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ2 cZ3 wZ2.S3) [(35, (zKey (.var 112))), (207, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ2 cZ3 wZ2.S3) cZ3 = true ∧
    writesWithin wZ2.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ2_6 : svIs (mkσ edgeCap [] cZ2 cT3 wZ2.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ2 cT3 wZ2.S6) [(35, (zKey (lo16 (.var 112)))), (36, (tKey (hi16 (.var 112)))), (207, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ2 cT3 wZ2.S6) cT3 = true ∧
    writesWithin wZ2.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cZ2 : wZ2.S2.reg .rsp = some (.ptr 0 8) ∧ wZ2.S4.reg .rsp = some (.ptr 0 8) ∧ wZ2.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cM2_0 : svIs (mkσ edgeCap [] cM2 cG3 wM2.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM2 cG3 wM2.S0) [(35, (gKey (.var 112))), (207, (redS (.var 100) (.var 102))), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cM2 cG3 wM2.S0) cG3 = true ∧
    writesWithin wM2.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM2_1 : svIs (mkσ edgeCap [] cM2 cI3 wM2.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM2 cI3 wM2.S1) [(207, (redS (.var 100) (.var 102)))] = true ∧ wM2.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM2.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM2_3 : svIs (mkσ edgeCap [] cM2 cZ3 wM2.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM2 cZ3 wM2.S3) [(35, (zKey (.var 112))), (207, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM2 cZ3 wM2.S3) cZ3 = true ∧
    writesWithin wM2.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM2_6 : svIs (mkσ edgeCap [] cM2 cT3 wM2.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM2 cT3 wM2.S6) [(35, (zKey (lo16 (.var 112)))), (36, (tKey (hi16 (.var 112)))), (207, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM2 cT3 wM2.S6) cT3 = true ∧
    writesWithin wM2.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cM2 : wM2.S2.reg .rsp = some (.ptr 0 8) ∧ wM2.S4.reg .rsp = some (.ptr 0 8) ∧ wM2.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI2_1 : svIs (mkσ edgeCap [] cI2 cZ2 wI2.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI2 cZ2 wI2.S1) [(35, (zKey (.var 114)))] = true ∧ alNew (mkσ edgeCap [] cI2 cZ2 wI2.S1) cZ2 = true ∧
    writesWithin wI2.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI2_4 : svIs (mkσ edgeCap [] cI2 cT2 wI2.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI2 cT2 wI2.S4) [(35, (zKey (lo16 (.var 114)))), (36, (tKey (hi16 (.var 114))))] = true ∧ alNew (mkσ edgeCap [] cI2 cT2 wI2.S4) cT2 = true ∧
    writesWithin wI2.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI2 : wI2.S0.reg .rsp = some (.ptr 0 8) ∧ wI2.S2.reg .rsp = some (.ptr 0 8) ∧ wI2.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cG3_0 : svIs (mkσ edgeCap [] cG3 cI4 wG3.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG3 cI4 wG3.S0) [(206, (.load 13 0 8))] = true ∧ wG3.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG3.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG3_2 : svIs (mkσ edgeCap [] cG3 cZ4 wG3.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 201), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 201), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG3 cZ4 wG3.S2) [(35, (zKey (.var 201))), (206, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG3 cZ4 wG3.S2) cZ4 = true ∧
    writesWithin wG3.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG3_5 : svIs (mkσ edgeCap [] cG3 cT4 wG3.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG3 cT4 wG3.S5) [(35, (zKey (lo16 (.var 201)))), (36, (tKey (hi16 (.var 201)))), (206, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG3 cT4 wG3.S5) cT4 = true ∧
    writesWithin wG3.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG3_6 : svIs (mkσ edgeCap [] cG3 cG4 wG3.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 201), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG3 cG4 wG3.S6) [(35, (gKey (.var 201))), (206, (.load 13 0 8)), (100, (.load 7 40 8))] = true ∧ alNew (mkσ edgeCap [] cG3 cG4 wG3.S6) cG4 = true ∧
    writesWithin wG3.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cG3 : wG3.S1.reg .rsp = some (.ptr 0 8) ∧ wG3.S3.reg .rsp = some (.ptr 0 8) ∧ wG3.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cZ3_0 : svIs (mkσ edgeCap [] cZ3 cG4 wZ3.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 201), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ3 cG4 wZ3.S0) [(35, (gKey (.var 201))), (206, (.load 13 0 8)), (100, (.load 7 40 8))] = true ∧ alNew (mkσ edgeCap [] cZ3 cG4 wZ3.S0) cG4 = true ∧
    writesWithin wZ3.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ3_1 : svIs (mkσ edgeCap [] cZ3 cI4 wZ3.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ3 cI4 wZ3.S1) [(206, (.load 13 0 8))] = true ∧ wZ3.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ3.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ3_3 : svIs (mkσ edgeCap [] cZ3 cZ4 wZ3.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 201), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 201), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ3 cZ4 wZ3.S3) [(35, (zKey (.var 201))), (206, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ3 cZ4 wZ3.S3) cZ4 = true ∧
    writesWithin wZ3.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ3_6 : svIs (mkσ edgeCap [] cZ3 cT4 wZ3.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ3 cT4 wZ3.S6) [(35, (zKey (lo16 (.var 201)))), (36, (tKey (hi16 (.var 201)))), (206, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ3 cT4 wZ3.S6) cT4 = true ∧
    writesWithin wZ3.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cZ3 : wZ3.S2.reg .rsp = some (.ptr 0 8) ∧ wZ3.S4.reg .rsp = some (.ptr 0 8) ∧ wZ3.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cM3_0 : svIs (mkσ edgeCap [] cM3 cG4 wM3.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 201), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM3 cG4 wM3.S0) [(35, (gKey (.var 201))), (206, (redS (.var 100) (.var 102))), (100, (.load 7 40 8))] = true ∧ alNew (mkσ edgeCap [] cM3 cG4 wM3.S0) cG4 = true ∧
    writesWithin wM3.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM3_1 : svIs (mkσ edgeCap [] cM3 cI4 wM3.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM3 cI4 wM3.S1) [(206, (redS (.var 100) (.var 102)))] = true ∧ wM3.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM3.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM3_3 : svIs (mkσ edgeCap [] cM3 cZ4 wM3.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 201), (103, 103), (104, 104), (105, 105), (112, 112), (113, 201), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM3 cZ4 wM3.S3) [(35, (zKey (.var 201))), (206, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM3 cZ4 wM3.S3) cZ4 = true ∧
    writesWithin wM3.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM3_6 : svIs (mkσ edgeCap [] cM3 cT4 wM3.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM3 cT4 wM3.S6) [(35, (zKey (lo16 (.var 201)))), (36, (tKey (hi16 (.var 201)))), (206, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM3 cT4 wM3.S6) cT4 = true ∧
    writesWithin wM3.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cM3 : wM3.S2.reg .rsp = some (.ptr 0 8) ∧ wM3.S4.reg .rsp = some (.ptr 0 8) ∧ wM3.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI3_1 : svIs (mkσ edgeCap [] cI3 cZ3 wI3.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI3 cZ3 wI3.S1) [(35, (zKey (.var 112)))] = true ∧ alNew (mkσ edgeCap [] cI3 cZ3 wI3.S1) cZ3 = true ∧
    writesWithin wI3.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI3_4 : svIs (mkσ edgeCap [] cI3 cT3 wI3.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI3 cT3 wI3.S4) [(35, (zKey (lo16 (.var 112)))), (36, (tKey (hi16 (.var 112))))] = true ∧ alNew (mkσ edgeCap [] cI3 cT3 wI3.S4) cT3 = true ∧
    writesWithin wI3.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI3 : wI3.S0.reg .rsp = some (.ptr 0 8) ∧ wI3.S2.reg .rsp = some (.ptr 0 8) ∧ wI3.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cG4_0 : svIs (mkσ edgeCap [] cG4 cC3 wG4.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG4 cC3 wG4.S0) [(35, (.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")), (205, (.load 13 0 8)), (112, (.bin .add .W32 (.var 115) (.var 112))), (101, (.load 6 16 8))] = true ∧ alNew (mkσ edgeCap [] cG4 cC3 wG4.S0) cC3 = true ∧
    writesWithin wG4.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG4_1 : svIs (mkσ edgeCap [] cG4 cC2 wG4.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG4 cC2 wG4.S1) [(35, (.bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (.bin .shr .W32 (.bin .add .W32 (.var 115) (.var 112)) (.lit 16)) (.lit 8)))), (205, (.load 13 0 8)), (112, (.bin .add .W32 (.var 115) (.var 112))), (101, (.load 6 16 8))] = true ∧ alNew (mkσ edgeCap [] cG4 cC2 wG4.S1) cC2 = true ∧
    writesWithin wG4.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ4_0 : svIs (mkσ edgeCap [] cZ4 cC3 wZ4.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ4 cC3 wZ4.S0) [(35, (.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")), (205, (.load 13 0 8)), (112, (.bin .add .W32 (.var 115) (.var 112))), (101, (.load 6 16 8))] = true ∧ alNew (mkσ edgeCap [] cZ4 cC3 wZ4.S0) cC3 = true ∧
    writesWithin wZ4.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ4_1 : svIs (mkσ edgeCap [] cZ4 cC2 wZ4.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ4 cC2 wZ4.S1) [(35, (.bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (.bin .shr .W32 (.bin .add .W32 (.var 115) (.var 112)) (.lit 16)) (.lit 8)))), (205, (.load 13 0 8)), (112, (.bin .add .W32 (.var 115) (.var 112))), (101, (.load 6 16 8))] = true ∧ alNew (mkσ edgeCap [] cZ4 cC2 wZ4.S1) cC2 = true ∧
    writesWithin wZ4.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM4_0 : svIs (mkσ edgeCap [] cM4 cC3 wM4.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (103, 103), (104, 104), (105, 105), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM4 cC3 wM4.S0) [(35, (.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")), (205, (redS (.var 100) (.var 102))), (112, (.bin .add .W32 (.var 115) (.var 112))), (101, (.load 6 16 8))] = true ∧ alNew (mkσ edgeCap [] cM4 cC3 wM4.S0) cC3 = true ∧
    writesWithin wM4.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM4_1 : svIs (mkσ edgeCap [] cM4 cC2 wM4.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (103, 103), (104, 104), (105, 105), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM4 cC2 wM4.S1) [(35, (.bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (.bin .shr .W32 (.bin .add .W32 (.var 115) (.var 112)) (.lit 16)) (.lit 8)))), (205, (redS (.var 100) (.var 102))), (112, (.bin .add .W32 (.var 115) (.var 112))), (101, (.load 6 16 8))] = true ∧ alNew (mkσ edgeCap [] cM4 cC2 wM4.S1) cC2 = true ∧
    writesWithin wM4.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI4_1 : svIs (mkσ edgeCap [] cI4 cZ4 wI4.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 201), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI4 cZ4 wI4.S1) [(35, (zKey (.var 201)))] = true ∧ alNew (mkσ edgeCap [] cI4 cZ4 wI4.S1) cZ4 = true ∧
    writesWithin wI4.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI4_4 : svIs (mkσ edgeCap [] cI4 cT4 wI4.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI4 cT4 wI4.S4) [(35, (zKey (lo16 (.var 201)))), (36, (tKey (hi16 (.var 201))))] = true ∧ alNew (mkσ edgeCap [] cI4 cT4 wI4.S4) cT4 = true ∧
    writesWithin wI4.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI4 : wI4.S0.reg .rsp = some (.ptr 0 8) ∧ wI4.S2.reg .rsp = some (.ptr 0 8) ∧ wI4.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cG5_0 : svIs (mkσ edgeCap [] cG5 cI6 wG5.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG5 cI6 wG5.S0) [(115, (.load 13 0 8)), (113, (.load 11 12 4))] = true ∧ wG5.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG5.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG5_2 : svIs (mkσ edgeCap [] cG5 cZ6 wG5.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG5 cZ6 wG5.S2) [(35, (zKey (.load 11 12 4))), (115, (.load 13 0 8)), (113, (.load 11 12 4))] = true ∧ alNew (mkσ edgeCap [] cG5 cZ6 wG5.S2) cZ6 = true ∧
    writesWithin wG5.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG5_5 : svIs (mkσ edgeCap [] cG5 cT6 wG5.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG5 cT6 wG5.S5) [(35, (zKey (lo16 (.load 11 12 4)))), (36, (tKey (hi16L (.load 11 12 4)))), (115, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG5 cT6 wG5.S5) cT6 = true ∧
    writesWithin wG5.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG5_6 : svIs (mkσ edgeCap [] cG5 cG6 wG5.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG5 cG6 wG5.S6) [(35, (gKey (.load 11 12 4))), (115, (.load 13 0 8)), (113, (.load 11 12 4))] = true ∧ alNew (mkσ edgeCap [] cG5 cG6 wG5.S6) cG6 = true ∧
    writesWithin wG5.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cG5 : wG5.S1.reg .rsp = some (.ptr 0 8) ∧ wG5.S3.reg .rsp = some (.ptr 0 8) ∧ wG5.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cZ5_0 : svIs (mkσ edgeCap [] cZ5 cG6 wZ5.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ5 cG6 wZ5.S0) [(35, (gKey (.load 11 12 4))), (115, (.load 13 0 8)), (113, (.load 11 12 4)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cZ5 cG6 wZ5.S0) cG6 = true ∧
    writesWithin wZ5.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ5_1 : svIs (mkσ edgeCap [] cZ5 cI6 wZ5.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ5 cI6 wZ5.S1) [(115, (.load 13 0 8)), (113, (.load 11 12 4))] = true ∧ wZ5.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ5.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ5_3 : svIs (mkσ edgeCap [] cZ5 cZ6 wZ5.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ5 cZ6 wZ5.S3) [(35, (zKey (.load 11 12 4))), (115, (.load 13 0 8)), (113, (.load 11 12 4))] = true ∧ alNew (mkσ edgeCap [] cZ5 cZ6 wZ5.S3) cZ6 = true ∧
    writesWithin wZ5.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ5_6 : svIs (mkσ edgeCap [] cZ5 cT6 wZ5.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ5 cT6 wZ5.S6) [(35, (zKey (lo16 (.load 11 12 4)))), (36, (tKey (hi16L (.load 11 12 4)))), (115, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ5 cT6 wZ5.S6) cT6 = true ∧
    writesWithin wZ5.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cZ5 : wZ5.S2.reg .rsp = some (.ptr 0 8) ∧ wZ5.S4.reg .rsp = some (.ptr 0 8) ∧ wZ5.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cM5_0 : svIs (mkσ edgeCap [] cM5 cG6 wM5.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM5 cG6 wM5.S0) [(35, (gKey (.load 11 12 4))), (115, (redS (.var 100) (.var 102))), (113, (.load 11 12 4)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cM5 cG6 wM5.S0) cG6 = true ∧
    writesWithin wM5.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM5_1 : svIs (mkσ edgeCap [] cM5 cI6 wM5.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM5 cI6 wM5.S1) [(115, (redS (.var 100) (.var 102))), (113, (.load 11 12 4))] = true ∧ wM5.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM5.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM5_3 : svIs (mkσ edgeCap [] cM5 cZ6 wM5.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM5 cZ6 wM5.S3) [(35, (zKey (.load 11 12 4))), (115, (redS (.var 100) (.var 102))), (113, (.load 11 12 4))] = true ∧ alNew (mkσ edgeCap [] cM5 cZ6 wM5.S3) cZ6 = true ∧
    writesWithin wM5.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM5_6 : svIs (mkσ edgeCap [] cM5 cT6 wM5.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM5 cT6 wM5.S6) [(35, (zKey (lo16 (.load 11 12 4)))), (36, (tKey (hi16L (.load 11 12 4)))), (115, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM5 cT6 wM5.S6) cT6 = true ∧
    writesWithin wM5.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cM5 : wM5.S2.reg .rsp = some (.ptr 0 8) ∧ wM5.S4.reg .rsp = some (.ptr 0 8) ∧ wM5.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI5_1 : svIs (mkσ edgeCap [] cI5 cZ5 wI5.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI5 cZ5 wI5.S1) [(35, (zKey (.var 113)))] = true ∧ alNew (mkσ edgeCap [] cI5 cZ5 wI5.S1) cZ5 = true ∧
    writesWithin wI5.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI5_4 : svIs (mkσ edgeCap [] cI5 cT5 wI5.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI5 cT5 wI5.S4) [(35, (zKey (lo16 (.var 113)))), (36, (tKey (hi16 (.var 113))))] = true ∧ alNew (mkσ edgeCap [] cI5 cT5 wI5.S4) cT5 = true ∧
    writesWithin wI5.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI5 : wI5.S0.reg .rsp = some (.ptr 0 8) ∧ wI5.S2.reg .rsp = some (.ptr 0 8) ∧ wI5.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cG6_0 : svIs (mkσ edgeCap [] cG6 cI7 wG6.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG6 cI7 wG6.S0) [(112, (.load 13 0 8)), (113, (.load 11 16 4))] = true ∧ wG6.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG6.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG6_2 : svIs (mkσ edgeCap [] cG6 cZ7 wG6.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG6 cZ7 wG6.S2) [(35, (zKey (.load 11 16 4))), (112, (.load 13 0 8)), (113, (.load 11 16 4))] = true ∧ alNew (mkσ edgeCap [] cG6 cZ7 wG6.S2) cZ7 = true ∧
    writesWithin wG6.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG6_5 : svIs (mkσ edgeCap [] cG6 cT7 wG6.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG6 cT7 wG6.S5) [(35, (zKey (lo16 (.load 11 16 4)))), (36, (tKey (hi16L (.load 11 16 4)))), (112, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG6 cT7 wG6.S5) cT7 = true ∧
    writesWithin wG6.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG6_6 : svIs (mkσ edgeCap [] cG6 cG7 wG6.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (100, 100), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG6 cG7 wG6.S6) [(35, (gKey (.load 11 16 4))), (112, (.load 13 0 8)), (113, (.load 11 16 4))] = true ∧ alNew (mkσ edgeCap [] cG6 cG7 wG6.S6) cG7 = true ∧
    writesWithin wG6.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cG6 : wG6.S1.reg .rsp = some (.ptr 0 8) ∧ wG6.S3.reg .rsp = some (.ptr 0 8) ∧ wG6.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cZ6_0 : svIs (mkσ edgeCap [] cZ6 cG7 wZ6.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ6 cG7 wZ6.S0) [(35, (gKey (.load 11 16 4))), (112, (.load 13 0 8)), (113, (.load 11 16 4)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cZ6 cG7 wZ6.S0) cG7 = true ∧
    writesWithin wZ6.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ6_1 : svIs (mkσ edgeCap [] cZ6 cI7 wZ6.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ6 cI7 wZ6.S1) [(112, (.load 13 0 8)), (113, (.load 11 16 4))] = true ∧ wZ6.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ6.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ6_3 : svIs (mkσ edgeCap [] cZ6 cZ7 wZ6.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ6 cZ7 wZ6.S3) [(35, (zKey (.load 11 16 4))), (112, (.load 13 0 8)), (113, (.load 11 16 4))] = true ∧ alNew (mkσ edgeCap [] cZ6 cZ7 wZ6.S3) cZ7 = true ∧
    writesWithin wZ6.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ6_6 : svIs (mkσ edgeCap [] cZ6 cT7 wZ6.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ6 cT7 wZ6.S6) [(35, (zKey (lo16 (.load 11 16 4)))), (36, (tKey (hi16L (.load 11 16 4)))), (112, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ6 cT7 wZ6.S6) cT7 = true ∧
    writesWithin wZ6.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cZ6 : wZ6.S2.reg .rsp = some (.ptr 0 8) ∧ wZ6.S4.reg .rsp = some (.ptr 0 8) ∧ wZ6.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cM6_0 : svIs (mkσ edgeCap [] cM6 cG7 wM6.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM6 cG7 wM6.S0) [(35, (gKey (.load 11 16 4))), (112, (redS (.var 100) (.var 102))), (113, (.load 11 16 4)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cM6 cG7 wM6.S0) cG7 = true ∧
    writesWithin wM6.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM6_1 : svIs (mkσ edgeCap [] cM6 cI7 wM6.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM6 cI7 wM6.S1) [(112, (redS (.var 100) (.var 102))), (113, (.load 11 16 4))] = true ∧ wM6.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM6.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM6_3 : svIs (mkσ edgeCap [] cM6 cZ7 wM6.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (103, 103), (104, 104), (105, 105), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM6 cZ7 wM6.S3) [(35, (zKey (.load 11 16 4))), (112, (redS (.var 100) (.var 102))), (113, (.load 11 16 4))] = true ∧ alNew (mkσ edgeCap [] cM6 cZ7 wM6.S3) cZ7 = true ∧
    writesWithin wM6.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM6_6 : svIs (mkσ edgeCap [] cM6 cT7 wM6.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM6 cT7 wM6.S6) [(35, (zKey (lo16 (.load 11 16 4)))), (36, (tKey (hi16L (.load 11 16 4)))), (112, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM6 cT7 wM6.S6) cT7 = true ∧
    writesWithin wM6.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cM6 : wM6.S2.reg .rsp = some (.ptr 0 8) ∧ wM6.S4.reg .rsp = some (.ptr 0 8) ∧ wM6.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI6_1 : svIs (mkσ edgeCap [] cI6 cZ6 wI6.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI6 cZ6 wI6.S1) [(35, (zKey (.var 113)))] = true ∧ alNew (mkσ edgeCap [] cI6 cZ6 wI6.S1) cZ6 = true ∧
    writesWithin wI6.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI6_4 : svIs (mkσ edgeCap [] cI6 cT6 wI6.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI6 cT6 wI6.S4) [(35, (zKey (lo16 (.var 113)))), (36, (tKey (hi16 (.var 113))))] = true ∧ alNew (mkσ edgeCap [] cI6 cT6 wI6.S4) cT6 = true ∧
    writesWithin wI6.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI6 : wI6.S0.reg .rsp = some (.ptr 0 8) ∧ wI6.S2.reg .rsp = some (.ptr 0 8) ∧ wI6.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cG7_0 : svIs (mkσ edgeCap [] cG7 cI8 wG7.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG7 cI8 wG7.S0) [(114, (.load 13 0 8)), (113, (.load 11 20 4))] = true ∧ wG7.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG7.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG7_2 : svIs (mkσ edgeCap [] cG7 cZ8 wG7.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG7 cZ8 wG7.S2) [(35, (zKey (.load 11 20 4))), (114, (.load 13 0 8)), (113, (.load 11 20 4))] = true ∧ alNew (mkσ edgeCap [] cG7 cZ8 wG7.S2) cZ8 = true ∧
    writesWithin wG7.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG7_5 : svIs (mkσ edgeCap [] cG7 cT8 wG7.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG7 cT8 wG7.S5) [(35, (zKey (lo16 (.load 11 20 4)))), (36, (tKey (hi16L (.load 11 20 4)))), (114, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cG7 cT8 wG7.S5) cT8 = true ∧
    writesWithin wG7.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cG7_6 : svIs (mkσ edgeCap [] cG7 cG8 wG7.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cG7 cG8 wG7.S6) [(35, (gKey (.load 11 20 4))), (114, (.load 13 0 8)), (113, (.load 11 20 4))] = true ∧ alNew (mkσ edgeCap [] cG7 cG8 wG7.S6) cG8 = true ∧
    writesWithin wG7.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cG7 : wG7.S1.reg .rsp = some (.ptr 0 8) ∧ wG7.S3.reg .rsp = some (.ptr 0 8) ∧ wG7.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cZ7_0 : svIs (mkσ edgeCap [] cZ7 cG8 wZ7.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ7 cG8 wZ7.S0) [(35, (gKey (.load 11 20 4))), (114, (.load 13 0 8)), (113, (.load 11 20 4))] = true ∧ alNew (mkσ edgeCap [] cZ7 cG8 wZ7.S0) cG8 = true ∧
    writesWithin wZ7.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ7_1 : svIs (mkσ edgeCap [] cZ7 cI8 wZ7.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ7 cI8 wZ7.S1) [(114, (.load 13 0 8)), (113, (.load 11 20 4))] = true ∧ wZ7.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ7.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ7_3 : svIs (mkσ edgeCap [] cZ7 cZ8 wZ7.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ7 cZ8 wZ7.S3) [(35, (zKey (.load 11 20 4))), (114, (.load 13 0 8)), (113, (.load 11 20 4))] = true ∧ alNew (mkσ edgeCap [] cZ7 cZ8 wZ7.S3) cZ8 = true ∧
    writesWithin wZ7.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cZ7_6 : svIs (mkσ edgeCap [] cZ7 cT8 wZ7.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cZ7 cT8 wZ7.S6) [(35, (zKey (lo16 (.load 11 20 4)))), (36, (tKey (hi16L (.load 11 20 4)))), (114, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cZ7 cT8 wZ7.S6) cT8 = true ∧
    writesWithin wZ7.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cZ7 : wZ7.S2.reg .rsp = some (.ptr 0 8) ∧ wZ7.S4.reg .rsp = some (.ptr 0 8) ∧ wZ7.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cM7_0 : svIs (mkσ edgeCap [] cM7 cG8 wM7.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (103, 103), (104, 104), (105, 105), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM7 cG8 wM7.S0) [(35, (gKey (.load 11 20 4))), (114, (redS (.var 100) (.var 102))), (113, (.load 11 20 4))] = true ∧ alNew (mkσ edgeCap [] cM7 cG8 wM7.S0) cG8 = true ∧
    writesWithin wM7.S0 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM7_1 : svIs (mkσ edgeCap [] cM7 cI8 wM7.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM7 cI8 wM7.S1) [(114, (redS (.var 100) (.var 102))), (113, (.load 11 20 4))] = true ∧ wM7.S1.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM7.S1 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM7_3 : svIs (mkσ edgeCap [] cM7 cZ8 wM7.S3) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 200), (103, 103), (104, 104), (105, 105), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM7 cZ8 wM7.S3) [(35, (zKey (.load 11 20 4))), (114, (redS (.var 100) (.var 102))), (113, (.load 11 20 4))] = true ∧ alNew (mkσ edgeCap [] cM7 cZ8 wM7.S3) cZ8 = true ∧
    writesWithin wM7.S3 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cM7_6 : svIs (mkσ edgeCap [] cM7 cT8 wM7.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cM7 cT8 wM7.S6) [(35, (zKey (lo16 (.load 11 20 4)))), (36, (tKey (hi16L (.load 11 20 4)))), (114, (redS (.var 100) (.var 102)))] = true ∧ alNew (mkσ edgeCap [] cM7 cT8 wM7.S6) cT8 = true ∧
    writesWithin wM7.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cM7 : wM7.S2.reg .rsp = some (.ptr 0 8) ∧ wM7.S4.reg .rsp = some (.ptr 0 8) ∧ wM7.S5.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI7_1 : svIs (mkσ edgeCap [] cI7 cZ7 wI7.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI7 cZ7 wI7.S1) [(35, (zKey (.var 113)))] = true ∧ alNew (mkσ edgeCap [] cI7 cZ7 wI7.S1) cZ7 = true ∧
    writesWithin wI7.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI7_4 : svIs (mkσ edgeCap [] cI7 cT7 wI7.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI7 cT7 wI7.S4) [(35, (zKey (lo16 (.var 113)))), (36, (tKey (hi16 (.var 113))))] = true ∧ alNew (mkσ edgeCap [] cI7 cT7 wI7.S4) cT7 = true ∧
    writesWithin wI7.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI7 : wI7.S0.reg .rsp = some (.ptr 0 8) ∧ wI7.S2.reg .rsp = some (.ptr 0 8) ∧ wI7.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cI8_1 : svIs (mkσ edgeCap [] cI8 cZ8 wI8.S1) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (103, 103), (104, 104), (105, 105), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI8 cZ8 wI8.S1) [(35, (zKey (.var 113)))] = true ∧ alNew (mkσ edgeCap [] cI8 cZ8 wI8.S1) cZ8 = true ∧
    writesWithin wI8.S1 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cI8_4 : svIs (mkσ edgeCap [] cI8 cT8 wI8.S4) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cI8 cT8 wI8.S4) [(35, (zKey (lo16 (.var 113)))), (36, (tKey (hi16 (.var 113))))] = true ∧ alNew (mkσ edgeCap [] cI8 cT8 wI8.S4) cT8 = true ∧
    writesWithin wI8.S4 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cI8 : wI8.S0.reg .rsp = some (.ptr 0 8) ∧ wI8.S2.reg .rsp = some (.ptr 0 8) ∧ wI8.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel


/-! ## The `Op`'s load's leaves and the cells' (`Jump.RowStepsO`)

`o_cC1`, `o_cC0`: the `Op`'s load's leaves at the zero cell's load and at the page's load, `c3_cC5`, `c3_cC4`: the
leaves of `od`'s cell's load at `of`'s; their ghosts, the ghosts they keep, their writes below the buffer.
`lk_cC1_n`, `lk_cC5_n`, `st_cC1`, `st_cC5`: the cells' loads' leaves at lookups 0 and 5, as `lk_cX_n` above. -/

/-- `fp + oc`, the cell `oc`'s index before its `u32` truncation. -/
abbrev ocS : Sym := .bin .add .W64 (.load 11 4 4) (.load 12 4 4)

/-- `fp + of` as a `u32`, the cell `of`'s index. -/
abbrev ofS : Sym := .bin .add .W32 (.un (.bytes 0 4) .W64 (.var 201)) (.var 115)

theorem o_cC1 : (svIs (mkσ edgeCap [] cO cC1 wO.S1) [(229, .var 28), (200, .var 106), (115, .load 11 4 4),
      (114, .load 12 4 4), (112, .load 12 8 4), (201, .load 12 12 4),
      (101, .label ProverAsm.Statement.Build.X64.unwrittenCellLabel),
      (35, .label ProverAsm.Statement.Build.X64.unwrittenCellLabel)] &&
    svKeep (mkσ edgeCap [] cO cC1 wO.S1) ([27, 33, 34, 113, 220, 225] ++ 17 :: keepG) &&
    writesWithin wO.S1 [(0, 8, bufOff + 8)]) = true := by
  decide +kernel

theorem o_cC0 : (svIs (mkσ edgeCap [] cO cC0 wO.S2) [(229, .var 28), (200, .var 106), (115, .load 11 4 4),
      (114, .load 12 4 4), (101, .un .trunc .W32 ocS), (102, .load 6 8 8), (106, hi16 ocS),
      (35, .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16 ocS) (.lit 8)))] &&
    svKeep (mkσ edgeCap [] cO cC0 wO.S2) ([27, 33, 34, 100, 113, 220, 225] ++ 17 :: keepG) &&
    writesWithin wO.S2 [(0, 8, bufOff + 8)]) = true := by
  decide +kernel

theorem c3_cC5 : (svIs (mkσ edgeCap [] cC3 cC5 wC3.S0) [(227, .load 13 0 8),
      (101, .label ProverAsm.Statement.Build.X64.unwrittenCellLabel),
      (35, .label ProverAsm.Statement.Build.X64.unwrittenCellLabel)] &&
    svKeep (mkσ edgeCap [] cC3 cC5 wC3.S0) (rowG ++ [200, 205, 206, 207, 208, 209, 228] ++ 17 :: keepG) &&
    writesWithin wC3.S0 [(0, 8, bufOff + 8)]) = true := by
  decide +kernel

theorem c3_cC4 : (svIs (mkσ edgeCap [] cC3 cC4 wC3.S1) [(227, .load 13 0 8), (115, ofS), (100, .load 6 8 8),
      (102, hi16L ofS), (35, .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16L ofS) (.lit 8)))] &&
    svKeep (mkσ edgeCap [] cC3 cC4 wC3.S1) (rowG ++ [200, 205, 206, 207, 208, 209, 228] ++ 17 :: keepG) &&
    writesWithin wC3.S1 [(0, 8, bufOff + 8)]) = true := by
  decide +kernel

theorem lk_cC1_0 : svIs (mkσ edgeCap [] cC1 cI0 wC1.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC1 cI0 wC1.S0) [(228, (.load 13 0 8))] = true ∧ wC1.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wC1.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cC1_2 : svIs (mkσ edgeCap [] cC1 cZ0 wC1.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC1 cZ0 wC1.S2) [(35, (zKey (.var 113))), (228, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cC1 cZ0 wC1.S2) cZ0 = true ∧
    writesWithin wC1.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cC1_5 : svIs (mkσ edgeCap [] cC1 cT0 wC1.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC1 cT0 wC1.S5) [(35, (zKey (lo16 (.var 113)))), (36, (tKey (hi16 (.var 113)))), (228, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cC1 cT0 wC1.S5) cT0 = true ∧
    writesWithin wC1.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cC1_6 : svIs (mkσ edgeCap [] cC1 cG0 wC1.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (113, 113), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC1 cG0 wC1.S6) [(35, (gKey (.var 113))), (228, (.load 13 0 8)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cC1 cG0 wC1.S6) cG0 = true ∧
    writesWithin wC1.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cC1 : wC1.S1.reg .rsp = some (.ptr 0 8) ∧ wC1.S3.reg .rsp = some (.ptr 0 8) ∧ wC1.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem lk_cC5_0 : svIs (mkσ edgeCap [] cC5 cI5 wC5.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (35, 35), (36, 36), (100, 100), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC5 cI5 wC5.S0) [(201, (.load 13 0 8)), (113, (.load 11 8 4))] = true ∧ wC5.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wC5.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cC5_2 : svIs (mkσ edgeCap [] cC5 cZ5 wC5.S2) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (101, 101), (102, 102), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC5 cZ5 wC5.S2) [(35, (zKey (.load 11 8 4))), (201, (.load 13 0 8)), (113, (.load 11 8 4))] = true ∧ alNew (mkσ edgeCap [] cC5 cZ5 wC5.S2) cZ5 = true ∧
    writesWithin wC5.S2 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cC5_5 : svIs (mkσ edgeCap [] cC5 cT5 wC5.S5) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (103, 103), (104, 104), (105, 105), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC5 cT5 wC5.S5) [(35, (zKey (lo16 (.load 11 8 4)))), (36, (tKey (hi16L (.load 11 8 4)))), (201, (.load 13 0 8))] = true ∧ alNew (mkσ edgeCap [] cC5 cT5 wC5.S5) cT5 = true ∧
    writesWithin wC5.S5 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cC5_6 : svIs (mkσ edgeCap [] cC5 cG5 wC5.S6) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (36, 36), (102, 102), (103, 103), (104, 104), (105, 105), (106, 106), (107, 107), (108, 108), (109, 109), (110, 110), (111, 111), (112, 112), (114, 114), (115, 115), (200, 200), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (211, 211), (212, 212), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (218, 218), (219, 219), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    svIs (mkσ edgeCap [] cC5 cG5 wC5.S6) [(35, (gKey (.load 11 8 4))), (201, (.load 13 0 8)), (113, (.load 11 8 4)), (100, (.load 7 48 8))] = true ∧ alNew (mkσ edgeCap [] cC5 cG5 wC5.S6) cG5 = true ∧
    writesWithin wC5.S6 [(0, 8, bufOff + 8)] = true := by
  decide +kernel
theorem st_cC5 : wC5.S1.reg .rsp = some (.ptr 0 8) ∧ wC5.S3.reg .rsp = some (.ptr 0 8) ∧ wC5.S4.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-! ## `clmul`'s calls: the ghosts the call keeps, its arguments -/

theorem lk_cT0_0 : svIs (mkσ edgeCap [100, 102] cT0 cM0 wT0.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (228, 228), (229, 229)]) = true ∧
    wT0.S0.reg .rdi = some (.load 13 0 8) ∧ wT0.S0.reg .rsi = some (.load 14 0 8) ∧
    wT0.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT0.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT1_0 : svIs (mkσ edgeCap [100, 102] cT1 cM1 wT1.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (228, 228), (229, 229)]) = true ∧
    wT1.S0.reg .rdi = some (.load 13 0 8) ∧ wT1.S0.reg .rsi = some (.load 14 0 8) ∧
    wT1.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT1.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT2_0 : svIs (mkσ edgeCap [100, 102] cT2 cM2 wT2.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (208, 208), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (228, 228), (229, 229)]) = true ∧
    wT2.S0.reg .rdi = some (.load 13 0 8) ∧ wT2.S0.reg .rsi = some (.load 14 0 8) ∧
    wT2.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT2.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT3_0 : svIs (mkσ edgeCap [100, 102] cT3 cM3 wT3.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (207, 207), (208, 208), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (228, 228), (229, 229)]) = true ∧
    wT3.S0.reg .rdi = some (.load 13 0 8) ∧ wT3.S0.reg .rsi = some (.load 14 0 8) ∧
    wT3.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT3.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT4_0 : svIs (mkσ edgeCap [100, 102] cT4 cM4 wT4.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (228, 228), (229, 229)]) = true ∧
    wT4.S0.reg .rdi = some (.load 13 0 8) ∧ wT4.S0.reg .rsi = some (.load 14 0 8) ∧
    wT4.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT4.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT5_0 : svIs (mkσ edgeCap [100, 102] cT5 cM5 wT5.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    wT5.S0.reg .rdi = some (.load 13 0 8) ∧ wT5.S0.reg .rsi = some (.load 14 0 8) ∧
    wT5.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT5.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT6_0 : svIs (mkσ edgeCap [100, 102] cT6 cM6 wT6.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    wT6.S0.reg .rdi = some (.load 13 0 8) ∧ wT6.S0.reg .rsi = some (.load 14 0 8) ∧
    wT6.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT6.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT7_0 : svIs (mkσ edgeCap [100, 102] cT7 cM7 wT7.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (112, 112), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    wT7.S0.reg .rdi = some (.load 13 0 8) ∧ wT7.S0.reg .rsi = some (.load 14 0 8) ∧
    wT7.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT7.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel
theorem lk_cT8_0 : svIs (mkσ edgeCap [100, 102] cT8 cM8 wT8.S0) (ren [(17, 17), (18, 18), (19, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (33, 33), (34, 34), (103, 103), (112, 112), (114, 114), (115, 115), (200, 200), (201, 201), (202, 202), (203, 203), (204, 204), (205, 205), (206, 206), (207, 207), (208, 208), (209, 209), (210, 210), (213, 213), (214, 214), (215, 215), (216, 216), (217, 217), (220, 220), (221, 221), (222, 222), (223, 223), (224, 224), (225, 225), (226, 226), (227, 227), (228, 228), (229, 229)]) = true ∧
    wT8.S0.reg .rdi = some (.load 13 0 8) ∧ wT8.S0.reg .rsi = some (.load 14 0 8) ∧
    wT8.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin wT8.S0 [(0, 0, bufOff + 8)] = true := by
  decide +kernel

/-! ## The row's end: its stores, then the loop's head or `F64::inv`'s call

`end_cX_n`: lookup 8's cut's leaf `n`, the row's 14 values stored at row `j` (ghost 27), the ghosts kept, the next row
and the running product (at `cR`), RDI the product (at `F64::inv`'s call). -/

theorem end_cG8_0 : Block.storesOk wG8.S0.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [100] cG8 cV wG8.S0) (17 :: keepG ++ [220]) = true ∧
    wG8.S0.reg .rdi = some (.var 229) ∧ wG8.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG8.S0 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cG8_1 : Block.storesOk wG8.S1.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [] cG8 cR wG8.S1) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cG8 cR wG8.S1) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, .var 229)] = true ∧
    writesWithin wG8.S1 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cG8_2 : Block.storesOk wG8.S2.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [100] cG8 cV wG8.S2) (17 :: keepG ++ [220]) = true ∧
    wG8.S2.reg .rdi = some (mulR 9 (.var 229) (.var 228)) ∧ wG8.S2.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG8.S2 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cG8_3 : Block.storesOk wG8.S3.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [] cG8 cR wG8.S3) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cG8 cR wG8.S3) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, mulR 9 (.var 229) (.var 228))] = true ∧
    writesWithin wG8.S3 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_0 : Block.storesOk wZ8.S0.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [100] cZ8 cV wZ8.S0) (17 :: keepG ++ [220]) = true ∧
    wZ8.S0.reg .rdi = some (.var 229) ∧ wZ8.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ8.S0 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_1 : Block.storesOk wZ8.S1.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [] cZ8 cR wZ8.S1) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cZ8 cR wZ8.S1) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, .var 229)] = true ∧
    writesWithin wZ8.S1 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_2 : Block.storesOk wZ8.S2.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [100] cZ8 cV wZ8.S2) (17 :: keepG ++ [220]) = true ∧
    wZ8.S2.reg .rdi = some (mulR 9 (.var 229) (.var 228)) ∧ wZ8.S2.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ8.S2 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_3 : Block.storesOk wZ8.S3.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true ∧
    svKeep (mkσ edgeCap [] cZ8 cR wZ8.S3) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cZ8 cR wZ8.S3) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, mulR 9 (.var 229) (.var 228))] = true ∧
    writesWithin wZ8.S3 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_0 : Block.storesOk wM8.S0.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true ∧
    svKeep (mkσ edgeCap [100] cM8 cV wM8.S0) (17 :: keepG ++ [220]) = true ∧
    wM8.S0.reg .rdi = some (.var 229) ∧ wM8.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM8.S0 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_1 : Block.storesOk wM8.S1.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true ∧
    svKeep (mkσ edgeCap [] cM8 cR wM8.S1) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cM8 cR wM8.S1) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, .var 229)] = true ∧
    writesWithin wM8.S1 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_2 : Block.storesOk wM8.S2.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true ∧
    svKeep (mkσ edgeCap [100] cM8 cV wM8.S2) (17 :: keepG ++ [220]) = true ∧
    wM8.S2.reg .rdi = some (mulR 9 (.var 229) (.var 228)) ∧ wM8.S2.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM8.S2 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_3 : Block.storesOk wM8.S3.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true ∧
    svKeep (mkσ edgeCap [] cM8 cR wM8.S3) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cM8 cR wM8.S3) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, mulR 9 (.var 229) (.var 228))] = true ∧
    writesWithin wM8.S3 [(0, 8, frameSize + 8)] = true := by
  decide +kernel

end

end ProverAsm.Layout.FillJob.Jump
