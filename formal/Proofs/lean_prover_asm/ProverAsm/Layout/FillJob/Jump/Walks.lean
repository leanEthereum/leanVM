module

public import ProverAsm.Layout.FillJob.Jump.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Jump.Cuts

/-!
# `JUMP`'s block closure: the walks between its cuts (`Layout.FillJob.Jump.Cuts`)

One walk from each cut. Each ends at cuts, at the calls of `clmul`, `OnceLock::initialize` and `F64::inv`, or at
the calls of `panic_bounds_check` and `panic_fmt` (an index out of bounds, an `Op` that is no `JUMP`).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Layout.FillJobJump (code)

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
sym_walk w0 := run code jt cuts c0.i c0.S
sym_walk wV := run code jt cuts cV.i cV.S
sym_walk wB := run code jt cuts cB.i cB.S
sym_walk wW := run code jt cuts cW.i cW.S

end

end ProverAsm.Layout.FillJob.Jump
