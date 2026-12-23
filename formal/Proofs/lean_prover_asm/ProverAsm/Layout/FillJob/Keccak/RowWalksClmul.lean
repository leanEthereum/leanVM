module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the inlined carry-less products

One walk from each `rTq` cut of `Keccak.RowCuts` (to the reversal's cut `rRq`, or the panics' calls) and from each
`rRq` cut (to the next index's `g_at`, `OnceLock::initialize`'s call or the panics' calls).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wrTq0 := run code jt cuts rTq0.i rTq0.S
sym_walk wrRq0 := run code jt cuts rRq0.i rRq0.S
sym_walk wrTq1 := run code jt cuts rTq1.i rTq1.S
sym_walk wrRq1 := run code jt cuts rRq1.i rRq1.S
sym_walk wrTq2 := run code jt cuts rTq2.i rTq2.S
sym_walk wrRq2 := run code jt cuts rRq2.i rRq2.S
sym_walk wrTq3 := run code jt cuts rTq3.i rTq3.S
sym_walk wrRq3 := run code jt cuts rRq3.i rRq3.S
sym_walk wrTq4 := run code jt cuts rTq4.i rTq4.S
sym_walk wrRq4 := run code jt cuts rRq4.i rRq4.S
sym_walk wrTq5 := run code jt cuts rTq5.i rTq5.S
sym_walk wrRq5 := run code jt cuts rRq5.i rRq5.S
sym_walk wrTq6 := run code jt cuts rTq6.i rTq6.S
sym_walk wrRq6 := run code jt cuts rRq6.i rRq6.S
sym_walk wrTq7 := run code jt cuts rTq7.i rTq7.S
sym_walk wrRq7 := run code jt cuts rRq7.i rRq7.S
sym_walk wrTq8 := run code jt cuts rTq8.i rTq8.S
sym_walk wrRq8 := run code jt cuts rRq8.i rRq8.S
sym_walk wrTq9 := run code jt cuts rTq9.i rTq9.S
sym_walk wrRq9 := run code jt cuts rRq9.i rRq9.S
sym_walk wrTq10 := run code jt cuts rTq10.i rTq10.S
sym_walk wrRq10 := run code jt cuts rRq10.i rRq10.S
sym_walk wrTq11 := run code jt cuts rTq11.i rTq11.S
sym_walk wrRq11 := run code jt cuts rRq11.i rRq11.S
sym_walk wrTq12 := run code jt cuts rTq12.i rTq12.S
sym_walk wrRq12 := run code jt cuts rRq12.i rRq12.S
sym_walk wrTq13 := run code jt cuts rTq13.i rTq13.S
sym_walk wrRq13 := run code jt cuts rRq13.i rRq13.S
sym_walk wrTq14 := run code jt cuts rTq14.i rTq14.S
sym_walk wrRq14 := run code jt cuts rRq14.i rRq14.S
sym_walk wrTq15 := run code jt cuts rTq15.i rTq15.S
sym_walk wrRq15 := run code jt cuts rRq15.i rRq15.S
sym_walk wrTq16 := run code jt cuts rTq16.i rTq16.S
sym_walk wrRq16 := run code jt cuts rRq16.i rRq16.S
sym_walk wrTq17 := run code jt cuts rTq17.i rTq17.S
sym_walk wrRq17 := run code jt cuts rRq17.i rRq17.S
sym_walk wrTq18 := run code jt cuts rTq18.i rTq18.S
sym_walk wrRq18 := run code jt cuts rRq18.i rRq18.S
sym_walk wrTq19 := run code jt cuts rTq19.i rTq19.S
sym_walk wrRq19 := run code jt cuts rRq19.i rRq19.S
sym_walk wrTq20 := run code jt cuts rTq20.i rTq20.S
sym_walk wrRq20 := run code jt cuts rRq20.i rRq20.S
sym_walk wrTq21 := run code jt cuts rTq21.i rTq21.S
sym_walk wrRq21 := run code jt cuts rRq21.i rRq21.S
sym_walk wrTq22 := run code jt cuts rTq22.i rTq22.S
sym_walk wrRq22 := run code jt cuts rRq22.i rRq22.S
sym_walk wrTq23 := run code jt cuts rTq23.i rTq23.S
sym_walk wrRq23 := run code jt cuts rRq23.i rRq23.S
sym_walk wrTq24 := run code jt cuts rTq24.i rTq24.S
sym_walk wrRq24 := run code jt cuts rRq24.i rRq24.S
sym_walk wrTq25 := run code jt cuts rTq25.i rTq25.S
sym_walk wrRq25 := run code jt cuts rRq25.i rRq25.S
sym_walk wrTq26 := run code jt cuts rTq26.i rTq26.S
sym_walk wrRq26 := run code jt cuts rRq26.i rRq26.S
sym_walk wrTq27 := run code jt cuts rTq27.i rTq27.S
sym_walk wrRq27 := run code jt cuts rRq27.i rRq27.S
sym_walk wrTq28 := run code jt cuts rTq28.i rTq28.S
sym_walk wrRq28 := run code jt cuts rRq28.i rRq28.S
sym_walk wrTq29 := run code jt cuts rTq29.i rTq29.S
sym_walk wrRq29 := run code jt cuts rRq29.i rRq29.S

end

end ProverAsm.Layout.FillJob.Keccak
