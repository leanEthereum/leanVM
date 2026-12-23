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

sym_walk wrTq0 := run code jt cuts rTq0.i (withCl rTq0.S)
sym_walk wrRq0 := run code jt cuts rRq0.i (withCl rRq0.S)
sym_walk wrTq1 := run code jt cuts rTq1.i (withCl rTq1.S)
sym_walk wrRq1 := run code jt cuts rRq1.i (withCl rRq1.S)
sym_walk wrTq2 := run code jt cuts rTq2.i (withCl rTq2.S)
sym_walk wrRq2 := run code jt cuts rRq2.i (withCl rRq2.S)
sym_walk wrTq3 := run code jt cuts rTq3.i (withCl rTq3.S)
sym_walk wrRq3 := run code jt cuts rRq3.i (withCl rRq3.S)
sym_walk wrTq4 := run code jt cuts rTq4.i (withCl rTq4.S)
sym_walk wrRq4 := run code jt cuts rRq4.i (withCl rRq4.S)
sym_walk wrTq5 := run code jt cuts rTq5.i (withCl rTq5.S)
sym_walk wrRq5 := run code jt cuts rRq5.i (withCl rRq5.S)
sym_walk wrTq6 := run code jt cuts rTq6.i (withCl rTq6.S)
sym_walk wrRq6 := run code jt cuts rRq6.i (withCl rRq6.S)
sym_walk wrTq7 := run code jt cuts rTq7.i (withCl rTq7.S)
sym_walk wrRq7 := run code jt cuts rRq7.i (withCl rRq7.S)
sym_walk wrTq8 := run code jt cuts rTq8.i (withCl rTq8.S)
sym_walk wrRq8 := run code jt cuts rRq8.i (withCl rRq8.S)
sym_walk wrTq9 := run code jt cuts rTq9.i (withCl rTq9.S)
sym_walk wrRq9 := run code jt cuts rRq9.i (withCl rRq9.S)
sym_walk wrTq10 := run code jt cuts rTq10.i (withCl rTq10.S)
sym_walk wrRq10 := run code jt cuts rRq10.i (withCl rRq10.S)
sym_walk wrTq11 := run code jt cuts rTq11.i (withCl rTq11.S)
sym_walk wrRq11 := run code jt cuts rRq11.i (withCl rRq11.S)
sym_walk wrTq12 := run code jt cuts rTq12.i (withCl rTq12.S)
sym_walk wrRq12 := run code jt cuts rRq12.i (withCl rRq12.S)
sym_walk wrTq13 := run code jt cuts rTq13.i (withCl rTq13.S)
sym_walk wrRq13 := run code jt cuts rRq13.i (withCl rRq13.S)
sym_walk wrTq14 := run code jt cuts rTq14.i (withCl rTq14.S)
sym_walk wrRq14 := run code jt cuts rRq14.i (withCl rRq14.S)
sym_walk wrTq15 := run code jt cuts rTq15.i (withCl rTq15.S)
sym_walk wrRq15 := run code jt cuts rRq15.i (withCl rRq15.S)
sym_walk wrTq16 := run code jt cuts rTq16.i (withCl rTq16.S)
sym_walk wrRq16 := run code jt cuts rRq16.i (withCl rRq16.S)
sym_walk wrTq17 := run code jt cuts rTq17.i (withCl rTq17.S)
sym_walk wrRq17 := run code jt cuts rRq17.i (withCl rRq17.S)
sym_walk wrTq18 := run code jt cuts rTq18.i (withCl rTq18.S)
sym_walk wrRq18 := run code jt cuts rRq18.i (withCl rRq18.S)
sym_walk wrTq19 := run code jt cuts rTq19.i (withCl rTq19.S)
sym_walk wrRq19 := run code jt cuts rRq19.i (withCl rRq19.S)
sym_walk wrTq20 := run code jt cuts rTq20.i (withCl rTq20.S)
sym_walk wrRq20 := run code jt cuts rRq20.i (withCl rRq20.S)
sym_walk wrTq21 := run code jt cuts rTq21.i (withCl rTq21.S)
sym_walk wrRq21 := run code jt cuts rRq21.i (withCl rRq21.S)
sym_walk wrTq22 := run code jt cuts rTq22.i (withCl rTq22.S)
sym_walk wrRq22 := run code jt cuts rRq22.i (withCl rRq22.S)
sym_walk wrTq23 := run code jt cuts rTq23.i (withCl rTq23.S)
sym_walk wrRq23 := run code jt cuts rRq23.i (withCl rRq23.S)
sym_walk wrTq24 := run code jt cuts rTq24.i (withCl rTq24.S)
sym_walk wrRq24 := run code jt cuts rRq24.i (withCl rRq24.S)
sym_walk wrTq25 := run code jt cuts rTq25.i (withCl rTq25.S)
sym_walk wrRq25 := run code jt cuts rRq25.i (withCl rRq25.S)
sym_walk wrTq26 := run code jt cuts rTq26.i (withCl rTq26.S)
sym_walk wrRq26 := run code jt cuts rRq26.i (withCl rRq26.S)
sym_walk wrTq27 := run code jt cuts rTq27.i (withCl rTq27.S)
sym_walk wrRq27 := run code jt cuts rRq27.i (withCl rRq27.S)
sym_walk wrTq28 := run code jt cuts rTq28.i (withCl rTq28.S)
sym_walk wrRq28 := run code jt cuts rRq28.i (withCl rRq28.S)
sym_walk wrTq29 := run code jt cuts rTq29.i (withCl rTq29.S)
sym_walk wrRq29 := run code jt cuts rRq29.i (withCl rRq29.S)

end

end ProverAsm.Layout.FillJob.Keccak
