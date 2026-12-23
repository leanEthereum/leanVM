module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the windows, the `memcpy`s' returns and the `r[]` `g_at`s' loads of `gpow[i]` and `OnceLock::initialize`'s returns

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wrWin := run code jt cuts rWin.i rWin.S
sym_walk wrWi := run code jt cuts rWi.i (withWin rWi.S)
sym_walk wrWo := run code jt cuts rWo.i (withWin rWo.S)
sym_walk wrC2 := run code jt cuts rC2.i rC2.S
sym_walk wrGq0 := run code jt cuts rGq0.i rGq0.S
sym_walk wrGq1 := run code jt cuts rGq1.i rGq1.S
sym_walk wrGq2 := run code jt cuts rGq2.i rGq2.S
sym_walk wrGq3 := run code jt cuts rGq3.i rGq3.S
sym_walk wrGq4 := run code jt cuts rGq4.i rGq4.S
sym_walk wrGq5 := run code jt cuts rGq5.i rGq5.S
sym_walk wrGq6 := run code jt cuts rGq6.i rGq6.S
sym_walk wrGq7 := run code jt cuts rGq7.i rGq7.S
sym_walk wrGq8 := run code jt cuts rGq8.i rGq8.S
sym_walk wrGq9 := run code jt cuts rGq9.i rGq9.S
sym_walk wrGq10 := run code jt cuts rGq10.i rGq10.S
sym_walk wrGq11 := run code jt cuts rGq11.i rGq11.S
sym_walk wrGq12 := run code jt cuts rGq12.i rGq12.S
sym_walk wrGq13 := run code jt cuts rGq13.i rGq13.S
sym_walk wrGq14 := run code jt cuts rGq14.i rGq14.S
sym_walk wrGq15 := run code jt cuts rGq15.i rGq15.S
sym_walk wrGq16 := run code jt cuts rGq16.i rGq16.S
sym_walk wrGq17 := run code jt cuts rGq17.i rGq17.S
sym_walk wrGq18 := run code jt cuts rGq18.i rGq18.S
sym_walk wrGq19 := run code jt cuts rGq19.i rGq19.S
sym_walk wrGq20 := run code jt cuts rGq20.i rGq20.S
sym_walk wrGq21 := run code jt cuts rGq21.i rGq21.S
sym_walk wrGq22 := run code jt cuts rGq22.i rGq22.S
sym_walk wrGq23 := run code jt cuts rGq23.i rGq23.S
sym_walk wrGq24 := run code jt cuts rGq24.i rGq24.S
sym_walk wrGq25 := run code jt cuts rGq25.i rGq25.S
sym_walk wrGq26 := run code jt cuts rGq26.i rGq26.S
sym_walk wrGq27 := run code jt cuts rGq27.i rGq27.S
sym_walk wrGq28 := run code jt cuts rGq28.i rGq28.S
sym_walk wrGq29 := run code jt cuts rGq29.i rGq29.S
sym_walk wrIq0 := run code jt cuts rIq0.i rIq0.S
sym_walk wrIq1 := run code jt cuts rIq1.i rIq1.S
sym_walk wrIq2 := run code jt cuts rIq2.i rIq2.S
sym_walk wrIq3 := run code jt cuts rIq3.i rIq3.S
sym_walk wrIq4 := run code jt cuts rIq4.i rIq4.S
sym_walk wrIq5 := run code jt cuts rIq5.i rIq5.S
sym_walk wrIq6 := run code jt cuts rIq6.i rIq6.S
sym_walk wrIq7 := run code jt cuts rIq7.i rIq7.S
sym_walk wrIq8 := run code jt cuts rIq8.i rIq8.S
sym_walk wrIq9 := run code jt cuts rIq9.i rIq9.S
sym_walk wrIq10 := run code jt cuts rIq10.i rIq10.S
sym_walk wrIq11 := run code jt cuts rIq11.i rIq11.S
sym_walk wrIq12 := run code jt cuts rIq12.i rIq12.S
sym_walk wrIq13 := run code jt cuts rIq13.i rIq13.S
sym_walk wrIq14 := run code jt cuts rIq14.i rIq14.S
sym_walk wrIq15 := run code jt cuts rIq15.i rIq15.S
sym_walk wrIq16 := run code jt cuts rIq16.i rIq16.S
sym_walk wrIq17 := run code jt cuts rIq17.i rIq17.S
sym_walk wrIq18 := run code jt cuts rIq18.i rIq18.S
sym_walk wrIq19 := run code jt cuts rIq19.i rIq19.S
sym_walk wrIq20 := run code jt cuts rIq20.i rIq20.S
sym_walk wrIq21 := run code jt cuts rIq21.i rIq21.S
sym_walk wrIq22 := run code jt cuts rIq22.i rIq22.S
sym_walk wrIq23 := run code jt cuts rIq23.i rIq23.S
sym_walk wrIq24 := run code jt cuts rIq24.i rIq24.S
sym_walk wrIq25 := run code jt cuts rIq25.i rIq25.S
sym_walk wrIq26 := run code jt cuts rIq26.i rIq26.S
sym_walk wrIq27 := run code jt cuts rIq27.i rIq27.S
sym_walk wrIq28 := run code jt cuts rIq28.i rIq28.S
sym_walk wrIq29 := run code jt cuts rIq29.i rIq29.S

end

end ProverAsm.Layout.FillJob.Keccak
