module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the head and the row's 13 `g_at`s

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wcW := run code jt cuts cW.i cW.S
sym_walk wrG0 := run code jt cuts rG0.i rG0.S
sym_walk wrT0 := run code jt cuts rT0.i rT0.S
sym_walk wrM0 := run code jt cuts rM0.i rM0.S
sym_walk wrZ0 := run code jt cuts rZ0.i rZ0.S
sym_walk wrI0 := run code jt cuts rI0.i rI0.S
sym_walk wrG1 := run code jt cuts rG1.i rG1.S
sym_walk wrT1 := run code jt cuts rT1.i rT1.S
sym_walk wrM1 := run code jt cuts rM1.i rM1.S
sym_walk wrZ1 := run code jt cuts rZ1.i rZ1.S
sym_walk wrI1 := run code jt cuts rI1.i rI1.S
sym_walk wrG2 := run code jt cuts rG2.i rG2.S
sym_walk wrT2 := run code jt cuts rT2.i rT2.S
sym_walk wrM2 := run code jt cuts rM2.i rM2.S
sym_walk wrZ2 := run code jt cuts rZ2.i rZ2.S
sym_walk wrI2 := run code jt cuts rI2.i rI2.S
sym_walk wrG3 := run code jt cuts rG3.i rG3.S
sym_walk wrT3 := run code jt cuts rT3.i rT3.S
sym_walk wrM3 := run code jt cuts rM3.i rM3.S
sym_walk wrZ3 := run code jt cuts rZ3.i rZ3.S
sym_walk wrI3 := run code jt cuts rI3.i rI3.S
sym_walk wrG4 := run code jt cuts rG4.i rG4.S
sym_walk wrT4 := run code jt cuts rT4.i rT4.S
sym_walk wrM4 := run code jt cuts rM4.i rM4.S
sym_walk wrZ4 := run code jt cuts rZ4.i rZ4.S
sym_walk wrI4 := run code jt cuts rI4.i rI4.S
sym_walk wrG5 := run code jt cuts rG5.i rG5.S
sym_walk wrT5 := run code jt cuts rT5.i rT5.S
sym_walk wrM5 := run code jt cuts rM5.i rM5.S
sym_walk wrZ5 := run code jt cuts rZ5.i rZ5.S
sym_walk wrI5 := run code jt cuts rI5.i rI5.S
sym_walk wrG6 := run code jt cuts rG6.i rG6.S
sym_walk wrT6 := run code jt cuts rT6.i rT6.S
sym_walk wrM6 := run code jt cuts rM6.i rM6.S
sym_walk wrZ6 := run code jt cuts rZ6.i rZ6.S
sym_walk wrI6 := run code jt cuts rI6.i rI6.S
sym_walk wrG7 := run code jt cuts rG7.i rG7.S
sym_walk wrT7 := run code jt cuts rT7.i rT7.S
sym_walk wrM7 := run code jt cuts rM7.i rM7.S
sym_walk wrZ7 := run code jt cuts rZ7.i rZ7.S
sym_walk wrI7 := run code jt cuts rI7.i rI7.S
sym_walk wrG8 := run code jt cuts rG8.i rG8.S
sym_walk wrT8 := run code jt cuts rT8.i rT8.S
sym_walk wrM8 := run code jt cuts rM8.i rM8.S
sym_walk wrZ8 := run code jt cuts rZ8.i rZ8.S
sym_walk wrI8 := run code jt cuts rI8.i rI8.S
sym_walk wrG9 := run code jt cuts rG9.i rG9.S
sym_walk wrT9 := run code jt cuts rT9.i rT9.S
sym_walk wrM9 := run code jt cuts rM9.i rM9.S
sym_walk wrZ9 := run code jt cuts rZ9.i rZ9.S
sym_walk wrI9 := run code jt cuts rI9.i rI9.S
sym_walk wrG10 := run code jt cuts rG10.i rG10.S
sym_walk wrT10 := run code jt cuts rT10.i rT10.S
sym_walk wrM10 := run code jt cuts rM10.i rM10.S
sym_walk wrZ10 := run code jt cuts rZ10.i rZ10.S
sym_walk wrI10 := run code jt cuts rI10.i rI10.S
sym_walk wrG11 := run code jt cuts rG11.i rG11.S
sym_walk wrT11 := run code jt cuts rT11.i rT11.S
sym_walk wrM11 := run code jt cuts rM11.i rM11.S
sym_walk wrZ11 := run code jt cuts rZ11.i rZ11.S
sym_walk wrI11 := run code jt cuts rI11.i rI11.S
sym_walk wrG12 := run code jt cuts rG12.i rG12.S
sym_walk wrT12 := run code jt cuts rT12.i rT12.S
sym_walk wrM12 := run code jt cuts rM12.i rM12.S
sym_walk wrZ12 := run code jt cuts rZ12.i rZ12.S
sym_walk wrI12 := run code jt cuts rI12.i rI12.S

end

end ProverAsm.Layout.FillJob.Keccak
