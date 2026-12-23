module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the column stores

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wrC3 := run code jt cuts rC3.i rC3.S
sym_walk wrS0 := run code jt cuts rS0.i rS0.S
sym_walk wrS1 := run code jt cuts rS1.i rS1.S
sym_walk wrS2 := run code jt cuts rS2.i rS2.S
sym_walk wrS3 := run code jt cuts rS3.i rS3.S
sym_walk wrS4 := run code jt cuts rS4.i rS4.S
sym_walk wrS5 := run code jt cuts rS5.i rS5.S
sym_walk wrS6 := run code jt cuts rS6.i rS6.S
sym_walk wrS7 := run code jt cuts rS7.i rS7.S
sym_walk wrS8 := run code jt cuts rS8.i rS8.S
sym_walk wrS9 := run code jt cuts rS9.i rS9.S
sym_walk wrS10 := run code jt cuts rS10.i rS10.S
sym_walk wrS11 := run code jt cuts rS11.i rS11.S
sym_walk wrS12 := run code jt cuts rS12.i rS12.S
sym_walk wrS13 := run code jt cuts rS13.i rS13.S
sym_walk wrS14 := run code jt cuts rS14.i rS14.S
sym_walk wrS15 := run code jt cuts rS15.i rS15.S
sym_walk wrS16 := run code jt cuts rS16.i rS16.S
sym_walk wrS17 := run code jt cuts rS17.i rS17.S
sym_walk wrS18 := run code jt cuts rS18.i rS18.S
sym_walk wrS19 := run code jt cuts rS19.i rS19.S
sym_walk wrS20 := run code jt cuts rS20.i rS20.S
sym_walk wrS21 := run code jt cuts rS21.i rS21.S
sym_walk wrS22 := run code jt cuts rS22.i rS22.S
sym_walk wrS23 := run code jt cuts rS23.i rS23.S
sym_walk wrS24 := run code jt cuts rS24.i rS24.S
sym_walk wrS25 := run code jt cuts rS25.i rS25.S
sym_walk wrS26 := run code jt cuts rS26.i rS26.S
sym_walk wrS27 := run code jt cuts rS27.i rS27.S
sym_walk wrS28 := run code jt cuts rS28.i rS28.S
sym_walk wrS29 := run code jt cuts rS29.i rS29.S
sym_walk wrS30 := run code jt cuts rS30.i rS30.S
sym_walk wrS31 := run code jt cuts rS31.i rS31.S
sym_walk wrS32 := run code jt cuts rS32.i rS32.S
sym_walk wrS33 := run code jt cuts rS33.i rS33.S

end

end ProverAsm.Layout.FillJob.Keccak
