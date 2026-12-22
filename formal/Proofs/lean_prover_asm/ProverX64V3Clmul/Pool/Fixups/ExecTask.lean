module

public import ProverX64V3Clmul.Pool.Fixups.States
public meta import ProverX64V3Clmul.Pool.Fixups.States
public meta import Elf.X64.Sym.WalkCmd

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wTask := run code (jumpTable code) cuts 19 taskS
sym_walk wSeg := run code (jumpTable code) cuts 59 segS
sym_walk wAdv := run code (jumpTable code) cuts 284 frameS

sym_walk wT32 := run code (jumpTable code) cuts 42 (afterDiv wTask.S1)
sym_walk wT64 := run code (jumpTable code) cuts 32 (afterDiv wTask.S2)
end ProverX64V3Clmul.Pool.Fixups
