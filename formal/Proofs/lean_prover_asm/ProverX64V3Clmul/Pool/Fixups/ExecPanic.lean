module

public import ProverX64V3Clmul.Pool.Fixups.States
public meta import ProverX64V3Clmul.Pool.Fixups.States
public meta import Elf.X64.Sym.WalkCmd

/-!
# The fixups trampoline's panic blocks, run by the symbolic executor (x86-64)

Each panic block (`panics`) loads its arguments and calls its panic entry.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

set_option Elab.async false

sym_walk wP298 := run code (jumpTable code) cuts 298 frameS
sym_walk wP303 := run code (jumpTable code) cuts 303 frameS
sym_walk wP306 := run code (jumpTable code) cuts 306 frameS
sym_walk wP309 := run code (jumpTable code) cuts 309 frameS
sym_walk wP312 := run code (jumpTable code) cuts 312 frameS
sym_walk wP315 := run code (jumpTable code) cuts 315 frameS
sym_walk wP320 := run code (jumpTable code) cuts 320 frameS
sym_walk wP325 := run code (jumpTable code) cuts 325 frameS
sym_walk wP330 := run code (jumpTable code) cuts 330 frameS
sym_walk wP335 := run code (jumpTable code) cuts 335 frameS
sym_walk wP340 := run code (jumpTable code) cuts 340 frameS
sym_walk wP345 := run code (jumpTable code) cuts 345 frameS
sym_walk wP349 := run code (jumpTable code) cuts 349 frameS

end ProverX64V3Clmul.Pool.Fixups
