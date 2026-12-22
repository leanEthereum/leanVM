module

public import ProverAsm.Witness.X64.Tramp.Run.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Witness.X64.Tramp.Run.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0

/-!
# `run`'s trampoline: the walks between its cuts

Each walk from a cut (`ProverAsm.Witness.X64.Tramp.Run.Cuts`) to the next cuts, calls and stops,
checked by the kernel. The two divisions of a round's end (`div`, which the executor does not
follow) are continued from the state `step_div` leaves (`wDiv64`, `wDiv32`).
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S
sym_walk wHead := run code (jumpTable code) cuts head.i head.S
sym_walk w88 := run code (jumpTable code) cuts c88.i c88.S
sym_walk w94 := run code (jumpTable code) cuts c94.i c94.S
sym_walk w507 := run code (jumpTable code) cuts c507.i c507.S
sym_walk w557 := run code (jumpTable code) cuts c557.i c557.S
sym_walk w718 := run code (jumpTable code) cuts c718.i c718.S
sym_walk w747 := run code (jumpTable code) cuts c747.i c747.S
sym_walk w26 := run code (jumpTable code) cuts c26.i c26.S
sym_walk w32 := run code (jumpTable code) cuts c32.i c32.S
sym_walk w34 := run code (jumpTable code) cuts c34.i c34.S
sym_walk w846 := run code (jumpTable code) cuts c846.i c846.S

/-- The state after a division of a round's end: RAX and RDX ghosts `40` and `41`. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 40))).setReg .rdx (some (.var 41))).setFlags unknownFlags

sym_walk wDiv64 := run code (jumpTable code) cuts 729 (afterDiv w718.S2)
sym_walk wDiv32 := run code (jumpTable code) cuts 736 (afterDiv w718.S1)

end

end ProverAsm.Witness.X64.Tramp.Run
