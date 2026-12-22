module

public import ProverAsm.Witness.X64.Tramp.Run.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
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

/-! ## The checks on the walks' leaves

The walks' states are definitions of this module, which a kernel check elsewhere cannot unfold; the
checks of the leaves' edges, calls and writes are here. -/

theorem chk_entry : writesWithin wEntry.S0 [(0, 0, 48)] = true ∧
    edgeOk2 σ10 entry c10 4 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel

theorem chk_c10 : writesWithin w10.S1 [(4, 0, 1320)] = true ∧
    edgeOk2 σH c10 head0 6 w10.S1 [(4, 0, 1320)] = true := by decide +kernel

theorem chk_749 : writesWithin wHead.S0 [(4, 0, 1320)] = true ∧
    edgeOk2 [] head c749 9 wHead.S0 [(4, 0, 1320)] = true := by decide +kernel

theorem chk_hstop : wHead.S1.reg .rsp = some (.ptr 4 8) ∧ wHead.S2.reg .rsp = some (.ptr 4 8) := by
  decide +kernel

theorem chk_hcall : writesWithin wHead.S3 [(4, 0, 1320)] = true ∧ wHead.S3.reg .rsp = some (.ptr 4 0) ∧
    wHead.S3.reg .rdi = some (.lit 102400) ∧ wHead.S3.reg .rsi = some (.lit 1) ∧
    callOk2 σ88 [(.rax, 32)] [] head c88 9 wHead.S3 [(4, 0, 1320)] [] [] = true := by decide +kernel

theorem chk_88 : w88.S0.reg .rsp = some (.ptr 4 8) ∧ writesWithin w88.S1 [(4, 0, 1320)] = true ∧
    w88.S1.reg .rsp = some (.ptr 4 0) ∧ w88.S1.reg .rdi = some (.lit 102400) ∧
    w88.S1.reg .rsi = some (.lit 1) ∧
    callOk2 [] [(.rax, 38)] [] c88 c94 9 w88.S1 [(4, 0, 1320)] [] [] = true := by decide +kernel

theorem chk_94 : w94.S0.reg .rsp = some (.ptr 4 8) ∧ writesWithin w94.S0 [(4, 0, 1320)] = true ∧
    edgeOk2 [] c94 c98 9 w94.S0 [(4, 0, 1320)] = true := by decide +kernel

theorem chk_26 : writesWithin w26.S0 [(4, 0, 1320)] = true ∧ w26.S0.reg .rsp = some (.ptr 4 0) ∧
    w26.S0.reg .rdi = some (.var 38) ∧ callOk2 [] [] [] c26 c32 9 w26.S0 [(4, 0, 1320)] [] [] = true := by
  decide +kernel

theorem chk_32 : writesWithin w32.S0 [(4, 0, 1320)] = true ∧ w32.S0.reg .rsp = some (.ptr 4 0) ∧
    w32.S0.reg .rdi = some (.var 32) ∧ callOk2 [] [] [] c32 c34 9 w32.S0 [(4, 0, 1320)] [] [] = true := by
  decide +kernel

theorem chk_34 : writesWithin w34.S0 [(4, 0, 1320)] = true ∧ edgeOk2 σ34 c34 c846 9 w34.S0 [(4, 0, 1320)] = true ∧
    edgeOk2 σ34 c34 head 9 w34.S0 [(4, 0, 1320)] = true := by decide +kernel

theorem chk_846 : exitOk 48 c846.toCut w846.S0 (.var 16) [] = true ∧ writesWithin w846.S0 [] = true := by
  decide +kernel

end

end ProverAsm.Witness.X64.Tramp.Run
