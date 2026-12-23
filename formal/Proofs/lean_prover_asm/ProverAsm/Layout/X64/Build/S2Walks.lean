module

public import ProverAsm.Layout.X64.Build.S2ACuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S2ACuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `split_stack` (S2), its allocations: the walks the steps read

- `w339` from `c339`: `IN_TASK` cleared, the `Layout`'s `log_n_rows` (at most `5`: `panic_fmt`, 1307), `q`'s
  length and size (too large: `handle_error`, 361), then `malloc` of the size, or the dangling `8` (size `0`, to
  `c574`);
- `w534` from `c534`: a null block (`handle_error`, 361), else to `c574`.

Each walk's writes are the frame's and `IN_TASK`'s (`limA`), none of the `Pool`'s.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk w339 := run code jt cutsS2 c339.i c339.S
sym_walk w534 := run code jt cutsS2 c534.i c534.S

/-- The allocations' walks' writes: the frame's, `IN_TASK`'s. -/
def limA : List (Nat × Nat × Nat) := dirtyB ++ [(4, 0, 1)]

/-- `q`'s length, `584(%rsp)` (the `Layout`'s `n_lanes`, ghost 43) shifted by `log_n_rows - 6` (ghost 42), as RDX
holds it. -/
def qLenS : Sym :=
  .bin .shl .W64 (.var 43) (.bin .merge .W8 (.var 42) (.bin .add .W8 (.lit 58) (.var 42)))

/-! ## The edge checks, each in the module of its walk -/

/-- The stop calls' leaves (`panic_fmt` at 1307, `handle_error` at 361): RSP as at the start. -/
theorem stopsA_rsp : w339.S0.reg .rsp = some (.ptr 0 8) ∧ w339.S3.reg .rsp = some (.ptr 0 8) ∧
    w534.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **Size `0`, to `c574`**: `q` the dangling `8` (ghost 95), its length (94). -/
theorem w339_q_ok : edgeOk2 (σOfX [] c574 w339.S1) c339 c574 rD w339.S1 limA = true ∧
    (c339.dirty ++ limA).all (covered (σOfX [] c574 w339.S1) [] c339 c574) = true := by
  decide +kernel

/-- `malloc`'s call leaf of `w339`: its size `8` times `q`'s length (RDI), RSP the callees' return slot. -/
theorem w339_malloc_regs : w339.S2.reg .rdi = some (.bin .mul .W64 qLenS (.lit 8)) ∧
    w339.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`malloc`'s call to `c534`**: RAX the block (ghost 95), `q`'s length (94). -/
theorem w339_malloc_ok : callOk2 (σOfX [95] c534 w339.S2) [(.rax, 95)] [] c339 c534 rD w339.S2 limA [] [] = true ∧
    (c339.dirty ++ limA).all (covered (σOfX [95] c534 w339.S2) [95] c339 c534) = true := by
  decide +kernel

/-- The edges' ghosts are `split_stack`'s, from 93 on; `q`'s length (94) is `qLenS`. -/
theorem w339_ghosts : (σOfX [] c574 w339.S1).all (fun q => decide (93 ≤ q.1)) = true ∧
    (σOfX [95] c534 w339.S2).all (fun q => decide (93 ≤ q.1)) = true ∧
    (σOfX [95] c534 w339.S2).lookup 94 = some qLenS ∧ (σOfX [] c574 w339.S1).lookup 94 = some qLenS ∧
    (σOfX [] c574 w339.S1).lookup 95 = some (.lit 8) := by
  decide +kernel

/-- **A block, to `c574`**: no write. -/
theorem w534_ok : edgeOk2 [] c534 c574 rD w534.S0 limA = true ∧
    (c534.dirty ++ limA).all (covered [] [] c534 c574) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
